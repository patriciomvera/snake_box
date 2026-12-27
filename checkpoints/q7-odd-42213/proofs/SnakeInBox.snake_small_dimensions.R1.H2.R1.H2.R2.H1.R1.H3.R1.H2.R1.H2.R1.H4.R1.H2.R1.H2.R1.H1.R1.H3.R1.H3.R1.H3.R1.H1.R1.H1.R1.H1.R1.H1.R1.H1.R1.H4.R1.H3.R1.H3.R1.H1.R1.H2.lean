import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s2722759 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457393) (lf 57349) (lf 57349)) (lf 127005875314855) (lf 843847) (lf 7315497005)) (node (node (lf 92918464454789) (lf 10469859356) (lf 92918464454789) (lf 92918464454789)) (lf 7449468943) (lf 14966972615) (lf 1859795)) (node (node (lf 10268876933) (lf 12214689846) (lf 10268876933) (lf 10268876933)) (lf 103915996995749) (lf 14832853147) (lf 3260675)) (node (lf 88521223348365) (lf 35738356244535) (lf 1859683) (lf 3350935))) (node (node (node (lf 872488965) (lf 3539325) (lf 872488965) (lf 872488965)) (lf 128104447385737) (lf 180325276221448) (lf 110620845065368920025317422)) (node (node (lf 918828892453707908) (lf 1597603) (lf 918828892453707908) (lf 918828892453707908)) (lf 35737416605713) (lf 6510223377) (lf 17114816699)) (node (node (lf 3691192343) (lf 15033983072) (lf 3691192343) (lf 3691192343)) (lf 105015642841239) (lf 14832738461) (lf 3178773)) (node (lf 123705863938201) (lf 140200686117051) (lf 1062975421309026468) (lf 3539273))) (node (node (node (lf 13221666949) (lf 15771762704) (lf 13221666949) (lf 13221666949)) (lf 1433763) (lf 5436448837) (lf 1974385)) (node (node (lf 7674638256168252850312) (lf 17046986878) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751733905) (lf 1728659) (lf 141304358985967)) (node (node (lf 1261021641035644936) (lf 15033262176) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12819325107) (lf 1040479) (lf 3178789)) (node (lf 1368227) (lf 106115691421857) (lf 1044962122311188646) (lf 3178845))) (node (node (node (lf 10134610055) (lf 10201423896) (lf 10134610055) (lf 10134610055)) (lf 12685025453) (lf 14832738445) (lf 9445818464107210014928)) (node (node (lf 15944596496389) (lf 12080144436) (lf 15944596496389) (lf 15944596496389)) (lf 12282405043) (lf 188022797254678) (lf 141304358772929)) (node (node (lf 1269787) (lf 16107044971) (lf 1269787) (lf 1269787)) (lf 4362575917) (lf 141302345490653) (lf 3211569)) (node (lf 125906229502117) (lf 1614019) (lf 1925227) (lf 3539301)))) (node (node (node (node (lf 9518817198302440767492) (lf 3359091) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005338427527) (lf 127007486173319) (lf 132507057627309)) (node (node (lf 1155085) (lf 139648446742556) (lf 1155085) (lf 1155085)) (lf 16040468655) (lf 14966972559) (lf 141303956185305)) (node (node (lf 12147990677) (lf 139650191573046) (lf 12147990677) (lf 12147990677)) (lf 103366241173652) (lf 53332555816989) (lf 3391749)) (node (lf 8117288054694580748428) (lf 4362592311) (lf 8634112179769926238370) (lf 3473729))) (node (node (node (lf 2483200005) (lf 3441023) (lf 2483200005) (lf 2483200005)) (lf 1044928033423917192) (lf 12175328519692063703106) (lf 132507192058063)) (node (node (lf 9961593105863934074886) (lf 15302156388) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11215908654132681342992) (lf 123709085573265) (lf 208915397443676)) (node (node (lf 3691175943) (lf 15436636262) (lf 3691175943) (lf 3691175943)) (lf 100617260679318) (lf 69825498701915) (lf 3408153)) (node (lf 106113677861009) (lf 140200551866551) (lf 1612349146651181126) (lf 3293515))) (node (node (node (lf 1006706695) (lf 85772107743256) (lf 1006706695) (lf 1006706695)) (lf 1925307) (lf 6241755205) (lf 1657386792662171696)) (node (node (lf 82814444134824463330082835) (lf 1376323) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7084346957107568115856) (lf 14161584277) (lf 140204578824415)) (node (node (lf 153933305790472) (lf 139653010145376) (lf 153933305790472) (lf 153933305790472)) (lf 16845856923) (lf 123160269373646) (lf 3211559)) (node (lf 55528894341157) (lf 141300197728417) (lf 136904835916005) (lf 3408225))) (node (node (node (lf 13355901063) (lf 139648178307096) (lf 13355901063) (lf 13355901063)) (lf 15906218149) (lf 5436465223) (lf 9445818464106941382832)) (node (node (lf 10182728842672787832836) (lf 126455917625396) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12282388627) (lf 16711950553) (lf 141303419248833)) (node (node (lf 6107127827) (lf 17046683755) (lf 6107127827) (lf 6107127827)) (lf 4094074909) (lf 141302345490593) (lf 3424565)) (node (lf 8412490009117514285188) (lf 1613893) (lf 1007723) (lf 3457383)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (lf 8486322024707295297670) (lf 4765294601) (lf 1957999)) (node (node (lf 86321394720901) (lf 12080930868) (lf 86321394720901) (lf 86321394720901)) (lf 12819226767) (lf 7583965263) (lf 16712007896)) (node (node (lf 1677910035) (lf 125357211287616) (lf 1677910035) (lf 1677910035)) (lf 1499191) (lf 6510321693) (lf 3547567)) (node (lf 8117414157133615890572) (lf 8523358271) (lf 1603340847750594596) (lf 3227973))) (node (node (node (lf 9463472261) (lf 10939924496) (lf 9463472261) (lf 9463472261)) (lf 876589) (lf 1925325) (lf 132507191861423)) (node (node (lf 113811198697607) (lf 1925155) (lf 113811198697607) (lf 113811198697607)) (lf 132503030849705) (lf 132506252353681) (lf 208914457788476)) (node (node (lf 100615582834835) (lf 16107044931) (lf 100615582834835) (lf 100615582834835)) (lf 4228358203) (lf 794719) (lf 3522841)) (node (lf 1008894837687255184) (lf 1144019321196298414) (lf 13208364209366475784230) (lf 3359055))) (node (node (node (lf 2617368583) (lf 98966247473176) (lf 2617368583) (lf 2617368583)) (lf 4094042157) (lf 14027432133) (lf 1657386792527724592)) (node (node (lf 12013723795) (lf 15436415078) (lf 12013723795) (lf 12013723795)) (lf 8855301943827497287824) (lf 14832672917) (lf 1153061709118423230)) (node (node (lf 119307817394327) (lf 131956697071716) (lf 119307817394327) (lf 119307817394327)) (lf 4362575931) (lf 1843297) (lf 3162411)) (node (lf 10773348927598900822020) (lf 9445602264933595480224) (lf 136904835915945) (lf 3514795))) (node (node (node (lf 13745036271623) (lf 98966515908636) (lf 13745036271623) (lf 13745036271623)) (lf 1433647) (lf 7449731143) (lf 1007667)) (node (node (lf 10268876947) (lf 16644472884) (lf 10268876947) (lf 10268876947)) (lf 29140480991253) (lf 136354476007576) (lf 1157564758318907584)) (node (node (lf 119859250946194) (lf 17047683198) (lf 119859250946194) (lf 119859250946194)) (lf 103916399665309) (lf 123709622460577) (lf 3359031)) (node (lf 56628540203047) (lf 15369609413) (lf 2056427) (lf 3211631)))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (lf 128104984289447) (lf 1477224662940811272) (lf 69826572574799)) (node (node (lf 112711552868493) (lf 12886237248) (lf 112711552868493) (lf 112711552868493)) (lf 1450033) (lf 5436448785) (lf 1007707)) (node (node (lf 3691192343) (lf 131954281152576) (lf 3691192343) (lf 3691192343)) (lf 1396146124410372118) (lf 14832853149) (lf 3326223)) (node (lf 1288081174635397134) (lf 4228309039) (lf 128108474179749) (lf 3408201))) (node (node (node (lf 10000375941) (lf 105562780467216) (lf 10000375941) (lf 10000375941)) (lf 1433773) (lf 1794243) (lf 140203773255855)) (node (node (lf 6493974569610265067656) (lf 16107462768) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318390276241) (lf 1728595) (lf 1720444884832075838)) (node (node (lf 100065759912070) (lf 17046683715) (lf 100065759912070) (lf 100065759912070)) (lf 12819341499) (lf 8523604059) (lf 3522845)) (node (lf 319523) (lf 175926223028284) (lf 127008828350631) (lf 3473751))) (node (node (node (lf 9597689991) (lf 13087473688) (lf 9597689991) (lf 9597689991)) (lf 7315234853) (lf 14832738501) (lf 141303419363505)) (node (node (lf 1220629) (lf 2031784) (lf 1220629) (lf 1220629)) (lf 3959857203) (lf 120960373522580) (lf 141304358969569)) (node (node (lf 972865490711134356) (lf 15772467302) (lf 972865490711134356) (lf 972865490711134356)) (lf 35738221977645) (lf 193520556818524) (lf 3309867)) (node (lf 99517145063557) (lf 565315) (lf 136905372803241) (lf 3391845))) (node (node (node (lf 1677860873) (lf 13087506460) (lf 1677860873) (lf 1677860873)) (lf 7449485359) (lf 14027448519) (lf 1666398938913718322)) (node (node (lf 86321931657349) (lf 13087719478) (lf 86321931657349) (lf 86321931657349)) (lf 1387141674136125460) (lf 6376087635) (lf 3195139)) (node (lf 51131384569877) (lf 103915996946589) (lf 9445746397716005191840) (lf 3506487)) (node (lf 100617059377319) (lf 1026932878448541828) (lf 7584194637) (lf 3342703))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 286725) (lf 286725)) (lf 127004935774343) (lf 581639) (lf 110016382146554406048989228)) (node (node (lf 92919001325701) (lf 15771861020) (lf 92919001325701) (lf 92919001325701)) (lf 11879702695) (lf 16040714439) (lf 1859763)) (node (node (lf 12147957909) (lf 15772074038) (lf 12147957909) (lf 12147957909)) (lf 103915996995733) (lf 9224371956933029675162) (lf 3293443)) (node (lf 103914654638229) (lf 4362592315) (lf 6913040483) (lf 3375425))) (node (node (node (lf 1409359877) (lf 3359103) (lf 1409359877) (lf 1409359877)) (lf 792726454291169416) (lf 647245) (lf 110621361578709332567638062)) (node (node (lf 1171471) (lf 15033172003) (lf 1171471) (lf 1171471)) (lf 62126769446957) (lf 7583965201) (lf 16846119099)) (node (node (lf 3691175955) (lf 15301640259) (lf 3691175955) (lf 3691175955)) (lf 105015642742935) (lf 1008927827197264028) (lf 3277077)) (node (lf 106113677893777) (lf 106115691372719) (lf 1062977070777794724) (lf 3162443))) (node (node (node (lf 13221798021) (lf 131951059927056) (lf 13221798021) (lf 13221798021)) (lf 1532079) (lf 6241787981) (lf 62129856946225)) (node (node (lf 7674638256168252833928) (lf 12080971828) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607913) (lf 14698569875) (lf 141304358985919)) (node (node (lf 1261021641035644936) (lf 15772418144) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12819325083) (lf 8523604047) (lf 3227941)) (node (lf 1466531) (lf 141300197744817) (lf 1071984270166769830) (lf 3342685))) (node (node (node (lf 11208351879) (lf 15771828248) (lf 11208351879) (lf 11208351879)) (lf 15906250925) (lf 15906480269) (lf 9445818464107210014896)) (node (node (lf 29139004497941) (lf 13087703092) (lf 29139004497941) (lf 29139004497941)) (lf 12550840499) (lf 188021991850006) (lf 141303956250849)) (node (node (lf 1946378259) (lf 16108052592) (lf 1946378259) (lf 1946378259)) (lf 4362575901) (lf 123710025179345) (lf 3326257)) (node (lf 125905692565637) (lf 1630403) (lf 893035) (lf 3359079)))) (node (node (node (node (lf 1106053) (lf 3391859) (lf 1106053) (lf 1106053)) (lf 127005875298439) (lf 126457663250626) (lf 130307497500845)) (node (node (lf 15944059559941) (lf 1376291) (lf 15944059559941) (lf 15944059559941)) (lf 12819226791) (lf 16040714383) (lf 140754200363224)) (node (node (lf 12147925125) (lf 12885450816) (lf 12147925125) (lf 12147925125)) (lf 99517749035156) (lf 6241869853) (lf 3416479)) (node (lf 8117414157133615939732) (lf 69823350956087) (lf 1876069) (lf 3506497))) (node (node (node (lf 4630683653) (lf 3473791) (lf 4630683653) (lf 4630683653)) (lf 1044931881915957384) (lf 1695949) (lf 132507192058031)) (node (node (lf 96216999387271) (lf 15435874339) (lf 96216999387271) (lf 96216999387271)) (lf 11216124826914795126800) (lf 132506252353741) (lf 208915397443644)) (node (node (lf 188423) (lf 1925187) (lf 188423) (lf 188423)) (lf 104465886920854) (lf 6510338139) (lf 3424537)) (node (lf 123705863905425) (lf 140200551833775) (lf 1612349146651181094) (lf 3342667))) (node (node (node (lf 1543577607) (lf 10200834072) (lf 1543577607) (lf 1543577607)) (lf 1053944579064430754) (lf 7315497029) (lf 13577312605488510795824)) (node (node (lf 10134659219) (lf 1597608) (lf 10134659219) (lf 10134659219)) (lf 8855301943827497320616) (lf 14832836805) (lf 140204578824383)) (node (node (lf 153933305774088) (lf 126459138850916) (lf 153933305774088) (lf 153933305774088)) (lf 1548349) (lf 139653010940122) (lf 3227943)) (node (lf 55528894275589) (lf 869299194305052832) (lf 128108608659625) (lf 3440993))) (node (node (node (lf 13356032135) (lf 10469269532) (lf 13356032135) (lf 13356032135)) (lf 12684992653) (lf 6376005711) (lf 9445818463007429755056)) (node (node (lf 10182836931262867980292) (lf 12080472116) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 6863008549520194945170) (lf 15101272217) (lf 1157564758855909600)) (node (node (lf 10404369013426366930962) (lf 17047576702) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 4094009373) (lf 141302345474257) (lf 3473717)) (node (lf 8412526040113556504708) (lf 6778626117) (lf 1941739) (lf 3506535)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (lf 97318121824421) (lf 5436399625) (lf 69826572574823)) (node (node (lf 95117487743109) (lf 12214255651) (lf 95117487743109) (lf 95117487743109)) (lf 16040583343) (lf 62128917192783) (lf 140754200363224)) (node (node (lf 30238247673875) (lf 126456722931776) (lf 30238247673875) (lf 30238247673875)) (lf 34638307581975) (lf 6241755165) (lf 3383707)) (node (lf 1288081172219478030) (lf 4228341815) (lf 1603336999258325028) (lf 3293509))) (node (node (node (lf 10000343173) (lf 11275468816) (lf 10000343173) (lf 10000343173)) (lf 483375) (lf 1695939) (lf 140203773452495)) (node (node (lf 113261375774854) (lf 1335403) (lf 113261375774854) (lf 113261375774854)) (lf 106114751783057) (lf 1080987069898670284) (lf 2089087)) (node (node (lf 100615582834823) (lf 16107724912) (lf 100615582834823) (lf 100615582834823)) (lf 4228341811) (lf 69825498701903) (lf 3244315)) (node (lf 1008911880453062800) (lf 1581121) (lf 131407277777095) (lf 3359063))) (node (node (node (lf 2617434119) (lf 100065759117336) (lf 2617434119) (lf 2617434119)) (lf 3288702989) (lf 14832771277) (lf 141303419363565)) (node (node (lf 14161207443) (lf 1376363) (lf 14161207443) (lf 14161207443)) (lf 8855301943827363070096) (lf 120960776290500) (lf 1153061708313116862)) (node (node (lf 119307280507017) (lf 16644866148) (lf 119307280507017) (lf 119307280507017)) (lf 33539064504349) (lf 53332690051153) (lf 3195179)) (node (lf 99517413531813) (lf 1153027620231053472) (lf 136905372803301) (lf 3539297))) (node (node (node (lf 1677795335) (lf 100066027552796) (lf 1677795335) (lf 1677795335)) (lf 3288719399) (lf 5302181903) (lf 811091)) (node (node (lf 99516339626131) (lf 139650057355316) (lf 99516339626131) (lf 99516339626131)) (lf 33538661720085) (lf 6376104027) (lf 1157561459784024256)) (node (lf 1286173) (lf 106115557138605) (lf 141302345441441) (lf 3408183)) (node (lf 56628540137479) (lf 13758931077) (lf 1941613) (lf 3244399)))) (node (node (node (node (lf 1597587) (lf 3441021) (lf 1597587) (lf 1597587)) (lf 128104447402121) (lf 1477224662940811272) (lf 69826572574767)) (node (node (lf 112711552966797) (lf 548899) (lf 112711552966797) (lf 112711552966797)) (lf 35737416622097) (lf 62128917192781) (lf 1007675)) (node (node (lf 204823) (lf 16644571200) (lf 204823) (lf 204823)) (lf 1396149973036613654) (lf 15101305037) (lf 3358995)) (node (lf 10551960982613441822734) (lf 69823216672815) (lf 1062977070778040516) (lf 3424585))) (node (node (node (lf 11074117765) (lf 13087408144) (lf 11074117765) (lf 11074117765)) (lf 1417379) (lf 1925339) (lf 8855513644349823500462)) (node (node (lf 7674566190327676371080) (lf 2031651) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030833321) (lf 745555) (lf 1720444884831944766)) (node (node (lf 100065692762246) (lf 17047249022) (lf 100065692762246) (lf 100065692762246)) (lf 12685107379) (lf 778331) (lf 3440927)) (node (lf 417827) (lf 1441187619047702576) (lf 131407143297191) (lf 3490135))) (node (node (node (lf 10134560903) (lf 123155503644696) (lf 10134560903) (lf 10134560903)) (lf 7315365933) (lf 15906480325) (lf 141303419347121)) (node (node (lf 15944596496403) (lf 17047027838) (lf 15944596496403) (lf 15944596496403)) (lf 3557187603) (lf 120960776175764) (lf 141304358969537)) (node (node (lf 972861642219094152) (lf 131956831289446) (lf 972861642219094152) (lf 972861642219094152)) (lf 35738221977629) (lf 1585320401457348688) (lf 3326251)) (node (lf 125906229469349) (lf 581699) (lf 1117024664621465828) (lf 3424613))) (node (node (node (lf 92918464454791) (lf 123155772080156) (lf 92918464454791) (lf 92918464454791)) (lf 4228243495) (lf 14966989007) (lf 2056419)) (node (node (lf 99516339658901) (lf 123157516910646) (lf 99516339658901) (lf 99516339658901)) (lf 1387137825643986964) (lf 104576584825608357357961242) (lf 3219847)) (node (lf 10478020865789331144716) (lf 864795044787617948) (lf 9445746397716005126304) (lf 3522871)) (node (lf 96218610196615) (lf 1630279) (lf 7584194605) (lf 3375473))))) (node (node (node (node (node (lf 155655) (lf 3506545) (lf 155655) (lf 155655)) (lf 100617059360903) (lf 6912860231) (lf 132507057823949)) (node (node (lf 92919001391241) (lf 131951865233436) (lf 92919001391241) (lf 92919001391241)) (lf 12819243183) (lf 13893165199) (lf 1728691)) (node (node (lf 99516339626117) (lf 131953610063926) (lf 99516339626117) (lf 99516339626117)) (lf 103915996881045) (lf 1810525) (lf 3326211)) (node (lf 121508719763613) (lf 69823350956091) (lf 106993846205060452603936802) (lf 3408193))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (lf 1044931881915957412) (lf 745549) (lf 110621361574202983892762670)) (node (node (lf 3154255887) (lf 15033720928) (lf 3154255887) (lf 3154255887)) (lf 62125695672337) (lf 62128917192721) (lf 1144052309766652090)) (node (node (lf 188435) (lf 15302418532) (lf 188435) (lf 188435)) (lf 104465887019174) (lf 1826911) (lf 3326229)) (node (lf 123705863938193) (lf 140200686117047) (lf 1892455) (lf 3195211))) (node (node (node (lf 7231862348606289805445) (lf 16644177936) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1925295) (lf 7315529805) (lf 62129722499121)) (node (node (lf 1543675923) (lf 12215189558) (lf 1543675923) (lf 1543675923)) (lf 132503030800529) (lf 14564352197) (lf 141304358887647)) (node (node (lf 153933305790484) (lf 131956428636256) (lf 153933305790484) (lf 153933305790484)) (lf 16845889723) (lf 140202833862875) (lf 3309861)) (node (lf 1859747) (lf 141300197744801) (lf 1071983720075411622) (lf 3318163))) (node (node (node (lf 13355835527) (lf 131951596797976) (lf 13355835527) (lf 13355835527)) (lf 12684992677) (lf 8707854109071898083468) (lf 8892402629997261095088)) (node (node (lf 29138736029701) (lf 123157382692916) (lf 29138736029701) (lf 29138736029701)) (lf 12148170899) (lf 188022797156374) (lf 141303956250817)) (node (node (lf 3959660571) (lf 2031723) (lf 3959660571) (lf 3959660571)) (lf 33538661785629) (lf 123710025179297) (lf 3375413)) (node (lf 125906229436549) (lf 1728707) (lf 909419) (lf 3408231)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (lf 6715398561535624495238) (lf 113263053914246) (lf 1080994218401956012)) (node (node (lf 42333143965709) (lf 1376419) (lf 42333143965709) (lf 42333143965709)) (lf 11745419407) (lf 1712209) (lf 17181909224)) (node (node (lf 6641530511650192507012) (lf 13087801408) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 846776247694688404) (lf 6510321741) (lf 3449251)) (node (lf 8117414157133615939724) (lf 4362592303) (lf 59930162274341) (lf 3522881))) (node (node (node (lf 4630814725) (lf 3506559) (lf 4630814725) (lf 4630814725)) (lf 1044931881915941000) (lf 1679555) (lf 140203907735759)) (node (node (lf 113809185431687) (lf 15436374118) (lf 113809185431687) (lf 113809185431687)) (lf 106114751783081) (lf 123709085556881) (lf 208915397312572)) (node (node (lf 450583) (lf 1597547) (lf 450583) (lf 450583)) (lf 855784546461073558) (lf 6510338127) (lf 3473689)) (node (lf 123708011454617) (lf 864796144299327662) (lf 1612345298024710182) (lf 3391821))) (node (node (node (lf 2617319431) (lf 10939990040) (lf 2617319431) (lf 2617319431)) (lf 1417261) (lf 7315628109) (lf 13577312605488510795824)) (node (node (lf 14161191059) (lf 15033761888) (lf 14161191059) (lf 14161191059)) (lf 8855234388183685070992) (lf 14832836757) (lf 1153061709118554334)) (node (node (lf 88520954929301) (lf 15301697636) (lf 88520954929301) (lf 88520954929301)) (lf 35738222026805) (lf 139653010940110) (lf 3309863)) (node (lf 10773132750418740527108) (lf 1153027620231151792) (lf 136905372803303) (lf 3473761))) (node (node (node (lf 7305658333200028598407) (lf 10940022812) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906349229) (lf 7449747535) (lf 1007715)) (node (node (lf 86321931657363) (lf 15772057652) (lf 86321931657363) (lf 86321931657363)) (lf 1482805) (lf 16711884953) (lf 1157564758855909568)) (node (node (lf 120407060603027) (lf 16644964464) (lf 120407060603027) (lf 120407060603027)) (lf 106115557187765) (lf 141302345474209) (lf 3506485)) (node (lf 1368103) (lf 6778560517) (lf 1958123) (lf 3539303)))) (node (node (node (node (lf 1335431) (lf 3375485) (lf 1335431) (lf 1335431)) (lf 92919941079177) (lf 5436383241) (lf 62129856897103)) (node (node (lf 95118293082253) (lf 12215148598) (lf 95118293082253) (lf 95118293082253)) (lf 16040452239) (lf 6510223437) (lf 2056315)) (node (node (lf 1677910035) (lf 12885778496) (lf 1677910035) (lf 1677910035)) (lf 1396149973036711974) (lf 12839366271999406604316) (lf 3293453)) (node (lf 1288081174635429910) (lf 69823216705591) (lf 13134568224772871192612) (lf 3342661))) (node (node (node (lf 11074084997) (lf 98965710602256) (lf 11074084997) (lf 11074084997)) (lf 876591) (lf 1794255) (lf 140203773452463)) (node (node (lf 44533509398537) (lf 1925283) (lf 44533509398537) (lf 44533509398537)) (lf 132504104607919) (lf 1008921229322190992) (lf 69826438225983)) (node (node (lf 83573018345606) (lf 2031683) (lf 83573018345606) (lf 83573018345606)) (lf 4228341787) (lf 6510338127) (lf 3391773)) (node (lf 1335331) (lf 35738356260913) (lf 131407277777063) (lf 3408215))) (node (node (node (lf 4764917767) (lf 105563317338136) (lf 4764917767) (lf 4764917767)) (lf 7315267629) (lf 15906513101) (lf 132507192074449)) (node (node (lf 12013756563) (lf 1925288) (lf 12013756563) (lf 12013756563)) (lf 1466419) (lf 120960776290452) (lf 1148555359906676926)) (node (node (lf 119307817394313) (lf 139653278580836) (lf 119307817394313) (lf 119307817394313)) (lf 4094124085) (lf 1585320401457348688) (lf 3244331)) (node (lf 95119098552453) (lf 1153027620096835744) (lf 132506789388457) (lf 3228003))) (node (node (node (lf 1140924421) (lf 105563585773596) (lf 1140924421) (lf 1140924421)) (lf 4228259887) (lf 7449731087) (lf 811059)) (node (node (lf 10537312403) (lf 105565330604086) (lf 10537312403) (lf 10537312403)) (lf 11363464594523139899412) (lf 6241869907) (lf 3162371)) (node (lf 51131384569883) (lf 106115557138589) (lf 9445746397716005191888) (lf 3424567)) (node (lf 10846928735012479320070) (lf 125907840311429) (lf 7584194661) (lf 3285391)))) (node (node (node (node (lf 873787397950718084) (lf 3473789) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318121808009) (lf 180324605132808) (lf 69826438291535)) (node (node (lf 774704907479523460) (lf 1597475) (lf 774704907479523460) (lf 774704907479523460)) (lf 62126769446959) (lf 53331750395921) (lf 8523833403)) (node (node (lf 30238247673863) (lf 139650862661696) (lf 30238247673863) (lf 30238247673863)) (lf 11437260579116744491030) (lf 15101304989) (lf 3490067)) (node (lf 88521223381137) (lf 8523341879) (lf 1062977070778040484) (lf 3457353))) (node (node (node (lf 13221601413) (lf 123154966773776) (lf 13221601413) (lf 13221601413)) (lf 1532077) (lf 1053962173398220994) (lf 9372026984762365821102)) (node (node (lf 7674638247921714299016) (lf 2031779) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751766673) (lf 679955) (lf 1720444884026638398)) (node (node (lf 1253401) (lf 125359358771296) (lf 1253401) (lf 1253401)) (lf 12685107355) (lf 8523604047) (lf 3490079)) (node (lf 811043) (lf 175926223028272) (lf 1071984270166999238) (lf 3539287))) (node (node (node (lf 11208302727) (lf 125354526933016) (lf 11208302727) (lf 11208302727)) (lf 90673421238059478307602444) (lf 13758931085) (lf 141303419314385)) (node (node (lf 29138736029715) (lf 100067638165556) (lf 29138736029715) (lf 29138736029715)) (lf 3959873587) (lf 6376022039) (lf 141304358904033)) (node (node (lf 972865490711134344) (lf 16644882534) (lf 972865490711134344) (lf 972865490711134344)) (lf 4362575925) (lf 193520556818512) (lf 3391789)) (node (lf 125905424130181) (lf 680003) (lf 1080992019110461608) (lf 3457381))) (node (node (node (lf 92919001325703) (lf 125354795368476) (lf 92919001325703) (lf 92919001325703)) (lf 7449468967) (lf 16040730831) (lf 2056403)) (node (node (lf 10537345173) (lf 125356540198966) (lf 10537345173) (lf 10537345173)) (lf 11363464594523139899412) (lf 14967087323) (lf 3227907)) (node (lf 10478164998020038606868) (lf 851282596235411612) (lf 9445746397715736690848) (lf 3359035)) (node (lf 127005338443943) (lf 647239) (lf 7315693645) (lf 3408241))))) (node (node (node (node (node (lf 286739) (lf 3539313) (lf 286739) (lf 286739)) (lf 127005875364007) (lf 6912794631) (lf 132507057823917)) (node (node (lf 684626317392527492) (lf 16644276252) (lf 684626317392527492) (lf 684626317392527492)) (lf 11879702671) (lf 16040845519) (lf 137454121795762)) (node (node (lf 10537312389) (lf 16644489270) (lf 10537312389) (lf 10537312389)) (lf 103366241173668) (lf 6510321755) (lf 3350935)) (node (lf 121508719730829) (lf 35738356211759) (lf 15504023779) (lf 3440961))) (node (node (node (lf 4630585349) (lf 3408255) (lf 4630585349) (lf 4630585349)) (lf 8560081976655523119240) (lf 745551) (lf 140203907735783)) (node (node (lf 5301739535) (lf 15301640227) (lf 5301739535) (lf 5301739535)) (lf 62126769446929) (lf 132506252353743) (lf 7315628093)) (node (node (lf 3691175955) (lf 15435874371) (lf 3691175955) (lf 3691175955)) (lf 104465887019158) (lf 6510338139) (lf 3375385)) (node (lf 123708011454621) (lf 140200686117039) (lf 61029808136231) (lf 3244363))) (node (node (node (lf 1105927) (lf 139647641436176) (lf 1105927) (lf 1105927)) (lf 1532067) (lf 5436448781) (lf 1657386792662171728)) (node (node (lf 1812111379) (lf 12886278208) (lf 1812111379) (lf 1812111379)) (lf 132504104607889) (lf 14832787653) (lf 141304358887615)) (node (node (lf 1261021641035644936) (lf 16644833376) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12550824091) (lf 140202833862863) (lf 3326245)) (node (lf 1351717) (lf 106115557105825) (lf 132506789404901) (lf 3375457))) (node (node (node (lf 11208417415) (lf 16644243480) (lf 11208417415) (lf 11208417415)) (lf 11611185293) (lf 1695823) (lf 9445818464107209818288)) (node (node (lf 29139004465157) (lf 125356405981236) (lf 29139004465157) (lf 29139004465157)) (lf 12550856883) (lf 1540282755110715414) (lf 141303956119745)) (node (node (lf 6107144219) (lf 2031851) (lf 6107144219) (lf 6107144219)) (lf 4094074925) (lf 141302345490641) (lf 3391797)) (node (lf 6641602578041397330052) (lf 1859779) (lf 876643) (lf 3424615)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (lf 8486285992611741450374) (lf 5436399685) (lf 1067481769849749676)) (node (node (lf 9887652997286160605188) (lf 12080021539) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 16040452263) (lf 6510223439) (lf 17181909208)) (node (node (lf 1237015) (lf 123158187999296) (lf 1237015) (lf 1237015)) (lf 103366241058964) (lf 53332555702301) (lf 3514795)) (node (lf 8117414155484147122316) (lf 69823350956079) (lf 1603340847750594628) (lf 3547567))) (node (node (node (lf 78582687194285503361908741) (lf 3539327) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 385069) (lf 1794253) (lf 140203907735727)) (node (node (lf 113811198713999) (lf 876579) (lf 113811198713999) (lf 113811198713999)) (lf 97318524493969) (lf 132505178579089) (lf 1711434935858593852)) (node (node (lf 3691175943) (lf 1925315) (lf 3691175943) (lf 3691175943)) (lf 1531963) (lf 8523620447) (lf 3490073)) (node (lf 123708011454609) (lf 1144019871287689390) (lf 1612349146650951718) (lf 3457357))) (node (node (node (lf 4764803079) (lf 11275534360) (lf 4764803079) (lf 4764803079)) (lf 3288703013) (lf 100344827939109294114897932) (lf 1657386792661942320)) (node (node (lf 10403111059) (lf 15302197348) (lf 10403111059) (lf 10403111059)) (lf 8855301943827497320592) (lf 14564237461) (lf 1153061709118554302)) (node (node (lf 88520954929289) (lf 15772450916) (lf 88520954929289) (lf 88520954929289)) (lf 35738222026781) (lf 139652943790286) (lf 3326247)) (node (lf 10773348923200854310916) (lf 1153027620231151776) (lf 132506789404841) (lf 3490145))) (node (node (node (lf 1122313) (lf 11275567132) (lf 1122313) (lf 1122313)) (lf 15906218125) (lf 6375989319) (lf 1007699)) (node (node (lf 99516071190675) (lf 131953475846196) (lf 99516071190675) (lf 99516071190675)) (lf 33538661834789) (lf 136904298930329) (lf 1157564758855778496)) (node (node (lf 119859250954395) (lf 139654083887216) (lf 119859250954395) (lf 119859250954395)) (lf 106115557187741) (lf 141302345441489) (lf 3522869)) (node (lf 30239724199943) (lf 11953940561512599404548) (lf 1925347) (lf 3309933)))) (node (node (node (node (lf 1597575) (lf 3391869) (lf 1597575) (lf 1597575)) (lf 128104447402149) (lf 180325276237892) (lf 62129856897071)) (node (node (lf 112710479126669) (lf 12885426211) (lf 112710479126669) (lf 112710479126669)) (lf 8781505959783715618958) (lf 7583965261) (lf 1040507)) (node (node (lf 1677910023) (lf 15772155968) (lf 1677910023) (lf 1677910023)) (lf 1396149973036711958) (lf 15101305051) (lf 3293455)) (node (lf 1288081174635429902) (lf 8523341883) (lf 1603340847750348836) (lf 3375433))) (node (node (node (lf 13221568645) (lf 100065222246416) (lf 13221568645) (lf 13221568645)) (lf 10994736881380318609442) (lf 1925327) (lf 131407143362735)) (node (node (lf 97317584773261) (lf 16107044899) (lf 97317584773261) (lf 97317584773261)) (lf 106114751766697) (lf 1080978823360118928) (lf 1720444884832075870)) (node (node (lf 100065759912082) (lf 2031811) (lf 100065759912082) (lf 100065759912082)) (lf 94905178124558541550665754) (lf 8523620447) (lf 3490077)) (node (lf 303139) (lf 1441187619047702576) (lf 128108608413863) (lf 3424599))) (node (node (node (lf 4765048839) (lf 10201096216) (lf 4765048839) (lf 4765048839)) (lf 4094009381) (lf 14027432077) (lf 132507192074417)) (node (node (lf 7748434236364146507923) (lf 16107503728) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3691421747) (lf 118761350267028) (lf 141304358969585)) (node (node (lf 720660063086346376) (lf 15435915366) (lf 720660063086346376) (lf 720660063086346376)) (lf 4094124061) (lf 1585320401457348688) (lf 3260715)) (node (lf 125905692598437) (lf 1597507) (lf 136904835899561) (lf 3375461))) (node (node (node (lf 1677795333) (lf 10469531676) (lf 1677795333) (lf 1677795333)) (lf 3288719375) (lf 100949364644900102929432590) (lf 679987)) (node (node (lf 12147925139) (lf 12214362166) (lf 12147925139) (lf 12147925139)) (lf 1387141674136125476) (lf 8255152219) (lf 3187075)) (node (lf 51129237020685) (lf 106115557073053) (lf 8302034753247350751392) (lf 3473719)) (node (lf 10847144907794593103878) (lf 15369543813) (lf 62129722662989) (lf 3309935)))) (node (node (node (node (lf 1089541) (lf 3506557) (lf 1089541) (lf 1089541)) (lf 128104984289445) (lf 180325276237832) (lf 69826438291503)) (node (node (lf 918828892453732493) (lf 1335363) (lf 918828892453732493) (lf 918828892453732493)) (lf 62125695688721) (lf 7584096337) (lf 17114816731)) (node (node (lf 1677910023) (lf 15033172035) (lf 1677910023) (lf 1677910023)) (lf 105015642841255) (lf 123709890863261) (lf 3522835)) (node (lf 106113677893785) (lf 106115691405495) (lf 1044961022799544484) (lf 3490121))) (node (node (node (lf 11074183301) (lf 125353990062096) (lf 11074183301) (lf 11074183301)) (lf 1925293) (lf 1679437) (lf 9372022478413690945710)) (node (node (lf 7674638256168252850316) (lf 17046683683) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132504104607917) (lf 1794259) (lf 14093884496544365527102)) (node (node (lf 13745439023113) (lf 126458870415456) (lf 13745439023113) (lf 13745439023113)) (lf 16845873339) (lf 778319) (lf 3522847)) (node (lf 1351843) (lf 175926223011888) (lf 1071984270166999206) (lf 3391835))) (node (node (node (lf 13355786375) (lf 126454038577176) (lf 13355786375) (lf 13355786375)) (lf 11879686309) (lf 15906611405) (lf 141303419314353)) (node (node (lf 29139004465171) (lf 105565196386356) (lf 29139004465171) (lf 29139004465171)) (lf 3691405331) (lf 188022797254726) (lf 141304358904001)) (node (node (lf 972865490711117960) (lf 139653412798566) (lf 972865490711117960) (lf 972865490711117960)) (lf 35738221912093) (lf 193520556802128) (lf 3178801)) (node (lf 99517413499013) (lf 811075) (lf 1117024664621449384) (lf 3506533))) (node (node (node (lf 84122371432581) (lf 126454307012636) (lf 84122371432581) (lf 84122371432581)) (lf 7449600047) (lf 14027448463) (lf 2056371)) (node (node (lf 99516071190661) (lf 126456051843126) (lf 99516071190661) (lf 99516071190661)) (lf 1387141674136010772) (lf 16846135515) (lf 3252619)) (node (lf 10478164998020038557708) (lf 1564735) (lf 9445746396616225063072) (lf 3391803)) (node (lf 100616656707719) (lf 6912860231) (lf 7315693613) (lf 3441009))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x137a4b9c3890771 0x14b426f49758802 0x4bc0044977880a 0x203c3e54979824e) (w 0xde4187497b8e56 0xc9a0efc10503be 0x764187497d85c2 0x1a5c35d497f820a)) (q (w 0x92a4c1c39d1303 0x1aea1d0c3a1074e 0x20643ec49858cde 0x13924c4c7fd130f) (w 0x262e39387130f66 0x263e298898d8292 0xc224c8c53109c9 0x20943d9499386ea))) (q (q (w 0x1dc24cbc797132b 0x266e3938999904a 0x267616b8145062e 0x205a4cfc5371305) (w 0x268e3e489a19032 0x269e2ac89a58d52 0x73a4d4c5fd0a1a 0x2437a86f70e82)) (q (w 0x26b634185be9357 0x1ae24d7c1210289 0x2b405e49b18c26 0x1b324d9c43d0142) (w 0xcf40b849b58cfa 0x1c9a0c4c1890322 0x26e627089b7932a 0xc5a4ddc0790292)))) (q (q (q (w 0x1de44dec6bb0ce2 0x1eec386870f1052 0x19dc27049bf8f6e 0x270e16b83169383) (w 0x209441149c5825a 0x1aec4e4c815138f 0x272e34b85410d5a 0x1aa44e6c9a10ff9)) (q (w 0x38c17c49cf8c8e 0x274e33b835b13a3 0x16a24eac11b1321 0x206439a49d78b06) (w 0x276608184d48e6b 0x202638988090cf1 0x1e924edc8190f09 0x20943e349dd9026))) (q (q (w 0x15744f0c82313bf 0x2796370857893c7 0x1da24f3c6d90d25 0x1f1c2ae4769901e) (w 0x1fa440187b893d3 0x27b64cc876493d7 0x231c48d85d71221 0x27c64ef87b293df)) (q (w 0x137a4f9c7c70abd 0x1f443e749f593e2 0x1d9a4fcc78b13ef 0x27dc2ad49fb93b6) (w 0x27fe34b86b693fb 0x137c500c66f0d6d 0x281640c87c89407 0x92a503c6970d71))))) (q (q (q (q (w 0x6fc0e981db129e 0x282e1c586ba9413 0x20943c14a0d8d2e 0x28463c183bc941f) (w 0x2052509c8230e26 0x26643c14a15904a 0x28661de8315142f 0x21c250dc1d30495)) (q (w 0xadc1254a1d8206 0x288616183d4943f 0x230a17ac2d705e9 0x20943fd4a238206) (w 0xef2513c7e3144b 0x1c3c39b4a29942e 0x28ae08188f28e6f 0x1ea2516c9890ca1))) (q (q (w 0x8dc21487590f8a 0x28c61728308945f 0x3dc00e4a3381ee 0x11cc23a8a02946b) (w 0x8dc383875a88e7 0x280e1d283268eb7 0xcaa51bc98509bd 0x3f450e4a3983fe)) (q (w 0x28ee30986bc943b 0x92a51ec2e10611 0x20643b34a3f84be 0x22f449b801c9483) (w 0x290e3e8876c926f 0x92a522c2010b85 0x283c4114a478752 0x284e50986bc9493)))) (q (q (q (w 0x292e0df81c10451 0x1f5c526c8250fc5 0x29463428328949f 0x208a3acc759046d) (w 0x294e3278a25944a 0x8aa52aca250d71 0x4241844a578406 0x130c0b6850294b3)) (q (w 0xadc0e9822c82db 0x296e4c284e08987 0x297638987b31046 0x92c03382ad0455) (w 0x292c06882e30276 0x14440bf4a5f8986 0x70c194889494c3 0x9a43314a638382))) (q (q (w 0x4cc098801c94cb 0xee2533c93b1212 0x1dc418c4a69942e 0x1da440d4a6b8e26) (w 0x29b6407881a8ed3 0x28d2537c7690d59 0x14443564a358216 0x29ce4e486aa94e3)) (q (w 0xee253ac38b0629 0xa0c1e54a778f06 0x29a418a4a798516 0x167442e4a7b8716) (w 0x205a53ec5f30bea 0x29fe1dc89db93b6 0x1832540c0f902bd 0x29bc17b4a8388b6)))))) (q (q (q (q (q (w 0x21a2542c3690a22 0x137c1bf852f0daa 0x2a1e3b887b3062a 0x188421489dd0fe1) (w 0x20a43dd8a3693bb 0x1dd43bc870d0e1e 0x28de1c5852f062a 0x2a26354850509a5)) (q (w 0x20a4545c80f0f6d 0x282c547c4df151b 0x14bc51b86710cee 0x2a462db8690946f) (w 0x1f2c549c80f0f35 0x157454bc41f152b 0x1dd640787749533 0x1aec18a8a9b9052))) (q (q (w 0x2a7e40686fc953b 0x267a550c0090eaa 0x1c4c4f44aa39046 0x2a8e24f852f1546) (w 0x166c2cf82690c19 0x98c134822c954b 0x2a8c4294aa78c1a 0x214a551c84f0402)) (q (w 0x1362554c201146e 0x2a7c3d34aab8a0a 0x2ab62148009153f 0x260435b838f0c41) (w 0x17cc3554aaf8d2e 0x2154554884e9563 0x7b455188650dca 0x2a8e2db83fb0d1a)))) (q (q (q (w 0x14344d2c9a50aa9 0x22554c66f0bf2 0x2ace42b884b0256 0xba434386c3064d) (w 0x1c2c40b86ac956b 0x2ad40968852956f 0x1bf4559801f003a 0x2aa421487a70dfe)) (q (w 0x215c430810f09ba 0x12f425d84b910d2 0x2ae64d186ac9553 0x277c3b84abb8abe) (w 0x14c418e855d13bf 0x2ad455ec8530712 0x19dc25c885503da 0x1b0c1938abc956b))) (q (q (w 0x20543554abd8cfe 0x1dc41a58713157f 0xc7451a8a7d061e 0x83442982eb03b2) (w 0xdfc145831f0682 0x7455e86d50d0e 0x21540f681c1156a 0xc7e33b866f0972)) (q (w 0x4e21a0ca1b0615 0xfdc5524a1b8622 0x2af6100884e956b 0x2aa418f8a1b10a6) (w 0x16dc03581c107c6 0x127c43485b90b76 0xb5c17b431f90ca 0x76c428835d1437))))) (q (q (q (q (w 0x213c553859d038e 0x1d943cb841900de 0x2aa64318aa507d2 0x92c16b86a1150d) (w 0x218c0ed81d710a2 0x1a5440b86aa9583 0xb5c3cc8a870e16 0x1bc428841906ba)) (q (w 0x18341368aa7061e 0x7f45608a7d0b3a 0x2a941f481ed0382 0x127c554871310c6) (w 0x2af4429884f10ca 0x16dc1fd8aa5099e 0x29f643185b90b76 0x10a2543c80d0f4d))) (q (q (w 0x149c0938ab3153e 0x215c43084df09c6 0x8dc1c0831a953f 0x1bec37c875312f2) (w 0xa8c14e86250fe2 0x1fec3bc86510c8e 0x1ecc3dd87130e1e 0x212c1f583ed153e)) (q (w 0x1bee24f885710c2 0x19d435583b50629 0x1ffc2c786510cda 0x1c343b887d9102e) (w 0x1e643cd87130e16 0x127c37d84170f2e 0x19b42c846fb8bea 0x7b437d88528fb3)))) (q (q (q (w 0x25e6170830a8df7 0x29f442e8abd0df5 0x1b5c42a8865063e 0x1a3455188690db6) (w 0x103421584670902 0x16941fd83e31522 0x137a18fc5b700d6 0xb8c12546fb8a5e)) (q (w 0x2a7e1c583bc94fb 0x2ca551c2d70629 0x278435d428d851a 0x1c163838704954f) (w 0x2a0a383c2e501ad 0x8b42cf82630cb6 0x72541c1db0b3a 0xb9c3434aa981e6))) (q (q (w 0x2af64fe882c9567 0x2052560c99f0a6e 0x1f443dd4ac3932a 0x28c2563c779158b) (w 0xb9c1254a3181e6 0x2b2e1c58aa29593 0x2a72566c6970d59 0x2b3e34b8537073a)) (q (w 0x1572502ca050ecd 0x268c2af4ad1893e 0x2b561cf83ce95a7 0x156456bc9f90771) (w 0x27d64fa855895b3 0xf4256dc3e30819 0x29fc3564add8696 0x2b7e4fd83b894ff))))))) (q (q (q (q (q (q (w 0x127c2af4ae185f2 0x11e4304843c95c7 0x18261f186690cc6 0x1562572c5b70d19) (w 0x98c3304ae79572 0x27c42ac4ae98cd2 0x1392576c9d515d7 0x1a7c2a44aef958e)) (q (w 0x2bce350824a95e3 0xefc57ac9db0d55 0x2b1c18c4af786ba 0x48416b84e515f3) (w 0x1aaa57ec52f15f7 0x46c4c74aff8bf6 0x2c0614c83be931f 0x1aaa581c7d10f3d))) (q (q (w 0x1c443984b058c86 0x2c1e2f986628e63 0x1572584c2d7159d 0x1bf40044b0b894a) (w 0x7b458446fd8dfe 0xa2c14183cc8dff 0x19a422a860e9613 0xd2c3564b0d8cc6)) (q (w 0x2c463ad87f8961f 0x1234589c5f30cc9 0x2c5e22586a8962b 0x7041038ac9064d) (w 0x2c6e17083069633 0x2c6417383450d0d 0x2c7610381c10496 0x723bdc7110ef5)))) (q (q (q (w 0xc244bf8b1f85ca 0x2c8e0fe824a9643 0x17d446b86e5118d 0x127c5604b25919e) (w 0x1dbe388876e964f 0x2c6a550caa1046d 0x127c46b4b2983c2 0x2cb636b88da9657)) (q (w 0x8da597c49f082d 0x19b42c747558eaa 0x1e9e3d384289663 0x92a599c36d0495) (w 0x2c841bcc37906e2 0xc240ec8b1e9643 0x276c3584b1f861e 0x19fc19f834093b7))) (q (q (w 0x128442343418be2 0x20064018800966b 0x157c3288b378f9a 0xdfc29286d49673) (w 0x1d9c40c87289677 0x2cfe4c38798967b 0x1e343288711100d 0x2d0601f83088e23)) (q (w 0x29d25a1c2650611 0x1e72514c38b1452 0x29d6396879d9006 0x282a06ac0d505d5) (w 0x1e1c1de4b458ce2 0x2d2603c8832968f 0x1aea5a5c1190635 0x266c0a44b4d8ce2))))) (q (q (q (q (w 0x1bdc37a8008969f 0xc2401f8aa88deb 0x1bde17083791636 0x138a554c0d30d0d) (w 0x48416b8b5195f2 0x2d5608784e496a7 0x1bda579c5f115e5 0x83237bc1c1040e)) (q (w 0x231a590c1c11642 0x203c3954b578402 0x5145acc7870e57 0x2d761c4831a96b7) (w 0x2d7e2978aeb0df5 0x9fc31083851621 0x52a588c6b70d76 0x283c3d94b6180ee))) (q (q (w 0x27525b1c3bf141f 0x1f1c5b2c7130f66 0x13525b3c49f0aba 0x10625b4c0d90a0a) (w 0x2db626c8b6b87d2 0x2d9e1fd8b671209 0x2bf647a8afd11bd 0xb9426c80370039)) (q (w 0x984185822d0d0a 0x2dbe51a8b1f03a6 0x1a1c0ec84c10039 0x2dbc53e8a350616) (w 0x10d421b8b210a46 0x2c7c1a0840d0856 0x16e42db820103fa 0xf8c0e0806b146a)))) (q (q (q (w 0x12e45af88da94fb 0xcfc19c86870daa 0x21bc13285110496 0xb8437b89790612) (w 0x7041fd83e3041a 0x23542dc85bb00d6 0x1aac5058b248def 0x1c4c38688151052)) (q (w 0x14bc3d987b703ca 0x236c37d801d0d2e 0x1a1c36a84b90982 0x2d72505c3fb07c6) (w 0x4843dd870f0ef2 0x1a9436d88c713aa 0x28d41fd830b1416 0xd2c46288d507c6))) (q (q (w 0x1c34414899e8e1f 0x236c29784e50f6e 0xfec387867f0daa 0xf8c2068481086a) (w 0x1562386c8c50242 0x1414575470f8f8e 0x10c29784d909ca 0xb9436a801d11b6)) (q (w 0xc24187867f0d0a 0x81c46281210e1a 0x120437b82430516 0x16ec0f683fb081a) (w 0x1ac51a831f0b72 0x29f457283e30382 0x19dc18c440d8aa2 0xfdc2cf46f789c6)))))) (q (q (q (q (q (w 0x1ede33b84e28e1b 0x1bde3b887b30ded 0x1dc61df8b590291 0x1eee34b838b14fd) (w 0x52a505c5110e1d 0xa6458a4a3581ca 0x20541df855d0d56 0x2a8a575c7830f8e)) (q (w 0x1f1c5684b1594d2 0x2c860358ada963f 0x2d9a5afc06f0181 0x1bfc297831f0c82) (w 0xd745b28aea96cf 0x2d9c48286e515fa 0xfec34b86ff0a5e 0xc7c2dd85b703da))) (q (q (w 0xfec4ea46ff881a 0x2d9e298855c95fb 0x1ecc3898b6f8f8e 0x241457ec49f15fa) (w 0xbe433886ac96e3 0x1c2c3b3881716e7 0x2dc25bbc7c916eb 0x1bfc18f89090dae)) (q (w 0x2c561ae8b1496e3 0x235c2ce85f5119d 0x71c14c85f3045a 0xbdc1df86ab00de) (w 0x1d943c188150292 0x48437b87130e4e 0x1b5434a835d05ae 0xfec36b8b1506fe)))) (q (q (q (w 0x16e42dd85b703da 0x2c4a58ac481063e 0x20541df86ab0532 0x19bc37b87130f06) (w 0x2c543788b530242 0x15441fd8b2108f2 0x2dc42dd85b703da 0xbe2589c35d063e)) (q (w 0x514521c72f1486 0x1cc2868aac962b 0x5140a4855f01ca 0x1c4c39387c7093e) (w 0x149c25e852d0dee 0xfec5a98afb0242 0x225c556c31f03da 0x1b5c48c89151216))) (q (q (w 0x2dc437f8b13123a 0x22fc4b48aac9627 0x1b6c372896f1272 0x1bfe37f8b711626) (w 0x1394556c9f10ab9 0x5225b8c52f1627 0x14c45894b7994ea 0xfec5bec49f16f7)) (q (w 0x2bf657e88d696ff 0xc9a5c0c51110dd 0x1b9457e4b8385aa 0x231c37f8201063e) (w 0x136a57ec6ff0402 0x1b0c3524b8587ee 0x17c458e8327047a 0xbe258ec67f0cfa))))) (q (q (q (q (w 0x1c2c3d987670f6e 0x51439387290e26 0x16e41fd8b1d021e 0x2bf4590843506ba) (w 0x2c4a385c31f0dfe 0x43c1fd85311656 0x63c05b818a8e27 0xd2419f82c910de)) (q (w 0x1b5c33286a5047a 0x1aac28285f30e26 0x1a542f883b30d5a 0x2dc5b28814816f) (w 0x36458e835d07f6 0x2c8421a84790e16 0x8042dc85bb0b6e 0x2bf418f86ff040e))) (q (q (w 0xee45b28782816f 0x154437886d506fe 0x1b5c595418f8766 0xd2629788da8593) (w 0x1f242af85590592 0x1a5c596818e8593 0x206440b86ad0d2a 0xc7c2dd83fb0592)) (q (w 0x1a1a164c35d0902 0x2aba385c4c105d2 0x204c41287f11046 0x10a434b87a515d6) (w 0x232446988db0692 0x2dc0c786410dae 0xb24288850d0a0e 0x16dc1fd85a506ba)))) (q (q (q (w 0xc7c24084670b76 0x230a05bc40d1186 0x2de20680b715fa 0x23cc477849f16e1) (w 0x237409086db0dca 0x1b5c5be88ee831f 0x63c46f8a3711e6 0x80437f88dd0242)) (q (w 0xc7c1fd81ed016e 0x2d5c47a40b7881a 0x16dc05b868c831f 0x2dca05bc06b15b6) (w 0x2c4a164c81f0eda 0x1fc05d431f893e 0x1bfe2768690881b 0x30405c84570965))) (q (q (w 0x1d9e04280c08e27 0x1552411c6e512dd 0x20643e48a37893e 0x2b7c17b4817902e) (w 0x2b7e1b48ae6955f 0x1bfa575c5f50d51 0x2de05b8afd8b6e 0x2c762fd83670d55)) (q (w 0x1552596c4950aa9 0xa9c1dd4b5793e2 0x1f443c583be96e3 0x21d23e7c55f0f9e) (w 0xdcc5994b7386d2 0x2df6132837a9667 0x2b7a3b3c2c50ecd 0x2e1e34b8adf8a22)))))))) (q (q (q (q (q (q (q (w 0x1a5c5c4c5111349 0x17d42ce893c9717 0x209440a86ab0be6 0x243c090835d0dee) (w 0x2e3642d88fb11ca 0xc6a4f6c9ed05f1 0x1a4a50bc3bd142e 0x116c2ce4b8f89d2)) (q (w 0x13bc3484b918b3e 0x163c1f484da9727 0x2a425cac66d0a0a 0x2a4605b894909d2) (w 0xefa5adcb5b077d 0x71c5c64b9786c6 0xb5c5a982f70cde 0x1d9448788e506ba))) (q (q (w 0x216c09086f7104a 0x7b457e8a7d11f6 0x1b6c2dc85b707f6 0x233410086d7128a) (w 0x2dc5728a910db2 0x16e641287d68b6f 0x1bde2a083910d75 0x198a53ec6750b21)) (q (w 0x2d2a548c66908aa 0x29543244ae5969e 0x10042a084e494ab 0x2d2e33985a895fb) (w 0xacc5994b5389c6 0xe825c6c3d3079e 0x2e661e783d5057a 0x1ada5cdc4a3083d)))) (q (q (q (w 0x59c5174b9d8c26 0x294c35b4b9f82ca 0x2e86407882894a7 0x1b9c5d1c4e90d1d) (w 0x2e9e371868c974b 0x8f41d74ba98b9a 0x161c2e04bab8472 0x4d25d7c5c9175b)) (q (w 0x92a5d8c00d0016 0x9841664bb38c6a 0x2ed61e983cf0512 0xdea536ca6d0fb5) (w 0x2d0458d4bb78672 0xddc1254b4185c2 0x28543f14bb986de 0x160c2fa85ab0d56))) (q (q (w 0x16bc4f584e28fc7 0xb8c0f48306942b 0x29d40a14bbb847a 0x1ac1944a75883e) (w 0x120c31e4bbd80d2 0x2f0659f841c977f 0x2f0e30e861f145d 0x16fa5e2c6730b59)) (q (w 0x203c3ff4bc78b0e 0x16ac3f386491793 0x2f3602e815c9797 0x2f3e34b86130fc5) (w 0x160c30985f51795 0x57c01a830a9797 0x15044c14bd181fe 0xc7433b84e697a7))))) (q (q (q (q (w 0x1642273c7770f72 0xad41e94a4f949e 0xf541d18bb897ab 0x2ee456a4bd787a6) (w 0x2f5c15f82b50496 0x4b42a084e695ab 0x203c3ed44e7873a 0x2e865d087e68fb7)) (q (w 0x1fa2529c69714a5 0x129c2be47e99006 0x2f6e0528b9e97b3 0x17125eec5f50d55) (w 0x16d41924bdf87f6 0x165a5f0c3a50d9e 0x200c3ee4be3882a 0x2f9628284da8fbb))) (q (q (w 0x1a4a5f3c5c90d21 0x2df25f4c6e30b9a 0x2df618583090672 0x1e6a5f5c0690b89) (w 0xa0c1e9479b9792 0xe8c15f824a9793 0x2fb61e783d5073e 0xc925f7c3fb0b81)) (q (w 0xe7c1254bf1840e 0x2fd61d2832497e7 0x28fa2dcc5b90f65 0x17c2e047b3850a) (w 0x1f443cf841e947f 0x2fde08184d68f3f 0x2fe635489cd0ca1 0xc1a5fdc67b0d9d)))) (q (q (q (w 0x128c2104bfd8d06 0x3006341830a97ff 0x272a601c2890d9d 0x1c140044c05873a) (w 0x2fe634b8bf88e0b 0x2cca603c2630b41 0x2f241924c09856a 0x82c1944bc98746)) (q (w 0xf4c1d18b329817 0x10042d74c0d87aa 0x304619c83ae981f 0x291a4e5c3911395) (w 0x90c1bd4a478756 0x30560f2830a9827 0xca260bc28f0649 0x3066170897d0516))) (q (q (w 0x304260dc5830b55 0xc2a608c97d1832 0x2c09d4b439686 0x15b40af4c1d801a) (w 0x1e363c7878c983f 0xeea610c82f0776 0xdfc1924c238722 0x309e141832a984b)) (q (w 0x16b2614c4a30ca1 0xb2a615c4010b06 0x30441844c2d84be 0xe944be4c1185c2) (w 0x30c657986ce985f 0x1a1a619c6e70d1d 0x4c09b4c35819a 0x19c19241378272)))))) (q (q (q (q (q (w 0x16bc5d086bc8273 0x1f9a61bc4010c26 0x90c1be47e7901e 0x19fc367480f8472) (w 0x30ee2c385bc9873 0x309e1d18c2707a5 0x135a61ec997083d 0x98c2ce4c3f806e)) (q (w 0x17d44ed83ba9883 0x1a5c61086f69887 0x1e3c39f4c458722 0x29ce53989808e7f) (w 0x21ca623c6970ded 0x18bc5794c4986c6 0x21fa625c6d30da2 0xdfc3684c4d86c6))) (q (q (w 0x313e3388695062e 0x2a1e2148a870f21 0x2fb66068c0917d9 0x30261b982bf07a9) (w 0x2602606c67b0b41 0x18c1464c518a82 0xa360e182ea80c7 0x18fa175c5f10d49)) (q (w 0x17b431d463f8bda 0x102e1f1840a8c77 0xfe22c4c3e70b11 0x70410643f987c2) (w 0x8460e08210841b 0x18f2107c1c1041d 0x17ac306463d8bda 0x183e2f5860e8c1b)))) (q (q (q (w 0x79a0f4c1bf03d1 0x6fc0f541e7837e 0x3561a380d483d7 0x2efa1a3c1bf0f65) (w 0x3ec4c946a58bda 0x180e2f186028f67 0x7da0fac1b903e9 0xf641f741f78372)) (q (w 0x7360db81cc87df 0x1892311c5e50c45 0x179431046258bca 0x16162f385848c43) (w 0x7420e7c1b7039d 0x230453341d1836e 0x264e08d8afc8bcf 0x1822533c12d16b9))) (q (q (w 0x91c5dd4609847e 0x11ce29e847295fb 0x26ca5aec5e51785 0x6dc4d549b3802e) (w 0x1c0e38180089357 0x2237cc6f90011 0x1c2401740098e02 0x1c0638d80c8805f)) (q (w 0x322384c71d0191 0x1d4411b40c98e3e 0x1c763a982368e37 0x97211bc757046d) (w 0x1df419b425d8eba 0xcde3bf83368e3f 0x10a23a8c7a30851 0x1ea421447538f4a))))) (q (q (q (q (w 0x10a63d584288eaf 0x113a3aec7ad089d 0x1ec423b444f8f5e 0x13ee3df84fa88ef) (w 0x19e22c2c7d50b09 0x209438046799016 0x1c7e412871e8e03 0xba23bc82508ed)) (q (w 0x206412e402f9032 0xcde40c833684bb 0x13ea3aec8190eb9 0x206433c44fb9032) (w 0x113e401844e8cf3 0x1cf2397c7d10e5d 0x1f44384473d8fa2 0x1ce63c787388e13))) (q (q (w 0x1c6a064c78f0191 0x20443a8471b9022 0x1be640986f88ea3 0x1d4a38ec8130e39) (w 0x20343a147539026 0x1d2e406874a8e87 0x16123bec80d0f21 0x1fd40044585901a)) (q (w 0x8de3fa82368013 0x1c5a38ac7c50e29 0x1f143c947178f8a 0x1c0e3e287028eff) (w 0x1c623abc7c50ead 0x1e043a347198f02 0x1d3e3c0874e8e8f 0x1d8a392c7810e49)))) (q (q (q (w 0x24bc00e47638f02 0x10ce219801c8f03 0x721f2c3e50039 0x227400e43e187c2) (w 0x1e46496801c8f1f 0x721ebc3d70039 0xf9c00e43e387c6 0x10b6216801c87cf)) (q (w 0x7221cc4390039 0x249400e47939196 0x1e96486801c8f47 0x723d4c93b0039) (w 0x23e400e47ab9266 0x1ebe494801c8f5b 0x723d8c8590039 0x238c00e47bf9242))) (q (q (w 0x1f4641d801c8f8b 0x10f200ec8790039 0x228421e401b8036 0x46008843c8fab) (w 0x1f5200bc0170879 0x22d43c0443d916a 0x16260e285888f03 0x1e3a06ac1c301a9)) (q (w 0x22cc3c8478f836a 0xf5e44f83d68f23 0x16121f3c1c507cd 0x22343c94585837a) (w 0x1e8e45487a28f27 0x1ea23d2c8990f49 0x22e43d547a99182 0x1eb644a87ac8f57))))))) (q (q (q (q (q (q (w 0x1ec23d7c8ad0f5d 0x22943df47b1909a 0x1f1644887c48f7f 0x723e8c8310fa1) (w 0x2c64195401d90da 0x1fd62eb8a828fab 0x297a401c00b1365 0xb64550480b85c2)) (q (w 0xd40f4480d85b6 0x24da408c30b1686 0x259c00880170036 0x4cc09889369027) (w 0xe2409683169033 0x20c610085c0904b 0x20ee417877b062d 0x4b416b839d17a6))) (q (q (w 0x1814255866090b3 0x15142a3801690db 0x227614282ce90f3 0x6545ee81750d51) (w 0x20bc413873f1342 0x1a5c2a0839d17a6 0xdec18448a18bea 0x232e33f86a11686)) (q (w 0x238e0ed82e50615 0x1e4a47cca47064d 0x30a2486c0f10202 0x23a2490c2a70bea) (w 0x100c37e49258802 0x24a627084e5097a 0xfac04684990eb9 0x1d5a24cc5fd0a26)))) (q (q (q (w 0x24223aec53f0a76 0x2092496c3910712 0x764185492f85ae 0x29440ff83e49267) (w 0x26ce26083e09277 0x2f72380c1630e01 0x261c4d086b1172a 0x297e49085f50ffa)) (q (w 0x29c0ca8bdb0331 0x27b44e24a838332 0x4c43c94aa185ae 0xe9c1e94b198266) (w 0xacc15e8bf2972b 0x30a5ddc3d5079e 0xfc1834bbf891a 0x1aa257ecafd05c6))) (q (q (w 0x261c4d085910cda 0x2f6e24f84209787 0xc225f9c1c70b25 0x92a57ec2e315fa) (w 0x1bf2614c2bd0566 0x126c2144c538226 0x14943664c558926 0x27842ac4c578c22)) (q (w 0x316e16f831698b3 0x14a42ac41138226 0x317633b83168a53 0x14a2004c0090e45) (w 0x10c1fc45298a12 0x318608484d498bf 0x1c0a631c10b09a9 0x184c2d44c6581b6))))) (q (q (q (q (w 0x6c3d24c678b06 0x1ea2634c011002e 0x31ae4b58011002e 0x229a1cbc3970d75) (w 0x31b60db81bd0b22 0xc5a629c11d18a5 0x271c4de4c6f8232 0x26f63e987c70ef6)) (q (w 0x248c638c5f50b1d 0x1aaa491c3d907be 0x2f72639c5e30bd2 0xf41fc4c758d2e) (w 0x4240c884d908ba 0x31de2f486a8807b 0xd5c63cc69b0d59 0x9d413c86b898f7))) (q (q (w 0x31fe3b1842898fb 0x320613a82730635 0x1ac263bc5e318ed 0xd4463c4c8384a2) (w 0x2600480ea990b 0x15602980550b59 0x163a643c6270cd1 0x123c3d34c898b06)) (q (w 0x17a42f286b69917 0x9d413b8198991b 0x323e2c1805484ef 0x14cc2ae846d0d6d) (w 0x17fc12886aa9923 0x325659886aa9927 0xf8264bc48f083d 0xe0c1dc4c998086)))) (q (q (q (w 0x1f646494c9b86a2 0x5c3d14c938bfe 0x320a64ec0110036 0x1cbc0a24c8384aa) (w 0x32660df8c98993f 0x1ae2634c91718d1 0x11642914ca18d3a 0x1fbc3014ca389ae)) (q (w 0x81c2df46038eae 0x2a5421047ef8c56 0xd8c4434a958aba 0x2a5e54b855e994b) (w 0x329e39587870771 0xc5a654cb590295 0x2d164cc89c7168a 0x32ae36f83a11895))) (q (q (w 0x32b6396879d0841 0x9442c8866d0d5d 0x26844c38255049e 0xad41d08c30995f) (w 0x1072618c6df057e 0x42451e4cb187da 0x1cbc0a44cb386ea 0x32de54d899e996b)) (q (w 0x135426b845907f1 0x32ee00680f71973 0x7a262ccc591301 0x170a65ecb1b1682) (w 0x1a5c5734cbf8c56 0x441fc4cc18a6e 0x331633d85be9987 0x173436b86270d9a)))))) (q (q (q (q (q (w 0x1b3433d85bc998f 0x17346638627016e 0x1dec3f64cc78dae 0x2bd657a83b89993) (w 0x31ae4b5801b18d5 0x1b52665c5f50ca1 0x12742af4ccd8906 0x333e2888558893b)) (q (w 0xad615f82b50495 0x33462f886cd12d5 0x334e0e181bf060d 0xc2a668c5ed19a1) (w 0x25ec2ae4cd58cfe 0x42c00e4cd78296 0xdd41874cd98212 0x1e0c4cc831699b7))) (q (q (w 0x337e34c86a899bb 0xd842fd89db077d 0x336607b8cd893b7 0x8325a2c38b1689) (w 0x33862e085bd051e 0x16225a3c72b168d 0x2d1450845898bde 0xa4c31d4a118716)) (q (w 0x13fe27f82ea99c7 0x33962ac89e10d6d 0xc22673c0970321 0x2962674c10906f2) (w 0x1b5c3454a598696 0x33b623e863c99d7 0x163a677c0730291 0xc5a678c3eb0bfa)))) (q (q (q (w 0xfe2679c1190712 0xe240cc4cf588b6 0x7c418a4cf78232 0x7cc18c4315870e) (w 0x1d543818c5319f3 0x1fc43114c538eb2 0xf6c1ec84168fe3 0xfe40ef860e99f7)) (q (w 0x14d42ae41df88b6 0x33fe0fc832499fb 0x16f4680c5b70b7d 0xd743554d038d66) (w 0x1a42408ada9a0b 0x342606781709a0f 0x1b0e361834505d5 0x1572685c511134d))) (q (q (w 0xc40504d0d8942 0x25d2018c0bf0182 0x43c1954d0f8cde 0x184c34b89ce9a23) (w 0x209c4d08bdc9a27 0x345e36c868e9a2b 0x2ca450c12d1141 0x2952030c48900c2)) (q (w 0x3252244c5f50d2e 0x189c6184a558bea 0x28fe02e8a3e9a33 0x1a3a68dc0370f25) (w 0x12844194d1d8db6 0x34862008a989a3f 0x348e3e3899509c1 0x56a2adc9a30ab5))))) (q (q (q (q (w 0x2952692c32900ba 0x19bc2704a5586ba 0x348e69185589a4f 0x2c4a694c40113e9) (w 0x14dc5c34d2b87fa 0x34be3378ae69a5b 0x2c62698c07f02bd 0x26544ba4b1980fe)) (q (w 0x14c42008b129a67 0xffc2d44d35893e 0x2cdc2af4d378c2a 0xe841e74d398c9e) (w 0x14146914d3b9812 0x16640f44d3d8972 0x29b43584d3f8086 0x56402d815e9a83))) (q (q (w 0x2b9c3378d229a87 0x25d462b85a89a8b 0x2b4c3584d478802 0x7a65a181e895a7) (w 0x26b41924d498616 0x2f165e289749a97 0x353630381e10b39 0x16fa6a7c5cd0d19)) (q (w 0x10a205bc5bd016e 0x174c3464d518e4a 0x166a6aac6d71aa7 0x305a6abc5c90b0e) (w 0x3dc3c94c178526 0x82c5d74d598216 0xb8409c897c9ab7 0x4d402d80bc8273)))) (q (q (q (w 0x1392030c1b100c2 0x30e45fa4d5d8802 0x83a6afc2070c6a 0x2a9c2ac4d6180ce) (w 0x17242c380b6954f 0x35962e4868c9ac7 0x24a408a811f0e09 0x11da6b3c7a70852)) (q (w 0x265430c83fd08e6 0x27ac2d44473938e 0xf526b4c4e508ef 0x31c26b5c1a31852) (w 0x27ac2d64c718b06 0x43c0f684e51adb 0x191a6b7c327064a 0x184c5ce8a25944a))) (q (q (w 0x35ce4e386b69ae3 0x1b4c3688c1715e5 0x1b6c3684d75948e 0x35e603c8bfe9aef) (w 0x2d4e4ca8a4d16a5 0x26026bdc39f068d 0x35ec58d4d7d905a 0x35fe3cb841e9af7)) (q (w 0x2e6a0bac1750329 0x160c2c84d8180f2 0x34ae2968d2a9b07 0x149c6c2c4bb1a45) (w 0x268c3584d878a0e 0x362628685f915c6 0xd84641cc83077d 0x363609084e29b17))))))))) (q (q (q (q (q (q (q (q (w 0xbe26c7c5870d0d 0x327c3b64d9185ae 0x134c02084d49b27 0x2a060418a808083) (w 0x26fa6cac0e30289 0x23226cbc52f0716 0x127c6ccc9310bb2 0x1e741ec83db082e)) (q (w 0xedc58286b89b37 0x20243c28827102a 0xf7416b835d0cf2 0x20261c5869707be) (w 0x36326cec6111ac5 0x348a6cfc3dd07b6 0x368e0968da18a62 0x15ea6d2c4eb13b1))) (q (q (w 0x76c1874da78962 0x36ae31386cc9b53 0x18b46d6c5470da5 0x36be13481e68c5b) (w 0x5126d8c6330b89 0x36ce4ea89b7936e 0x26dc2714db581c6 0x36de16b8c6e936f)) (q (w 0x135a6dcc6790f69 0x135222cc4d508b2 0xdc0af4ca39946 0x36f636d868c9b77) (w 0x107266eccdd0771 0x2e842d44dbf8f3a 0xf7c1ed86131362 0x370e2e888c89b83)))) (q (q (q (w 0x36da6e2c5c90d15 0x69c2bd4dc7873a 0x372e28d84da9b93 0x1a326e6c5d71191) (w 0x1cf43bc4dcf8db2 0x33cc1c481951ba3 0x80c2e04cf38232 0x163c4c486469ba7)) (q (w 0x375630581e69313 0x340a6e1cdc30d21 0x2cfc4914dd78cf6 0xf661ec83db082e) (w 0xf741ed8aad09bd 0x37662e98692955b 0x1b426edc0790291 0x19a2671c6cd19c6))) (q (q (w 0x14bc5064ddd858a 0x1b9449c890b1bbf 0x24e437d8a8d0dae 0x37861ee83db0dae) (w 0x8aa6f1c6971739 0x374418b4de580fa 0xd8c1dc4de7832a 0x37ae26084d49bd3)) (q (w 0x167a137c26f0c19 0x6ac0af4ded8b0e 0x11ec23e86d29bdf 0x37ce0d6857c9be3) (w 0x24d257fc36115fd 0xe2c18b4df58d1e 0x18326fcc2d71bef 0x37044984dfb84da))))) (q (q (q (q (w 0x370c4934dc18d2e 0x24e4485838b1b82 0x37d436c86e30dce 0x1a2a6e0c93511ee) (w 0x37d63718dc38bb2 0x1e1a6fec5d10d21 0x13a46e04dff9526 0x127c1ec4dc1926a)) (q (w 0x2b1441689fe9c03 0x3816400864c9c07 0xbda556c49f1559 0x2ab448f4e0786ba) (w 0x265c67d4aad9b82 0x33ee1ee849f12ea 0x370448f85311559 0x38264f186bc955b))) (q (q (w 0x13b43488aad1b31 0x382e267830a9b33 0x367c3dc8d9b0d19 0x247c55689311bc2) (w 0x366442b88f71b82 0x2ab604b80c291ef 0x14c42ac4d99895e 0x23de47b89349b37)) (q (w 0xee26cfc2e90651 0x8041144dc186ba 0x383634889349bc3 0xefa692c1331a49) (w 0x37347064e0f8f1a 0x13b449a4dcd926a 0x38067008dcd9b9a 0x1b5c706c4ed0d1d)))) (q (q (q (w 0x19e416a8d6e9c23 0x20b44c0869706fe 0x14bc37d87b5158a 0xf741ed8e111272) (w 0x1bfa709c8f707be 0x384c4938e158b9a 0x38067008931126a 0x311a709c3a50655)) (q (w 0x248c3eb8e17938e 0x1b9c49c89311216 0x37343478d170dc6 0x248e700891f09de) (w 0x1a5c5ee8e171029 0x380610083289b9b 0xc2a491c9231269 0x176437f4e178206))) (q (q (w 0x386e34183289c33 0x38760ed80ef0615 0x16c270fc26703cd 0x76c4bc45b183da) (w 0x388e267859e9c43 0x18f2712c9c10631 0xab450f4e278512 0x7f4158822a943f)) (q (w 0x113427984289c53 0x38b631385c29c57 0x38be1ca839b145d 0x7d2718c04303cd) (w 0x38ce2d485ad04fa 0xc2a71ac5871061 0x1ec271bc2e10212 0x218c00880170036)))))) (q (q (q (q (q (w 0x130407b87069c73 0x4844e083168e0f 0xbe271dc9951332 0xda4538480d901a) (w 0x172c71a4a718d2e 0xa54245863a9c6b 0x2f2633f8bc89c7b 0x38fe1c5852f14b5)) (q (w 0x39060db81bb1c0d 0x222a721cacf1125 0x224c098878f0106 0x16c0dd81b9159e) (w 0x39160cf815902be 0xb843c783c917a1 0x224c0998131147a 0x2a1444781b9159e))) (q (q (w 0x6ec34b8e4510d6 0x25f47214acf836e 0x223c5678159078a 0x13b4722886b150a) (w 0x1b9c45f88a30d2e 0x6dc0dd81b90db6 0x2b3e3c183b6950b 0x1392721ce211115)) (q (w 0x39162008c2b13d6 0x100461b837f1add 0x17442ec88ab116e 0x3042723c1bd0372) (w 0x52c0a480d9021e 0xb84723888a9c93 0x32446a880ea9c8f 0x1cc43e3882d028a)))) (q (q (q (w 0x14443de8995158a 0xc69184e10a1a 0x14bc457889b000e 0x1992001cd870d2e) (w 0x77c003c3f908a2 0x222c3788e210562 0x13640218e470d1a 0xc241a58ae70a0a)) (q (w 0x33a40848e37182e 0x154417088b1036a 0x1a5c1d9852f0d66 0x14441b18ae683bf) (w 0x12e40ef886b1137 0x14bc17686970006 0xd8c674886a8007 0x2604417878d0772))) (q (q (w 0x43c4be8c1906fe 0xb8445881b50006 0x391445540038a5e 0x175c2e88541114e) (w 0x43c0dc805b0456 0x16241a28c3483bf 0x7fc100824b0f1e 0xb8445881b503a6)) (q (w 0x30d66538144915f 0x87c52381df117d 0x4e445881b503a6 0x43c61a41df80ce) (w 0x424435836301b2 0x1e3a653c13906fe 0x32c6538d518216 0x2f745368c6c994f))))) (q (q (q (q (w 0x1a5c72188a70bea 0x1b6437188bf116e 0x390e17083090696 0x2e8a723c5d11115) (w 0x14946b74e439c86 0x100445f8a471aea 0x6f445881b50006 0xb8472188a31686)) (q (w 0x391c4554003994e 0x1bc2001c68d0006 0x85c2ec8325148e 0xecc44588b1036a) (w 0x1cac0378e489adf 0xee41a387870456 0xc941bf8339148e 0xecc17088b1036a))) (q (q (w 0x16245544d758696 0x7e4100878f0682 0x38840ec8d7500ce 0xc6b781b51116) (w 0x25e45a183091c86 0x2a5a001c2e1194e 0x35ec1154341893e 0x4e402d806703be)) (q (w 0xc2418380cb0f1e 0x77e17088b11682 0x2ccc3c7c3a319fd 0xc44b888b03be) (w 0xe17088b1036a 0x25f41bc80f716f9 0x6d460c88b11666 0x7fc6a882e10006)))) (q (q (q (w 0xb841bc8b7d0652 0x30640da897d1666 0x6d644588b10006 0xc1c44581db115d) (w 0xca40da8b410612 0xb84001897d1832 0xc706884a8007 0xc276884a836b)) (q (w 0x6e420085ac83bf 0x17d42c848af837a 0x22ac2e488a71553 0x1f1c4c38a4d115e) (w 0x6f40db8b670f92 0x22dc0ef8691093e 0x345a0dac1b50dae 0x6d445181df89de))) (q (q (w 0x311a0dac0031096 0x184c2d587e91056 0x391c45581bd0372 0x1a3c44b86e3116e) (w 0x212c2778b931866 0x30660da88bf0006 0x1fa441585371739 0x6f40dc86130b56)) (q (w 0x33fe2768bf6994f 0x19e42c984b907d2 0x6f40db81bb130e 0x35443f288ae9aa3) (w 0x329c45b85d3114e 0x228c34b80031096 0x6d445f88ab1832 0x329e001884b0dfe))))))) (q (q (q (q (q (q (w 0x354600186ff1095 0x207443585110d51 0x31b437887dd0f66 0x229c27685f50d1e) (w 0x35442e685c9116e 0x1a5c60c88a3194e 0xc42581b5117e 0x29b4354400385c2)) (q (w 0x6d645385f518da 0x385a3d9c10b1265 0xcc114493385c2 0xc45d403383b2) (w 0x2f1e1038bc68007 0xc2a500ca0109c1 0x4b44494c198d0a 0x48418c4ca78006))) (q (q (w 0x2be657c84e09aa3 0x26b26b7c8af1155 0x14943694d758512 0x1b5c3464d7b8c22) (w 0x2e3a721c5d91c43 0x6b41e94e498dce 0xe2c653831c9c97 0x6e42778d17117e)) (q (w 0x225c00188930376 0x35444254ca7974a 0x6ec0dc8ca71c9b 0x35ba653c0031126) (w 0x13a43484d6f9c8e 0x1ddc3f48d6f1c8f 0x293c4574ca7994e 0x22dc45388ab0bea)))) (q (q (q (w 0x222c2ec85d70ba2 0x3932527c1bd036e 0x224c0dd81b90dfe 0x1f843bd8a4f0006) (w 0x6dc0de85f50b22 0x6ec0dc8d509c9b 0x1a3460087f48373 0x5140a480d900de)) (q (w 0x22c40dc87790e5e 0x224c09081db149e 0x367445548b18006 0x212a6a8c6b7173a) (w 0x229c52786ff1162 0x14bc35b48b19c9a 0x22c44454e4d8d2e 0x393e372868c9163))) (q (q (w 0x394652788b1116e 0x22fa729ca4f0dfd 0x2b144178e3f1c42 0x4840dc87790ef6) (w 0x394444b8e531096 0x228c52788b1116e 0xe0018893194e 0x22ea458c5110abd)) (q (w 0x128454c40038006 0x329e0fe8cbe949f 0x32fe36f86271619 0x302459983a117a9) (w 0xda44354bd59a76 0x6ec06c80fd05fa 0x3026001888f036e 0x16fc69dc48315b5))))) (q (q (q (q (w 0x13b4542868e9ca3 0x302472088971176 0x2a16001888f1482 0x229c6a8849f1579) (w 0x228c2c988b70a5e 0x14741f486e5117e 0x135c3478d1d0a0a 0x2af60de81b709aa)) (q (w 0x6d42aa89e11aa1 0x30263088646836b 0x22ac4158d631002 0x1a9c6368d711aa2) (w 0x22fc24f852f036a 0x17d445b41b5916e 0x175c2ec88a718da 0xc720888e914f))) (q (q (w 0x1b6c0da88a298db 0x2af434684e90dca 0x21ac45d888b114e 0xbec17b80d901c6) (w 0x2a144258c6d112e 0x6dc0dd86790972 0x2904001888f037a 0x290463641b5930e)) (q (w 0x1a34453888a836f 0x22fc0db88970db6 0x6d445d89870d2e 0x6de72988ba836b) (w 0x1844100837f1a95 0x3934449888b0772 0x225c45f835d0372 0x1a3445186e50dae)))) (q (q (q (w 0x22bc45585cd1752 0x1dcc3c28003111e 0x22ec0da88270fca 0x2d9a001c1b71096) (w 0x13a445181b7893e 0xc45b87c90d22 0x1f946b781b51176 0x340a001c8bb036a)) (q (w 0xb9c19241b58c4e 0x6ee3b782f68373 0xf4a0dec67d09b1 0x11ec2bf484b8352) (w 0x21ae1c883b888f7 0x3244234866f0df5 0x222e246855c88d3 0x6d2447c6d71a9d))) (q (q (w 0xfa42ca41b58b9a 0x224e0378a988b2b 0xcaa44bcba11739 0x215a451c15d078a) (w 0xf7c2c248579246 0x9be231826e87bf 0x38aa2c2c5cf1c51 0x173c65348a78bc6)) (q (w 0x22be36f8bd49157 0x276a45bc24f1925 0x14f423948bb8546 0x1862b2806088e7) (w 0xb46168823905a5 0xb4e2a584350a99 0x32ea2a5c2e51c39 0xeac6af454d8982)))))) (q (q (q (q (q (w 0x11ce2488472917f 0x3192030c15100c1 0xbea491c00301c2 0x1b746d349db8396) (w 0x26644ca8e24950b 0x12f408a84e2957b 0x1a325d4c4011743 0x175c1124bd58bb2)) (q (w 0x10c2cc83f898cb 0x40c5fb845918db 0x127c2fa8ad29927 0x204403e83e4994f) (w 0x20460df8685006a 0x160c65dc4010b51 0x32764a78c9c9a97 0x13826a8c04d03e9))) (q (q (w 0x7fc1144d5f822a 0x2f0c3e44d6f80fa 0x138a6d3c5f515c6 0x17dc2c74e1d8802) (w 0xc62712c67307d6 0x34c2714c12705be 0x7a470b4d3181fe 0x1b3c16941e98206)) (q (w 0x43c72242d38792 0x149416981571c57 0x25142ec894685a7 0xb4c36a8949179e) (w 0x7f4147828b127e 0x287c111822d03da 0x3c4a1893d1666 0xd2c171867f0106)))) (q (q (q (w 0x1ecc08181d9061e 0x13ac0d6815e8517 0x20c60e815a85a7 0x39063d9810305c2) (w 0x132c0228461013d 0x11862888cc0813f 0x30ac4aa84e711f9 0x105c581879d0fd6)) (q (w 0x11844af44e78802 0x199c24684e710fe 0x7f414786cf0bb6 0x259c599446183da) (w 0xfcc307846109cf 0x27c26c83e907ee 0xf1c1e48223045a 0x20c00781a90782))) (q (q (w 0xdcc1a582e10cfe 0x40c0ec830f06ea 0x27e27687b30d0a 0x2ccc50f828f0445) (w 0xb8460e44618bda 0x17541374e538f66 0xfdc38685a1008a 0x27c72981569cab)) (q (w 0x30047208e550516 0x27e081808303b2 0xf84145c52309b1 0x176a720c42d0872) (w 0x171411182290586 0x1184720806700d2 0x30040e1868505ca 0x394e1ba836d0616))))) (q (q (q (q (w 0x2b4a72ac3f909b1 0x395e24f85f50a22 0x39664b6888712a6 0x22bc2888cc112e1) (w 0xd2c72c8967110e 0x394c0df815106ea 0x40c04f84ed02a6 0x394e4b38a1e915f)) (q (w 0x1a1472080670446 0x152c0ed830b0386 0x27c0818153115e 0x22be1ba836d09da) (w 0xf1c11181fb09cd 0x1a14720807d02ae 0x152c0ed830b0386 0xdd4276809f0206))) (q (q (w 0x12d433344e7915e 0x2ccc21884370bd6 0x8b410181fb0bb6 0x6a41e383c90446) (w 0x390403e815708c2 0xc2c0e1868505ca 0xdb4276809f0206 0x13b44b3446186ea)) (q (w 0x396e2508ac0896b 0x241c42289710a22 0xdd43678e5d910e 0x16cc241840a9cbf) (w 0x379472f829500da 0x19f41f2893b03f6 0x18c4205806c9cbf 0x13f472a4631852a)))) (q (q (q (w 0x3972730c549085e 0xa5c0588e610da6 0xcac1ba85db0c62 0x161472c40b183f6) (w 0x39040fd8de50162 0xdd41a584ed1cbe 0x27c25a8a1f1666 0x139c23081bf06da)) (q (w 0x55c1e483c10352 0x3952058c103115e 0x1c1c0b7842f0a02 0x40c05886318982) (w 0x22bc1ba836d013e 0x204472040b189ce 0xa2a408c1bf0206 0x18d42e1428b87f2))) (q (q (w 0x397e36086869cb3 0x398e24f84a11085 0x2c403e86311021 0xdd445784e708c2) (w 0x2c604f810306da 0xb942768de5126d 0x118615681030612 0xb9427681fb126d)) (q (w 0x1b52273c1030612 0xfb438246318c6a 0x12f471284290b26 0x138469586730976) (w 0x241c096849f008e 0x25944b6893712a6 0x1f244c3813d10ae 0xc2ac87c7132a)))))))) (q (q (q (q (q (q (q (w 0x2faa695c531115f 0x55c1e5813b0526 0x398431886ea97d7 0x141426c83f90856) (w 0x176c5f583c51a56 0xab427384610442 0x28f46d484ed013e 0xb9434286830cfe)) (q (w 0x2c418781c70612 0x259c12544618206 0xc241718cd308c2 0x40c058830f03a6) (w 0x394c1ea446189da 0x176e288888689cf 0x139c0cf8531115e 0xb946698da9013e))) (q (q (w 0xc3c0e3830905c6 0x13b408180b1147a 0x1974115446188c2 0x25c2273c0850ece) (w 0x141448388451cb6 0x1a146d483f909b2 0x13b40818a3d0612 0x128458946318dbe)) (q (w 0x43c4ae88450802 0x10b403e858502ae 0x29e414884e70c62 0xc241728cd30796) (w 0x14c416184ed0206 0x67c0d48e5c89cf 0x28f404f86df09ce 0xc24171824b09da)))) (q (q (q (w 0xc3c0e98461096a 0x139e0588cd30206 0x102c21584350515 0x1392036ce4100da) (w 0x1614036428b93e2 0x67c0a881550522 0x139c51083cd1612 0x118416184b50496)) (q (w 0x1a1417282e303a6 0x36a41848cd3061e 0x1b604f81030162 0x1b4425f86390a91) (w 0x88a058c6870d9e 0x76c49e415583f6 0x11863ec8bdc8817 0x1b6276806d128d))) (q (q (w 0x1efc25ac54b0a99 0x12d2273c1031a86 0x324c40544b580da 0x38322a5c30f0d0a) (w 0x152c18446318792 0x1f40ad89470c62 0x250c27384b50f7e 0x12d6036809f0206)) (q (w 0xc24273c6851971 0x360a2a5c1031b52 0x2b044b846399a82 0x19f434084a10162) (w 0x221c12585111926 0x20644228967120e 0x6a41e083c90c62 0x40c110815f02b6))))) (q (q (q (q (w 0x6fc1ba836d06e6 0x1b425a854b0602 0x379440840b1813e 0x76c1ba809f0456) (w 0xf1c10e815e8603 0x76c2a68300843b 0x876081806d043a 0x19c349854d126d)) (q (w 0x8540af815b0792 0x40c0ed80b1043a 0x2c604f806d0a96 0x1f450f81550495) (w 0xb946518e410876 0x2c418581c30d0a 0x152c1b9836d06ea 0x1b6036809f0206))) (q (q (w 0x27e2e285ed1765 0x2c616b835d14f5 0x5c008801b0fa1 0x11ec2bc41559082) (w 0x12ac28f857a843b 0x9cc13e864e8603 0x11ee3788e0c878f 0x12d607b88e30a99)) (q (w 0x147e08d853b09c1 0xc29c853d145d 0x18c634084d88a97 0x15623b3c11b0291) (w 0x2c423ecc55d0886 0xc5cf480b8006 0x21060018b5c9023 0x1be237ac0030de9)))) (q (q (q (w 0xc38246f98006 0x1bf600186fc8e0b 0x1d62381c0030e05 0xc54147598006) (w 0x1d6e001875a915f 0x1c6a3aac0030ea9 0xc38e471b8006 0x8de00182368e3b)) (q (w 0x28ba471c0031251 0xc00449298006 0x27c60018c528013 0x38ba510c0031acd) (w 0xc4064a2f8006 0x13f627e85488007 0x252a406c48f1251 0x7aa53cc5d10bae))) (q (q (w 0xfac2c74a7b9756 0x13b44324a839252 0x3b407c89369623 0x1c0c3a681f696bb) (w 0x27ee4fd82f6973f 0x2ece1c885371301 0x6525f5c7030eb1 0x73a629c0c5018e)) (q (w 0x26b41944c938e82 0x8042e585be9947 0x2141114d2b8b0e 0x359e31f86649a83) (w 0x36a6417878d0771 0x7d25d9c3911766 0x1a426f2c7550e96 0x5c3df4e2f8bae)))))) (q (q (q (q (q (w 0x39064a1801b0022 0xf42729c7050851 0xd41124e5b8346 0x7045914e5d8456) (w 0x163a730c5c31647 0x1f0428a4bc19782 0xa44d547518ea2 0x2e2732c2f705f2)) (q (w 0x399e03f8c290126 0x1e9a0f1c1e30b45 0x2b22734c52d0a4e 0xcac1938ac983f2) (w 0xcac56488f89cd7 0x39b652386d49593 0x2352737c38919b9 0x46c2704e718ba2))) (q (q (w 0x39c43464e738a82 0xb0c46a4e758786 0xd544944e7792c6 0x39ee02f8ada9cf3) (w 0x16fa73ace7512cd 0x31bc4814e7d8b8e 0x31be1838b1b05aa 0x39fe2df806b0b79)) (q (w 0x3342740c5ef0bda 0x334621d84370a92 0x3a0e0ae80cb02bd 0x26c2742c10102bd) (w 0x184c2444e878d2e 0x12245d18cd08913 0x25641e1837f0532 0x39d673b89671cea)))) (q (q (q (w 0xf0c73bc5d70d19 0x23544b38e75129e 0x3a262fd89289ceb 0x1b3a745c6751975) (w 0x35841934e8d8db6 0x4041694d61864a 0x39d474689669d1f 0x55a73ac5f10bda)) (q (w 0x13cc4944e9181fa 0x1aa42c882570662 0x33c45ee8d3704f6 0x17842c18bcb0bea) (w 0x105a5e5c6971256 0x166c1f48e938802 0x3a562f785eb0bae 0x1ae474a8bcb1939))) (q (q (w 0x268452689c71526 0x1ff43fd87ff130e 0x10c42518a530c9e 0x1a5c309843b086e) (w 0xb040aa829912ce 0x258c218843b086e 0x39d44b588d50586 0x554738895882ab)) (q (w 0x16f47408ada8877 0x10dc2f6843b14a7 0x5560aa89590bde 0x139221dc1211579) (w 0xfec5aa4bcb8242 0x5544b34b55865a 0x39d60e3859c82ab 0x3a0618c86771b19))))) (q (q (q (q (w 0x8fc2ce8e310b35 0x19e2718c5ef0bd6 0xf7c33c4e97897a 0x3a6609384e087bf) (w 0x28425e6c0671799 0x1392508c52f0242 0x15ea74dc52f1b2e 0x20046654e9d8a3a)) (q (w 0x253c504859c9d3f 0x17bc2f58249048a 0x317662e8d8c9413 0x294a750c35d076d) (w 0x10dc2f689670ba2 0xc92529c8d50bde 0x96c2c84ea385c2 0x27e4568425784ae))) (q (q (w 0x55448b8299077e 0x1a145558da684b7 0x162c1fc89f9838e 0x4244bf830f0612) (w 0xd8c47688831412 0x245c218834b06ba 0x154c3284ea582aa 0x3a52621c5f51886)) (q (w 0xdfc621894f093e 0x149454988010daa 0xefc12d87870f12 0xa642f685f11d4a) (w 0x258c48b8a5312b2 0x96e0aa868d0dae 0x259a621c27f1251 0x373c4a14ea584b6)))) (q (q (q (w 0x259a752c9671d4a 0xd745b14ea789d2 0xb8408788ed09ca 0x245c14c83250656) (w 0x26144ba4b6382aa 0x1e0c754c995138e 0x2d8c1bf83bd1d57 0x14bc2008a111206)) (q (w 0x3a9c4a184ed10c6 0x25640aa89170532 0x3a944b5896714a6 0x1b8c244896296c7) (w 0x259c5b186909d4b 0xc2c07d837a96c7 0x92411f8ea7860e 0x34862978d209d5b))) (q (q (w 0x2f12757c3611251 0x2d8c46a4bc58802 0x157474f87cc96c7 0x1b344b18525093e) (w 0x259c2eb85d9129e 0xa642f685f111aa 0x17d44a74eb196c6 0x42426d4eb38bae)) (q (w 0x163c1ae83e911da 0x1e344c388830776 0x201c3fe85050a22 0x253c3288b390b06) (w 0x259c2eb86891d66 0x256448b8299093e 0x197c165896314a6 0x55411f8b631d62))))))) (q (q (q (q (q (q (w 0x3acc4b34eb5848a 0x15743e688010ca2 0x17c436a8525093e 0xdfc4b182990bda) (w 0x8fc12282cb1d6a 0x5545b18eb10cbe 0x7343a187548cbf 0x250c36c89668e87)) (q (w 0x2e8c4b34eb18cbe 0x197e32f89431d62 0x175c4a782990911 0x2d8c46a85d912c6) (w 0x294c4ac865f12d6 0x25ac0aa89170722 0x3442244c9670cbe 0x29345e2465f86fe))) (q (q (w 0x84c2ce4b63932a 0x12242f785eb0432 0x34463ad87f8978b 0x24a2758ca0911a9) (w 0x4141bd4eb58c2e 0x25e434380cd0f02 0x8fc10882e11636 0x17bc12482450be2)) (q (w 0x12241098a5302aa 0x218c08c8b5a820b 0x55448b82991d5a 0x4140ff89030426) (w 0xc0c1a580d90912 0x8645c78966847f 0x25ac1c58ea50912 0x55448b82991b9e)))) (q (q (q (w 0x240c10c8a0912ce 0x2564244810503fe 0xa6450c424594a6 0x4140ff890303da) (w 0xc1c16a8155122e 0xe242448213047e 0x7fc4818155122e 0x25aa11fc489020a)) (q (w 0x245c14c8a2904b6 0x7fc48181ed02aa 0xb541228943020a 0x864109823f0616) (w 0x1fb2082c9670912 0x1a4a109cc2b1c1e 0xd74109423f89da 0x7b452989590532))) (q (q (w 0x23b40aa89170912 0x23545e2894f020a 0x17bc2f5859c820b 0x84e5348db682ab) (w 0x393441689f715a1 0x25ac122c52f0c26 0x17b405b89590db6 0x250c37289630bde)) (q (w 0x1af2124c68d0dce 0xe2c6cb89c11076 0x2eca12dc52f0242 0x314732430386ba) (w 0x7cc16b82f9062e 0xd745658aff17ba 0x20bc3b7877b0d2e 0xe2c74388271342))))) (q (q (q (q (w 0x1e064ca8e1c8913 0x2bd41dc866f0f06 0x2c4c29286d506fe 0x17c4090849f0802) (w 0x17bc2f68d0312b2 0x92448b86d91286 0x258c2fa86ff10c6 0x2826758868d0dae)) (q (w 0x127c200810f1625 0x24ec514c5311433 0x256445a87b30e16 0x1b5c4b185ed1a06) (w 0x1a1c34686d91286 0x23542f785f105c2 0xc3a45aca091206 0x4241fc830913f2))) (q (q (w 0x162c36c89430862 0x240e34686d712c6 0xd2c481897f11a9 0x245c45a83631106) (w 0x288245aceb10492 0x1dc4ca8a4d1a6e 0x14c42ae8a990f8e 0x17842c18ca70a0e)) (q (w 0x2564200849f1256 0x36242f785ed1a06 0x1b5c4b186d91286 0x240e37f88630d1a) (w 0x1a1c3d082d50375 0x5542628e95038e 0x240c4a7859b1c62 0x22d4476835d093e)))) (q (q (q (w 0x92448b85eb0be2 0x17bc2f68d0312b2 0x1b5c4b186d91286 0x1d3245ac6910d1a) (w 0x24ee71989038e06 0x1dc5268121022a 0x34843e38b1300e6 0x12342ae85830802)) (q (w 0x2dc332852f12b2 0x17b427489430de2 0x41449585ef0bd6 0x1bfc43182490d1a) (w 0x1a4445a89f992d6 0x281417b4a099d62 0x14bc16a848d0aba 0x250c37886870cca))) (q (q (w 0x17b42f884e9098a 0xd744b5868d020a 0x17bc2cd8249122e 0x253c0aa81c70bd6) (w 0x1a4450488ed13f2 0x169c54e4105916a 0x14bc6cb8e9b1382 0x556090838b04b6)) (q (w 0x412124c5071081 0x175c46a45eb9ce2 0x127c4fe45ef929e 0x176446a48b58a5e) (w 0x35c24fcc10512c6 0x27e42fa8a09893e 0x154466886970a5e 0x28224fcc5eb12b2)))))) (q (q (q (q (q (w 0x17d434b8a098a5e 0x1b6c4b586e512c6 0x17ae2f5895913f2 0x17bc2f58ba51285) (w 0x19cc65d45eb820a 0x20a454587e712ea 0x1ae22f7c52f1c9a 0x27e630986971a2a)) (q (w 0x294e24f852f0aa9 0x18546a384bb1441 0x33c42c7864707da 0x261c4ca8a4d1002) (w 0x15743e487c70f9a 0x160c49585e1093e 0x175c4a785f512b2 0x17c4671852512c6))) (q (q (w 0x10dc08285d10bb2 0x10dc5d18942886f 0x10dc7068862886f 0x19241da89b0886f) (w 0x26843fd882b17ba 0x17d43f28a4d0fd2 0x352c4d8c6970c26 0x10dc4b58a698c26)) (q (w 0x17644b185eb122e 0x17444ac85d7129e 0x289c65d4437820a 0x1dec6374a9d8c8e) (w 0xed43e981c711da 0x369c59c834b06ba 0x2b2e24f8ad315c6 0x136c34287b307f1)))) (q (q (q (w 0x10c6218810909aa 0x4841098b3b1625 0x2d8a2f6c5ed0be2 0x157454c87c71aa2) (w 0x23b41ae85ed0a62 0x1d5c441874d0862 0x141428385110a1a 0x235449585e11596)) (q (w 0x2a7430b86150802 0x10c64a78583093e 0x26943e3866f1a65 0x178624f85310aaa) (w 0x17b62c78b3f082d 0x144426d80fd1105 0x17b41f485e10a0a 0x245c200843110c6))) (q (q (w 0x253c4b1849f0b06 0x178634c89288863 0x134c26b80fd0a45 0x3acc21889428be3) (w 0x17444ac85eb0db2 0x1a242ec89630bae 0x10c608288d5086e 0x163c21bc40f0c8d)) (q (w 0x209c41589871002 0x26c463383911d0e 0x10c44b586130bea 0x25644a789630b06) (w 0x23542e885d70bb2 0x4162f58917020a 0x1d9a218c0fd02b1 0x1c9a2f5c3bd16b2))))) (q (q (q (q (w 0x32a41df486396a6 0x23564e0883a9107 0xe2c0908a0d137e 0x245e5478b9c91db) (w 0x1942495c9b118cd 0x1f9c65d4943892e 0x2e7448b88290ce6 0x2f9248bc4010c26)) (q (w 0x79a4a7c0d907d2 0x14bc5e54959807e 0x14cc30e86b692c7 0x12ec29c84de92d7) (w 0xa42c94a8f8802 0x2b2e25e86fc953b 0x2bfe34c84f30d51 0x15642ae850718a9))) (q (q (w 0x45408f87049677 0x2d6634d85e0967f 0x2ece34d83550d55 0x2b6a5e2c3eb0bd9) (w 0xa8c1db4bcb80d2 0x100c37e4be586c2 0xcde16c833698df 0x484027804d1d01)) (q (w 0x334638e8748809f 0x7da68ac6e10da5 0xe143ac4cd199a2 0x4144b34d21871e) (w 0x259e0838b84820b 0x20926a3c4b10ccd 0x35c6298812d1382 0x35c224ec50d0939)))) (q (q (q (w 0x9fc3274d71932a 0x39c609786fc9c63 0x10c2740c10102b5 0x17fc3554431833e) (w 0x21cc61788749d2b 0x7b42e04ea59112 0x3ac634d86aa9d5b 0x1ae2759c64712c1)) (q (w 0xa9c3284eb78716 0x10a420187049d73 0xd640e482fe9d77 0x3afe1b08e949d7b) (w 0x92a760c3511d61 0xca41cf83a30382 0xe5a761c105064e 0x189c61d43978d3a))) (q (q (w 0x2264523469d8b8e 0x1d5261dc105074a 0x21c2762c383071a 0xec70f4ea59d4a) (w 0x70c0e083249c3f 0x161c3138e7c9d8f 0x3b261d286d09cfb 0x1c260b181250e11)) (q (w 0x316a765c5c70b35 0x5e41dc4c5b824e 0x3b2e2c38eca9d9b 0x92a1d0c1050741) (w 0x414401424b820a 0x2ad60828ab49007 0x1fd23eac1050fa9 0x41458647f5820a)))))))))) (q (q (q (q (q (w 0xde60828378961b 0x2cca552c1051549 0x4145dc4b33820a 0x2f5e0828bd69773) (w 0xd1a5f6c10517d9 0x4145234347820a 0x2e360828b8c948f 0x4247cc10511f1)) (q (w 0x4145dd4011820a 0x2e660828b989777 0x5a614c1051851 0x41400d4017820a) (w 0x21e608288788037 0x32aa618c1051861 0x4146614cab820a 0x33a60828ce89987))) (q (q (w 0x346215ac1050569 0x41456a4d19820a 0x35ae0828d6a95ab 0x32fa50fc105143d) (w 0x4147354cbf820a 0x39b60828e6c9cd7 0x399a730c1051cc1 0x4145914e67820a)) (q (w 0x4160828ac89647 0x2b260cf81ad10f5 0x1d625f6c6e917d9 0x2fd43d64ecf870e) (w 0x3b4e1c989289da3 0x4400d80170f5d 0x1b8436f89449dab 0x3b660b180c89daf)))) (q (q (q (w 0xe8276dc079108d 0xadc1d04edd86e6 0x167276fc3cf07aa 0x3b862ea81d70c0e) (w 0x3c00a81c11da1 0x113a768c0190386 0x6c3c9408d811a 0x287c1e94ee38022)) (q (w 0x112c3234ee58742 0x15602a8e328897 0xbda773c35d0d61 0x172c6f64ee98ce2) (w 0x399412783b69bdb 0xd643ac4eeb85ee 0xd8c4374eed869a 0x3bc677486ac9ddf))) (q (q (w 0xc2a779c40309c5 0x164a77ac1c3037e 0x18443694ef78b06 0x3bce0978ef29df3) (w 0x165a77dc08502bd 0x76c6f645978bea 0x33e067818a9dfb 0x3b7c1b783771dc9)) (q (w 0x1c40a4436f8dc2 0x28e60998a3880e3 0x3b9615882bb0495 0xdba77fc11b1b29) (w 0x76c58d436f834e 0x3c0e71a895e9e03 0x72082ca470209 0x3c16008801b002e))))) (q (q (q (q (w 0x13ea783c1c70b21 0x72417b44fb8d32 0xba47004f0986b2 0x3c3676283b89e17) (w 0x92a771c0171dc5 0xb847004f0f873e 0x380434188309e23 0xb5c1ae82f89e27)) (q (w 0x3c5e13d81f69e2b 0xc92714ce2918b6 0xe8c7874f198402 0x1ae630d86b89e1f) (w 0x3c6e71a86a51a55 0x2b5278ec4a70af5 0x186c3244f1f8dd2 0x70c70088ac9e43))) (q (q (w 0x3c4e2e78f129e47 0x105a792c74b0f4d 0x9c4814f278886 0x394672885c09e53) (w 0x1a942df4f2b8ba2 0x3cbe59b864e9e5b 0x319a798c531128d 0x2d8c3e349eb93d6)) (q (w 0x2d0c7618c109e67 0x1e3c5994ec385c2 0xebe1d78ec68f1f 0x1e3a5eac6e317a9) (w 0x39ec115478f85c2 0x120c12582bb1e6b 0x26b441882930d4a 0xb9c341832b0ba2)))) (q (q (w 0x17443464f378652 0x1adc6ce88e89e73 0x27345ee4d9d973a 0x3cee31585be939b) (w 0x3cf625484ad1025 0x20426b6cd6d1b19 0x17449b481188ea 0x11cc1fe8d7e9e7f)) (q (w 0x3d0603c88449aff 0x1a4a7a1c1a30795 0x2cc45754f458dc6 0x174431a8d029663) (w 0x1e8f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,51177427936563469212387987540404125700),(3,596759038729728526199278665860),(4,19949194611137382822494212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(23,126033025614159698469126149),(24,515044718053547161499015979150),(25,8560104494653659848837),(30,68916889231285583149793437),(32,120960776290437),(39,12618969092540065718279),(42,108209708004949294739537943),(48,37056632180424777868648959363538632844),(49,13825794191),(54,1008912431551160473),(56,1261021641035620359),(70,1052281677784264068520481103889),(79,631419243840446821342454792354),(88,571992890495377446),(91,9187550532977523703905),(100,130869245464505973024653331),(103,66497856775238581576958099),(106,100067639189659),(130,9408663730893022838934),(137,1396149973036507155),(155,12215058583),(156,104465887043719),(170,38387896242242553723150361),(182,9224371956933029240979),(186,86441664509200697686990870),(196,66498963579883003948712076),(199,1040437078246555702),(218,1148554810352263394),(219,23623245921),(220,104466155495590),(221,1950091627557437476),(222,138003474841748),(230,1315079681447600132),(231,1315106069726666756),(232,1315106070263537668),(239,140204444491929),(241,8707908163811694452869),(243,810742502202318980),(244,8412530547011920011396),(245,1026919682631049348),(250,1324087980348203014),(251,1324114368627269638),(262,819750800968704134),(263,1035923583082487942),(264,1035927981531652230),(265,2398355985748178935833),(270,9445746396616225054880),(283,1806001728584532012),(287,140754200363161),(290,69826572509281),(292,2576140873485902440565880637571116),(293,102266259734690),(299,1603336999258267693),(301,4685968444011913338905),(302,126034501461787381667758092),(311,16108069005),(315,1288081173763186710),(325,194070111109142),(326,837769598330101906),(346,1085473625552068770),(356,1927591222076416020),(360,1080969475564830864),(361,1013416029299310728),(373,139654822838458),(378,11363464595622852853780),(384,77380144799411770892746909),(385,69825498456117),(394,11437445232199360462895),(399,508960090515619862),(411,126035017979635242799374362),(416,508960090381402120),(419,105015844151461),(420,139649251811423),(439,9408852893622244491421),(444,851279847053607069),(459,210015244501051),(464,1148524020670759074),(471,9371810782839771087011),(483,1657386790648406055),(491,80273342496835),(492,125351909523523),(495,126045163959114853190877234),(496,887298196832829572),(497,896305396087570564),(498,950348591616016516),(499,124804368744580),(503,1459221259950268420),(508,125358017388676),(517,8264956589474239512672),(518,62870046267194771252543621),(532,15053020595190753755202),(534,923326993851793540),(536,972883632921452694),(537,932334193106534532),(539,13577312605488510722117),(540,986377388634980484),(541,1860038326841819161),(542,119860593524899),(549,13577312605486631723077),(551,128452353245149422426816524),(556,118761350340756),(560,114861087454136391097090084),(564,115465403821325875768074319),(569,227057674887247),(571,1544795152240623686),(573,9372067517708096766105),(580,38387564200832184520990773),(588,1878056575118319633),(590,193520556679185),(602,118759403888787),(609,8560158544446727987336),(627,1026939474309972100),(637,15385007946422381330458),(638,123160269398222),(639,139654822863034),(655,188022595928089),(660,1585336894333083677),(677,314468810017930061361778638892),(678,125358822563987),(685,1715924790651093072),(706,1085494515534733448),(708,15436906723),(714,13134969048988199436324),(715,1603343596529418276),(728,13208620918393862373446),(731,1121523314164293758),(732,2924887),(749,136349911621725),(752,304565289076457720656460890156),(755,9371635123209427206198),(757,292768063860973576),(758,3984951637365066612804),(759,69826371182689),(760,67707889651728353072808089),(769,2271899778577775274351287710793772),(772,633898146676441616215547707565),(774,131957301805228),(775,130307430383788),(784,13503521126143398363182),(785,13503584177088541343790),(786,13503584176538181550126),(790,9445881516150522241214),(792,124809335308436),(796,3984960646214394019876),(797,1080995317645164718),(798,1144046262788145326),(799,1144045712428351662),(815,100616454529047),(828,1878068121400131634),(846,1148550411634647238),(850,1144046262788087982),(860,14093884496544566591535),(865,141304090280127),(890,1751936540138848260),(891,210015244730433),(892,1769950938648330244),(893,1540300898059305030),(894,1787965337157812228),(895,16712007833),(896,124824616366434476418564115),(897,1823994134176776196),(898,1842008532686258180),(899,99516138307731),(900,15827675737901976682515),(901,137454121574547),(902,1044961022799282309),(903,226505905651804),(904,1445717610041311280),(905,594278926303732231058777817224),(906,3318029),(907,3318031),(908,3350799),(909,1751958533056086060),(910,1769972931565568044),(911,124826092160020613624643610),(914,3350805),(917,3449113),(919,3514649),(920,3547417),(922,3416349),(923,3514653),(924,3547421),(926,3514655),(927,3547423),(929,32038674276312695781498884),(931,3350821),(933,3252519),(935,3350823),(936,262472305979671133941301526556),(937,14499618272979467206722),(938,1783483730447679532),(939,14942340130748496445506),(940,1819512527466643500),(941,1842030525603495980),(942,1824016129577287746),(945,3350833),(947,18790686728),(948,3121461),(951,3547445),(952,2398346971949840908296),(954,3449143),(957,3547447),(958,3252549),(959,3318085),(960,227056064020502),(966,3547457),(967,7121294493398921978018),(968,80273342496875),(969,92368775725188),(973,3023177),(974,3481929),(975,235850613440520),(977,1026900988382969956),(978,864771401797632064),(979,14610298737421724516418),(980,1143994578694602878),(981,1080944183911415920),(982,819735405523927094),(983,1035908187637710950),(984,684627416702812184),(985,99517749076101),(987,188021186387990),(989,572007734573498423),(991,1008886589873487968),(994,810728206269186100),(999,3579082725450198777904),(1000,657604719426961424),(1002,1040435979809554582),(1004,193520556818509),(1005,3449189),(1006,3481957),(1009,36876406957859438825275430),(1011,3449191),(1012,3481959),(1015,8892375605650314944687),(1016,14462814868921438027822),(1018,77682671420237203461447816),(1024,3481969),(1025,4422080338314117699579800034803847),(1028,4685981938318121033781),(1029,63473212966840620113051787592276123692),(1030,2150175605558518084890695901233196),(1031,103915929854108),(1032,2251609932265689667761881548546063),(1033,136354073264332),(1035,1715933586945458268),(1036,1116993323170717828),(1041,9482770505094212337776),(1042,170428664832050),(1048,8560329705973257527465),(1053,1724912745834758166),(1056,314470321470415540720478142508),(1061,9445602264932789985425),(1067,548888),(1068,8523276341),(1073,1265571975343423510),(1077,175930383802428),(1078,77380144857964065217847501),(1084,1148541615004549255),(1089,2398346971949840891912),(1093,193528073035870),(1095,140204444623079),(1097,617046481572593734),(1099,13245334269153927553118),(1101,549492487161913373),(1102,8855301951524280041616),(1104,572019281861468189),(1105,636366469308212113727013699720),(1107,15053034108739421585474),(1109,1085494517078286505),(1111,47522051017484428944849675546773340177),(1112,193520556703773),(1114,1932114066714402908),(1115,1711563578248929325),(1117,62128581517357),(1119,9445881510650816422063),(1125,9408969986663605567636),(1130,14131746243215284953110),(1137,14648255077279420563460),(1142,572008834085085209),(1147,1491011),(1148,9408663734191759048854),(1153,1328598175166021636),(1158,92369245610118),(1163,572024230469492830),(1168,1657386792057839633),(1169,14942159953224739758086),(1170,126455917371444),(1172,262470492037476332793191841836),(1173,4685981958111746375745),(1174,139650191073343),(1175,170428664832053),(1177,100617461989529),(1179,136349240836228),(1181,7261357683376656222105742725922820),(1185,1657386792527700016),(1191,118753497489429),(1196,810742502202318997),(1201,12618144956901021376537),(1203,1031445275443699845),(1205,14093884496543895789647),(1209,175926223011895),(1210,188023401332818),(1211,1540287703919771727),(1212,100617461989524),(1213,2892057),(1214,104465887043734),(1215,846776247090651269),(1216,210015244501054),(1217,210015244501047),(1218,1720444882952806462),(1219,3416421),(1220,34156213174253781957345348),(1221,154487692509206),(1222,423376849557700616),(1223,53331011772424),(1224,188022998482966),(1225,188025012019225),(1226,3383639),(1227,2810185),(1228,3383607),(1229,2547993),(1230,2287643992258225815572),(1231,210015244525623),(1232,3416445),(1233,3121505),(1234,4501491996077509541968),(1235,549498534677430364),(1236,549494686386733133),(1237,30225580658762184805892100),(1238,1071984270166614182),(1239,153935319080980),(1240,13245334264205454123073),(1241,950367834143244420),(1242,1153061708313116883),(1243,369333654029254676),(1244,154487692607510),(1245,423383446627467281),(1246,13023973324872827199510),(1247,12655038443398636167190),(1248,188022797000726),(1249,1396149973036736534),(1250,170428463505461),(1251,3383679),(1252,3137917),(1253,69825162911804),(1254,1661895340293136444),(1255,4501514521223411499088),(1256,11363464594523139842073),(1257,11363568183911840456729),(1258,188022998482969),(1259,1612349146651205702),(1260,990910679371653273),(1261,11363649242107861958661),(1262,2271904730338006202848682145497134),(1263,2892087),(1264,3137889),(1265,210562987049040),(1266,77077323035185857238147232),(1267,1148554809748234456),(1268,226505905651792),(1269,12655038453846748471366),(1270,1400652473018236948),(1271,128105990357056),(1272,3456759802610970293228846808983953707041439748),(1273,226505905635408),(1274,436900847076130886),(1275,3514721),(1276,4685981958111746310204),(1277,1445688469291941924),(1278,1932097572764876880),(1279,210015244632158),(1280,14094852773213029253142),(1281,1148524020133937302),(1282,2892085),(1283,210015244632126),(1284,4686022496006420881505),(1285,226505905651741),(1286,1720444882952658999),(1287,2810177),(1288,4685909879623900332057),(1289,4685968442362645954608),(1290,4058747612062395187222),(1291,2398355982998929981462),(1292,680105673052921950),(1293,1387141674270367780),(1294,84122639171612),(1295,869296994543542434),(1296,6936846556150277311807848685182980),(1297,92369245610036),(1298,1724940787072729168),(1299,3023207),(1300,83020712042593),(1301,1143998427991883828),(1302,1607847196626649136),(1303,2576128490155799620174094440783916),(1304,103366241001619),(1305,12617949331),(1306,1261037034399662085),(1307,1585329197751713884),(1308,855784545856987271),(1309,14093884491596093440062),(1310,103366375415956),(1311,1044962122310688903),(1312,3416373),(1313,1265544484197122068),(1314,8781695141206178586793),(1315,1148522920622260386),(1316,3137857),(1317,127554691555464),(1318,3383655),(1319,436900845599203336),(1320,116010759012502),(1321,1585336895406874716),(1322,114861087454132540591841333),(1323,8560329678483520290951),(1324,99517748977725),(1325,14094852773211955249174),(1326,1860056471401119766),(1327,65287455004398081054048273),(1328,10478187516018175410188),(1329,10939973686),(1330,77380144857964061660651685),(1331,170428664832038),(1332,572019281996062785),(1333,1860016886029533206),(1334,3121509),(1335,169882734526524),(1336,1711437683899146269),(1337,4686022493256701952060),(1338,2951794317512816099336),(1339,226503757905980),(1340,1121524411662123108),(1341,76775202125622708045914244),(1342,1603340847750209572),(1343,549489736436662332),(1344,7969754636151019479173),(1345,484580037223544979833145699940831188074540),(1346,77077913344508114605703313),(1347,11990861078954968186946),(1348,14020498389000646508652),(1349,3449175),(1350,3137879),(1351,188025012019291),(1352,9445818464106941358256),(1353,3449161),(1354,436900846270709768),(1355,436899746759098376),(1356,436900846270726152),(1357,3137847),(1358,13134536697924198506501),(1359,1441221704109449264),(1360,279256165937225748),(1361,1396149973036736550),(1362,8855482116403384385732),(1363,4686022487209388245054),(1364,1603343596529664036),(1365,115461875466333),(1366,62871706577752443885592712),(1367,2398355985748044693540),(1368,208923115077692),(1369,1126024165750956215),(1370,8855482116403384385669),(1371,229256362426428),(1372,194071990337596),(1373,549492487027818556),(1374,1860038326841819158),(1375,226507583488060),(1376,572010485164671031),(1377,3121495),(1378,3514711),(1379,2810167),(1380,869283249036984348),(1381,1787974686227873796),(1382,208915732856892),(1383,1855518784765788208),(1384,193521630584926),(1385,486442092244631612),(1386,77380144655275139454468253),(1387,194068164886588),(1388,3579091739246523301948),(1389,13826056326),(1390,9445602264932790042685),(1391,549492487161815069),(1392,2398355985748044693524),(1393,193521630584924),(1394,2287643984011888607240),(1395,549492487162134588),(1396,9445818464106941382829),(1397,1711434936194211932),(1398,436900847076032537),(1399,170980366925846),(1400,1148555908722974926),(1401,1148555905367113890),(1402,549498532529684540),(1403,549498532529610800),(1404,3468357211266765602838),(1405,3468303168071438483481),(1406,1026924081684324520),(1407,208914457813083),(1408,175933739245628),(1409,3514697),(1410,14020074997303654973489),(1411,9445818464106941120621),(1412,1153027620096827559),(1413,1585329197751713809),(1414,77380144857964065150337196),(1415,208919893852252),(1416,1121528263174127640),(1417,436900846270726166),(1418,2213848007114865426452),(1419,1711434934784729157),(1420,6752265019837868286089),(1421,103366375415972),(1422,1711434936193818669),(1423,226506979418206),(1424,13826056359),(1425,1040433780048076967),(1426,9482747975549525532736),(1427,572019281593335863),(1428,1031427681043259565),(1429,131952670416977),(1430,1585320401457348685),(1431,1477242806694625348),(1432,114861087454136391097352260),(1433,869298644079460514),(1434,1143993478645817425),(1435,3023201),(1436,4169450602750603296816),(1437,123323420617485105863835714),(1438,2531609),(1439,1842008533156159492),(1440,103366375415941),(1441,99517749108884),(1442,15237582613718174720022),(1443,154485746286640),(1444,92368640614409),(1445,1612349146651058246),(1446,1720444882952634419),(1447,170975736021000),(1448,3025581310302207918102),(1449,1860047126156328982),(1450,103370500236976677299994718),(1451,1544788004811014224),(1452,37178380014216030353473580),(1453,2398346971949840908308),(1454,1116979029519540358),(1455,7674638256168252850185),(1456,153933305774085),(1457,227056064118822),(1458,227055661269017),(1459,23623114832),(1460,118761349423125),(1461,1477288985042141192),(1462,99140034721629315506159624),(1463,27649646672),(1464,11806425149670295044113),(1465,864776894657568821),(1466,1878051626175340564),(1467,1589821250023628820),(1468,180871340670984),(1469,53331683229718),(1470,7084410011351044554900),(1471,109408991059990),(1472,92369446510685),(1473,104465886789683),(1474,1031445275443626117),(1475,572010485298667549),(1476,4501491996077509443613),(1477,4685959436814604959773),(1478,77378373754332164943773841),(1479,140754200363233),(1480,1044961022799618212),(1481,136904768757913),(1482,9445881489758954578080),(1483,175926222913565),(1484,77380661164111952100982929),(1485,1477242804882251784),(1486,14093884496544566927454),(1487,30830043577577798159613956),(1488,188021186174995),(1489,17181909217),(1490,16711950529),(1491,136905372795105),(1492,188023400767507),(1493,139650863194285),(1494,1044962122512515238),(1495,1121523316177813670),(1496,10201784453),(1497,208914457518133),(1498,633897844481704544924962390160),(1499,864796144500572316),(1500,869298643609600157),(1501,77378373745326065200660625),(1502,109413689344135),(1503,6493974569610130817105),(1504,3984951637364395507720),(1505,1878060425020145700),(1506,3984951637365066670150),(1507,8781695141208258961583),(1508,9445863475360914858144),(1509,13826056343),(1510,972869339471618183),(1511,4685981958111746293798),(1512,7969808689242353901701),(1513,25636626487),(1514,136905372737705),(1515,77378373722804218773110941),(1516,77380144799411771631329440),(1517,1477242806694608904),(1518,1711434936194211900),(1519,1071983720075149383),(1520,633902378359536635932738773170),(1521,13134568224771730079753),(1522,1441214007528112173),(1523,136904701681880),(1524,1121528813870391512),(1525,262463237744553761983627837444),(1526,72846082535909922618753184),(1527,1044962122310926407),(1528,1040435979809603759),(1529,1603372183831986244),(1530,1148524020133937318),(1531,972892981387763865),(1532,4685981960859921547312),(1533,1153061708313157822),(1534,124807187701924),(1535,1477242804748034056),(1536,124806717800596),(1537,9445881521095975510191),(1538,69825162870839),(1539,8449626707038779580580),(1540,1657456062096048208),(1541,1040432131183132807),(1542,1130533264211607716),(1543,196819964190758),(1544,9371810781190369230996),(1545,864795044049420444),(1546,1031423832416747653),(1547,131403921899695),(1548,116010624778388),(1549,1612349146651205670),(1550,12215050373),(1551,77681785940487368946647176),(1552,1724914395572043824),(1553,1441221704109490224),(1554,100617260679231),(1555,9445602261084432236694),(1556,869296994543485073),(1557,196819494412326),(1558,8855301943827497287845),(1559,1148524020133961878),(1560,9408924975956904779938),(1561,136904298922177),(1562,2398355985746165415956),(1563,4685981958111276548134),(1564,1153061708312854707),(1565,1148522920622260288),(1566,188571613446152),(1567,972892978166177925),(1568,8560320698772593418404),(1569,2251609936497372893390938420232236),(1570,69823350931504),(1571,25636626497),(1572,819740898450972726),(1573,77380661380303427791585442),(1574,1035913683047817277),(1575,93701196901639459355156502),(1576,25636626494),(1577,1288081174635388947),(1578,123314603042287727034376258),(1579,1153061709117513823),(1580,572010485298987070),(1581,170428463505427),(1582,103374594873662556826968086),(1583,125358017388709),(1584,990910679371653277),(1585,990910679371653253),(1586,9187509969790390550692),(1587,13208440776058035019846),(1588,981897982156210240),(1589,1144034165945630846),(1590,128106796458149),(1591,1787968089158205444),(1592,1603343596663906372),(1593,25502244924),(1594,1711437684973281340),(1595,25502244956),(1596,208913383784507),(1597,208913383776285),(1598,1720444884831576111),(1599,11252991316006586122306),(1600,1396146124343336982),(1601,14020966698481915232301),(1602,208913383825467),(1603,77380661380308928101482672),(1604,1603340847884836932),(1605,119687567288490562035482690),(1606,210015244607582),(1607,1612345298225651719),(1608,14094897809210108289103),(1609,1747451633954234372),(1610,14021128836867009577020),(1611,1477234009393643528),(1612,108312969494662),(1613,21475369019),(1614,1026940575633997924),(1615,235846922059796),(1616,1720444884026376251),(1617,8781695141205171814550),(1618,136349911359549),(1619,508962289740382268),(1620,176473294143496),(1621,9408924967160811716770),(1622,154486752968712),(1623,1878056576125116461),(1624,1477236207812411397),(1625,106115154485405),(1626,235846922059784),(1627,170982581739575),(1628,1026939476390346884),(1629,196819964190818),(1630,8412562074958963245224),(1631,631422266376505428678762954924),(1632,69825498677308),(1633,1026940575633998021),(1634,1130534363924848806),(1635,9408961006405741690977),(1636,2941239),(1637,1657386792057962544),(1638,9408965499558397796542),(1639,193520556818461),(1640,32040297616812779986280454),(1641,12617949347),(1642,138000857333908),(1643,3579091732646768836616),(1644,99515802632220),(1645,869294244891959444),(1646,2398355985748178911254),(1647,208914457788507),(1648,70126220951332925597876358),(1649,77380661420845722727334094),(1650,4686022494356415168604),(1651,66498484090639526938181777),(1652,815249400767201437),(1653,1148554810352271576),(1654,1144046262788169902),(1655,153933305790471),(1656,195719848542285),(1657,3468280650073100206105),(1658,130307430326404),(1659,10551960984264655446030),(1660,11437445226701466550279),(1661,508963389252026435),(1662,193520556703823),(1663,1121511769090990233),(1664,75264413966151874183225470),(1665,9408961004756541432034),(1666,1711434935858372661),(1667,14966907031),(1668,119859250946199),(1669,549498534677430301),(1670,193520556818449),(1671,188024743583838),(1672,1652879341253935148),(1673,4685981960860659843152),(1674,9408911458013143376062),(1675,140204444491992),(1676,9408924972108614082722),(1677,887301495367737478),(1678,140204444418241),(1679,92368641204305),(1680,14905541226988472623148),(1681,436900847076130838),(1682,7969817696441138839687),(1683,188024743510038),(1684,463924094242095186),(1685,1071983720276615337),(1686,69825498357789),(1687,436900847076139068),(1688,7969808679346279424133),(1689,227056064118866),(1690,62129319976982),(1691,1612350795918622799),(1692,4169459609949858037808),(1693,16040648838),(1694,995411522635939862),(1695,1049447026616762533),(1696,6494015113553259995281),(1697,972865490711117959),(1698,436900847075950614),(1699,77380144857966263972266129),(1700,8412530547011919970436),(1701,196819964190821),(1702,8892375604550803300525),(1703,140754200436967),(1704,1324087980348203017),(1705,140754200436965),(1706,140204444623077),(1707,1121526065091354820),(1708,99517077823622),(1709,9187519006128649724039),(1710,188023401332758),(1711,1540282755110346771),(1712,8486358058452854882472),(1713,1121527164602982497),(1714,140754200355045),(1715,5152328797761643523430703074508974),(1716,4058747620860099084310),(1717,77378373745327714468077713),(1718,31133455786248804363452441),(1719,8560113501852780404871),(1720,1860157076916412471),(1721,1860056473280561246),(1722,8560329680133324923046),(1723,9408965514402811355326),(1724,1477242804748099601),(1725,1153061705090981983),(1726,235304011939902),(1727,572019280452378632),(1728,1477242804882317329),(1729,1603340847884836900),(1730,436900847076204566),(1731,6510305302),(1732,62128917159996),(1733,1711543786435780653),(1734,1540276157235519513),(1735,1126026915805282482),(1736,1387141674270367764),(1737,169876224393236),(1738,1261037034668236822),(1739,12655038445048104935446),(1740,72845344589573134576918664),(1741,23623114844),(1742,63475687685751986537701670216299954228),(1743,100616455241875),(1744,53332488634390),(1745,53332488634423),(1746,1013430876531761305),(1747,508962289740382244),(1748,210560839303228),(1749,9445881521099398504670),(1750,9445881514501254799550),(1751,1067452079008948356),(1752,9408879933364501004454),(1753,436887648439812116),(1754,3578983631412573446166),(1755,1396149973036736537),(1756,1544801748974714930),(1757,7969880736940317376645),(1758,140204444549313),(1759,233650919079944),(1760,175926223028277),(1761,1153058409979510953),(1762,1153058409308528856),(1763,1396185707164639257),(1764,77379554490089513994952861),(1765,1013428677173084308),(1766,572019281861550140),(1767,140204444549345),(1768,2547999),(1769,8560329705973257412743),(1770,71637304344289428509073540),(1771,9408970018003512787175),(1772,1153058409979617496),(1773,153933305790481),(1774,77380144857964063808102545),(1775,1720444883153985591),(1776,8560329682331811217544),(1777,1720444884228038750),(1778,32038674285319895036256262),(1779,3468267139274218094614),(1780,175926223028253),(1781,120960775782547),(1782,1040457421158686884),(1783,8302007694811383079048),(1784,1153061706366836926),(1785,77379554490087314971697305),(1786,1121528813467664553),(1787,11437553318590417354774),(1788,11437553318590417379350),(1789,131957301805245),(1790,136904701575337),(1791,2695489),(1792,1040432131183288470),(1793,188574767890526),(1794,15680241429891399680048),(1795,1387144422915194916),(1796,4685968444013859700798),(1797,977389433182896292),(1798,17181909145),(1799,238048629981232),(1800,140204444623001),(1801,1148524020133838998),(1802,136905372786841),(1803,99517749035161),(1804,136905372278937),(1805,124806852034710),(1806,188023401234454),(1807,98967322140813),(1808,140204444623080),(1809,8560320698775277699221),(1810,1603343596529541197),(1811,1144046262788145329),(1812,11438305440069153087494),(1813,680100175360540710),(1814,9408924972660920205478),(1815,136904567357609),(1816,13577312588992816218159),(1817,108209708004949294739537926),(1818,1040457421293019305),(1819,100617461989533),(1820,981897982155882520),(1821,1860038327311720473),(1822,131957436235919),(1823,115465033918153986870272022),(1824,1008926177124515936),(1825,140204444623017),(1826,463926293264908310),(1827,16712007905),(1828,136904768757953),(1829,9445746381771072995481),(1830,210015244632161),(1831,136905372795073),(1832,1044962122310926470),(1833,262470492037476332790507159556),(1834,8412706204991989383300),(1835,508962289740120093),(1836,9408884439712303276198),(1837,77378373754336014173970577),(1838,1044931881915957381),(1839,9482775003198496850098),(1840,71939646596761015184359593),(1841,131951059804241),(1842,6247229765882061438279230744051718),(1843,3914965619491405717356738423931013),(1844,14610298741271156064322),(1845,7010587001310781128854),(1846,77078245444448234050519202),(1847,292766964819312662),(1848,14647012062338903851012),(1849,188025011847193),(1850,1062977070778040357),(1851,140754200338601),(1852,2150158270771006118243477305540652),(1853,13826056329),(1854,1148550411634647206),(1855,1071984270166999175),(1856,972861642218995845),(1857,972865490711109768),(1858,972865490711019653),(1859,1720444884228038718),(1860,2292182188181057955849465059819566),(1861,196819964190771),(1862,9408965514403885097150),(1863,1013416029299212421),(1864,720662262310944904),(1865,180326819823684),(1866,1711434935388569645),(1867,1878068121399869459),(1868,1540282755110592531),(1869,4685909882373350547478),(1870,9445746397715199426717),(1871,1914091970818080816),(1872,1441187619047645232),(1873,104465887043750),(1874,47153641555681391724101660),(1875,58035302345547020972097689),(1876,1860056472005361726),(1877,1445725306287276094),(1878,1044962122311188519),(1879,2150158270771006118245676865765422),(1880,208914457526331),(1881,13577884562641187070032),(1882,18777597050402363529304283675741339692),(1883,14093884496544365289527),(1884,13577312604387119996945),(1885,262470492037476335542507552772),(1886,11363649248705133256724),(1887,1711434935388610605),(1888,208914457567291),(1889,1144014922813980820),(1890,1783483730917580844),(1891,12752183459),(1892,9445881521098123124919),(1893,1085497268072390852),(1894,11806335077677747380245),(1895,122105418783589787358388268),(1896,140200685887542),(1897,2150158270771006118244576951386156),(1898,1035947774888738918),(1899,1157565304919687264),(1900,130869245464507622292094995),(1901,1143993478645227529),(1902,9408708777335999340706),(1903,77380661164111952570761376),(1904,1085493419445690537),(1905,119860593524904),(1906,1085469776657326242),(1907,1711427238203236405),(1908,1387176309222187044),(1909,435612606965043340591911241923478046261254),(1910,14905446628856040955950),(1911,92369446248509),(1912,14020912655286051184676),(1913,188021991727111),(1914,12148039828),(1915,1603338098971279396),(1916,1153061707239112815),(1917,7969754636150751002769),(1918,1040457421158785193),(1919,153935184896025),(1920,1031427681043259561),(1921,76775239046128054444212326),(1922,981897982155915292),(1923,1603372184301772898),(1924,11363649248705133297709),(1925,1040432130579153043),(1926,14611262516537202278444),(1927,869299743725289634),(1928,1040432131384615062),(1929,8892371083905859920022),(1930,1387144423049437204),(1931,1324114369768120326),(1932,1040435979809603753),(1933,76775645023141753464930473),(1934,77380144799411771899764896),(1935,72846082535909921343668381),(1936,13577375657532561162287),(1937,824251651481321574),(1938,10884056434532395089986),(1939,1477231810236170308),(1940,10883889788148015767558),(1941,9187519004477435986054),(1942,628946084066479763372562038950),(1943,1589832798251384880),(1944,16644833375),(1945,194070715285542),(1946,8560217101137689780390),(1947,628948804112464204020376158358),(1948,140754200354985),(1949,8892375605650314879142),(1950,1117016417277452433),(1951,1116984526607818884),(1952,136349105725449),(1953,7121298999746992775313),(1954,1121528813937500376),(1955,9408961000907847622825)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722759,get4 s2722759 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722759 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3d2607d8379061d 0x23fa7a5c78d100d 0x17d42f64f4d848a 0x3c827a8c49f1e9f) (w 0x74c1254c7d98fa 0x3d4e184830f05c6 0x13c0a44f5586f2 0x124c2028b12809f)) (q (w 0x1b6c4af4f578a5a 0x7c42d54f599226 0x17e47444f5b8c2e 0x1eb407988729d13) (w 0x3d7651f8f2a81e7 0x1d9a5ffca9317fd 0x2d1c0a44f5f8e62 0xef25a3c079054e))) (q (q (w 0x277c5714f61853a 0x32b6656814893bf 0x30f27b1c79d083d 0x13bc6fa4c3d80e6) (w 0x15142a388129ecb 0x3da6171824a9ecf 0x3dae4a281df12dd 0x3db61258b231e75)) (q (w 0x26b42418ee51e69 0x8047008f1305ce 0x3c8614e8f209e27 0x3cd608f8073028d) (w 0x3cda7b7c6110b85 0x10046334f718402 0x14f42028d689ee7 0x3dde59f84289eeb)))) (q (q (q (w 0x89a7bcc63315b5 0xbe2620c1d71882 0x1dbc7754f7b9382 0x8047954eeb8f1a) (w 0x3dfe2a089169efb 0x26b2783c7db1e0d 0x804700832b0d8e 0x3e0e0e38d829f03)) (q (w 0x3e027c2cbbd07c5 0x1f345b34f818ba2 0xa0c1084f878f3a 0x3e2e11682291f13) (w 0x3e362988f3316cd 0x1a5c7bf4f8f83da 0x1a5c7bf893e9f23 0x3e4e2e58de09eff))) (q (q (w 0x2d5e24f8b5712e9 0x10044ba866d08ed 0xf0c0dc4477922e 0x1bf476243c3943e) (w 0x2b344e48dde9f2b 0x1e415388829f2f 0x3e6e255857e9f33 0x327a654cca90771)) (q (w 0x17443494c9f8236 0x17642e8895a8d27 0x23fc44789089f3b 0x67c5dc83d49f3f) (w 0x3e8e3a58e689f43 0x3e960df81c10449 0x3e9e20384051ca5 0x10727b7c3fb1edd))))) (q (q (q (q (w 0x1c441db4fa9804a 0x3eb63cd86469f57 0x3ebe15c82af0495 0x642767c3811d9d) (w 0x383c4034fb18696 0x2b761bf8adc9c1f 0x66a7d9c4a1083d 0x1a946b1416b82d6)) (q (w 0x11de30984768337 0x37927dac7270289 0x3ede1c2838f0546 0x15727dcc11b0289) (w 0x30c259bc647166e 0x34ec67046578cae 0x338606583289863 0x2c261928b091ac1))) (q (q (w 0x24a269dc28f0c75 0x287c1154fbb8c36 0x18d42df4a1f9496 0x3efe144863a9f7b) (w 0x1702144c289178d 0xb0c7d24f2d9e5a 0x3f0e59e82fe9f83 0x3ef61258b231f79)) (q (w 0x3dba5a6ca491699 0xe144204fc583da 0x35ca7e3c6bb0d6e 0xb644944d738c22) (w 0x3f2e3f485ae9f93 0x1c9a7e6c2650b41 0x18d45e34fcf9c76 0x3ad630a8eb49fa3)))) (q (q (q (w 0x26d25a6cb4d15c1 0x12ec28f4fd38c66 0x1c2625e87088a3f 0x3d5278fc1a71e3d) (w 0x14dc5854f559dea 0x3d4e6698f529fab 0x3a22733c00f1ccd 0xf6c7d34e898bc6)) (q (w 0x3ad62f28eb49f4f 0x35fa714c0051c51 0x173c7894d7f8922 0x202e646880a9e27) (w 0x3682646c1a91ccd 0x12a47714e678236 0x3f6603c814a9faf 0x113a7edc67f0659))) (q (q (w 0x120c5e5408f811e 0x113e6958e351e26 0x1c9a5e5ccc90b59 0x34443124fdd94d6) (w 0x2d365a683b89a23 0x4846b6867516a1 0x17243198d029adb 0x20043bb4fdf8b0e)) (q (w 0xef471d87829fc3 0x2654395804e9fc7 0x1e0c3c3804f9332 0x3f9e14e875a9fcb) (w 0xe2c4624fe98546 0xcb41bf86bc9fd7 0x17042e186830c22 0x1bec27083fb021e)))))) (q (q (q (q (q (w 0x3fb62978995138e 0x71446086270b7d 0x39ec7304fef8382 0x1616121862b0b0a) (w 0xc9434182e71f79 0x3c6a730c201148e 0x46c4dc4f1b8526 0x26e40a24fbd9f72)) (q (w 0x364e6c982fa9373 0x202a7f8c2db022a 0x4544dc4ff39922 0x262c0a249b9897a) (w 0xbfc0e580029317 0x3cbc2ae40039d7a 0x3fd64bd81449e5f 0x3fde298811b0aba))) (q (q (w 0x1c5c3a64ff9893e 0x3fee0d18bd68e2f 0x1c3401fc03f09b5 0x7041944ffd87ee) (w 0xdfc5c14fff8386 0x11a6234855c9707 0x642621c4711885 0x1942800c091020e)) (q (w 0x3cda12cc259049e 0x8042d28f811e46 0x3df403488309e47 0xa141254f378ba2) (w 0x271c3088a00850b 0xfec3e385c3132a 0x3df62978b130aba 0x1e42518f630e59)))) (q (q (q (w 0x7743864f639fb2 0x26b45aa4fd98b0e 0x1adc1bf86110b86 0x14bc7f6866f130a) (w 0x20c25aac9c7132a 0x34aa7f6c3e707c6 0x3bb40014d2b9e36 0xd3c1af87589ddb)) (q (w 0xd4c1b28758869f 0x12ec71287a686bf 0xfe278dc4e111c6 0xb9c196500388a2) (w 0x1a0c1925005948e 0xfec308837f0b8a 0x13842728a01130a 0x137a803c995138e))) (q (q (w 0x1af44c2861117be 0x2f7e25e8b9e930b 0x2af47e2cfc51401 0xe6c5ef500992c6) (w 0x265471d8abd09c2 0x2f7e090831111ee 0xd6417f824f077d 0x26544e3900886b3)) (q (w 0x1aea804c52f0242 0x84a805c77b105e 0x25ec571500d8712 0x403e02b84e492f7) (w 0xf82808c4bf0a9d 0xfc421e80170036 0x8045aa501387ee 0x3aea80bc5cf202b))))) (q (q (q (q (w 0x3aee210841f07d6 0xf6e1ed83dd09bd 0x263280cc0690655 0x47c80dc0730806) (w 0x38fe0908e3ea03b 0x48455e900f17bd 0x3c8c3464bdf932a 0x14bc3874f238ba2)) (q (w 0x365c54d8a5a8e1f 0x37e6297838b1bf2 0x6a807c2a31d89 0x3ce446d416d82da) (w 0x714795888ca03f 0x1522810c0150382 0x1382811c42b085e 0x409e29c90258976))) (q (q (w 0x215c37a872101d1 0x1bf409588e28e43 0x3a6625e8e98a053 0x1f642ae85291915) (w 0x322e15388328a53 0x4c4785502b91ae 0x3c408087be9e17 0x22765d5889ca05b)) (q (w 0x274a817c4bf09a5 0x3bfc7de87291482 0x2cf46c84eff81c6 0x38c58a4fbd828a) (w 0x3dea818c2d70242 0x1ca43938a41132a 0x1a141924f7b828a 0x4b457789c4a067)))) (q (q (q (w 0x26646b84aef873a 0x8e411e83b09ae3 0x40de25f8686a06b 0x33ce16f80c719e5) (w 0x38aa37dc6770df5 0x38ae192832703da 0x38c7e1cfc30295 0x1ca40a4503986b6)) (q (w 0x3ed655e8fb4a077 0x2f2a5bccb79083d 0x2f2e5a883190ce6 0x2f2a81ec2c1108d) (w 0x13625e5cd6d0cee 0x36aa4acc5a112b2 0x4847de4d6d8a8a 0x2bbe2a08aeea07f))) (q (q (w 0x2f2a5f5c2dd17d5 0x10242e24bcb8242 0x3872104c6370412 0x12ec72950418972) (w 0x38745d48d372087 0x2d4c1bf8ef8a08b 0x27b64f68db6a08f 0xf92824c401127d)) (q (w 0x3f3c7dc443d887a 0x261c7c1504b8712 0x209433b8e1c9f07 0x26541fd8c5c904b) (w 0x7b439385c31332 0x2b960908ae50292 0x317630885251ad1 0x35ea826c2c50455))))))) (q (q (q (q (q (q (w 0x143c2af4d7b86fe 0x296a828c495209f 0xe7409689bf11aa 0x296e3e38d9a91ab) (w 0xcbc49450539ae2 0x245c3378476a0ab 0x245e669889088ef 0x3b3a669c10309b1)) (q (w 0x415e1df83b90546 0x40a224dc49b209d 0x275a814c8e3024a 0x11a2827c615080a) (w 0x1882234c9c7132a 0x168282cc6b704fe 0x1254214505b8d02 0xd3c1c38f60a0bb))) (q (q (w 0x3c6a7b0c75720ae 0x3c0c4844f1b87fa 0x7046a087d09e07 0x640078015037e) (w 0x39c60938e709a83 0x417e2f28d4b12ad 0x3ace2f185e51d65 0x30ac3a9827d0fe1)) (q (w 0x415a3f8d05f1a96 0x9c1f75061869e 0x39a220bc41f082e 0x3c0a831c4170efa) (w 0x25ba781c3fb0802 0x126c7b05065893e 0x36560908d948937 0x3d8607280dd0e09)))) (q (q (q (w 0x39a42ae841309c9 0xdfc7635067a0a2 0x222e4458668a0d3 0x41ae22a84510b35) (w 0xe7c0dc506d8966 0x1504687439f943e 0x343e4e389950dee 0xd3a7e6cfcd12b1)) (q (w 0x28ac434434f9246 0x23562a088d4a0df 0x1d543818e7119f1 0x1ec267cc3811d9e) (w 0x1dc65850718216 0xae015841c9963 0x41826afc4bd1abd 0x24ea830c1451246))) (q (q (w 0x16ba49dc4011752 0x41ce5268b530626 0x20964ca81211049 0x1d3437c892316c1) (w 0x2c842df50758e92 0x3c6c2724b218b7a 0x248c5b087029e37 0x3a8e1008ea296c3)) (q (w 0x136283bcb610eb1 0xa645ad507987e2 0x244c23b8918a0f7 0x293449d507d8a5e) (w 0x1dc3e3907f932a 0x2a642ae908180e6 0x421629890838802 0x48474d5087893e))))) (q (q (q (q (w 0x5546cb8d26a113 0x317a0aac52f0242 0xc243428bf708b2 0x317e08184ed061e) (w 0x346a7f5cfeb11b5 0xba68dc15f1a86 0xfb4073808b00ea 0xd3417b402f8396)) (q (w 0x2e7c3a481cb0e3a 0xc5c0978f0903ee 0x1dec3b78aa318b6 0x127c759408b85ae) (w 0x3e0434641f792c2 0x42c60a434d8ba2 0x199e60b86669547 0xd74410878d10d5))) (q (q (w 0x2b0c3554c159a0a 0x3e062f98d049d67 0x3ad2675c5d919d5 0x1fa46c18d4b0392) (w 0x138c3da87b9130e 0x1aac758866f0d32 0x1f5c67884010bea 0xe242f5508b902a)) (q (w 0x1fd63fa8e768bd7 0x17043148bbd15b5 0x1ac106508d8b7e 0x1aba106c5bf0b7a) (w 0x3d2c3264b07960e 0x423e2a28ec89e97 0x8aa848c47712b9 0x3642849ce5d010e)))) (q (q (q (w 0xda481850959482 0x17ec2fa8e64a12f 0x5240118144a133 0x7cc2038bcaa137) (w 0x44c84d8704a13b 0x1e0c3c389990e56 0x33dc6e88a66a13f 0x24024c049009a)) (q (w 0x1c9c679909b0292 0x4842988d712096 0x33de0d780c094cf 0x37462c385c90b79) (w 0x1ae34e806b1cf9 0x4286809851b09a5 0x1c32851c68508b1 0x10a2852c1e51802))) (q (q (w 0x287418450a78a0e 0x42a6176834b06c6 0x2f82855c5c90b3d 0x9841258af30676) (w 0xe9445f83d3079e 0x386e70d8a3e97c3 0x311a856c4ef17d1 0x1394857cac5105a)) (q (w 0x144456c50b18a62 0xb9c15a4ad98a62 0x42ce6b083d3056b 0x42d634d86991d11) (w 0x191a18fc401063d 0x160c84550b79d6a 0x2d4c62b84e4a117 0x13e43f84c57932a)))))) (q (q (q (q (q (w 0x26545268cf11c3a 0x1ca4393846b130e 0x16944c6814916f2 0xf3a235c4010b06) (w 0x42e60d384f99772 0x39e285dc5d90d21 0x17446f04e7986ce 0x10ac2288d669bc3)) (q (w 0x27b616b89ec9acf 0x8a46b780831fd9 0x387285ecf0b0402 0x1c9c520899513a6) (w 0x274e07181450e52 0x3d4a85fc34d1ee1 0x183c33250c19666 0xa2e1458558a187))) (q (q (w 0xfec28290c58a62 0x358c1fc84d9021e 0x2b6c215800d0906 0x431e06980cb00d2) (w 0x3a9a864c5d91f49 0x91c0df81c30476 0x3e2c04282ce9d4f 0x6fc00a823b044a)) (q (w 0x3502167c2410382 0x1e4a6a0c299054e 0x175c3c94f8b8ba2 0x7040cd8baea197) (w 0xd74567419b8482 0x229414c852f1d52 0xe2c4468f652192 0x641d787ac959f)))) (q (q (q (w 0x91c1208015001e 0x1e944608acf075f 0x3c00a8ea70f8a 0x2b6a567ce110032) (w 0x17342e085bf0c52 0x7140e08acf115a 0xeba567c015117a 0x227c3d286b30912)) (q (w 0x3c00a8ea70f8a 0xebe56788b90032 0x1782864c6991d69 0xc5478486ab1d62) (w 0x29044d084970922 0x1e0c3c28fab1332 0x227c1ae8ea10bea 0x1e8c1c482d71166))) (q (q (w 0x22346a082cf0bae 0x3a9c3e287a50622 0x21342d28acf1172 0x22f400780150032) (w 0x1b6469a88a4859f 0x1eb47ff810f1c1a 0x22f41d787a9059e 0x22e400c800f002a)) (q (w 0x3caa167c84d159e 0x1e4c0e281c1002a 0x6445e82cf115a 0x1e4a167c015001e) (w 0xebe00a800f0032 0x39422f0c3890f59 0x2b3e0e281c1002a 0x105a6a0c4491e4d))))) (q (q (q (q (w 0x1d42322c5f50c8a 0x14143584e51889a 0x70c70b4ea789b6 0x16347534eb1837e) (w 0x11641fc458d87d2 0x3ac675888909d4f 0x1faa00ec3690039 0x22e23cfc4a30f3e)) (q (w 0x1b9c37288a5048a 0x13b41678d1d1182 0x27ac2724f09909a 0x150420087a31172) (w 0x8fc2eb85d9025a 0x347446083af1e12 0x54007801909da 0x22c21d7c2cf109a))) (q (q (w 0xebc49b49eb893e 0xebe00a8019001e 0x3832784cba5059d 0x9143d58f278dca) (w 0x3c00c8f09114a 0x230442682cf002a 0x2d4a768c2cf1da2 0x271c3098e870cbe)) (q (w 0xebc76889368cbf 0xebe00a800f0032 0x245a768c6db1c19 0x2e42784c34b06ba) (w 0x167430681c5037e 0x1e8c74f87889723 0x292c14c85d7077a 0x43c5bc806f0446)))) (q (q (q (w 0xb3c0e081bf14c6 0x6400a800f0766 0x298e7c585be9497 0x1f4c3c68f090771) (w 0x70c66c830a9d3f 0x2232784c1bf002a 0x127c6db84011496 0x37043c18999117a)) (q (w 0x2242525c3b3059e 0x2b8c2888a4b1e12 0x40844564a4b9d3e 0x292e45e8a4b1d3f) (w 0x3c00c85e120d2 0xdea2f0ca4b002a 0x224448b830b0212 0x91c0df81c30476))) (q (q (w 0x184453188ac8387 0x1f1c4e386bd1476 0x127c0e281c10aba 0x30ec460853706fe) (w 0x22f42f08ec70476 0x6400a800f0f5a 0x17861fe84e4848f 0x7140e08c090b89)) (q (w 0x22b42fb86bd893e 0x10041fe87fd0f4e 0x238c4c384bb07f6 0x227c78d84e109ca) (w 0x265458f49179166 0x261c3fe86bc9477 0xfb445685f50b1e 0x245c33983fb0802)))))))) (q (q (q (q (q (q (q (w 0x1af651d84e109ca 0x66c5d78fdf15b5 0x1eba0cdc1c1002a 0x64320819b063e) (w 0x1af44548015001e 0x6fc11d8b908337 0x66c49b41c5838a 0x66e00a8019001e)) (q (w 0x66c09083af1d3d 0x3c00c8937048e 0x1d84154419b802a 0x191c13c823b8e3a) (w 0x91e2fa83550ca2 0x135a0e2d0cb0389 0x9e432346bd821a 0x66e298819a922f))) (q (q (w 0x337a51dc3951941 0x29f44ed4a4b8a0e 0x298e0e58a41130e 0x1b9c0cd8ba31149) (w 0x136a53ec19b114a 0x279c3524b1f8a3a 0x2e462e48baf0b7e 0x30261768a7d0385)) (q (w 0x184c34b89cd0c91 0xdfc65049cd8bea 0x20547638de5138e 0x1eb413982a300ae) (w 0x2f3c4e689d717ba 0x26c430986970912 0x40843d788b3113e 0x6453e87a506ba)))) (q (q (q (w 0x2e8a44fc015001e 0x66c45288b38db2 0x30243e2889f1182 0x66e00a800f0032) (w 0x19040cd81c51151 0x66e00a800f0032 0x1aaa0e2c2a7077d 0x227e2f9826f1f62)) (q (w 0x64007819b126d 0xd84767419b802a 0x17447f648a9a0ae 0x103e207858e9363) (w 0x44c18b807317d5 0x1cac3ba81492136 0x16f4147863c94fb 0x175c5524c098b82))) (q (q (w 0x3b2433f83269877 0x14742694ca1874a 0x3a7e296892899bf 0x1574283829f054a) (w 0x1294571849d0ca2 0x14342838e9e853f 0xd9c0e48ee8854b 0x336426c449d963a)) (q (w 0x2c6a74fc5050a22 0x2f0c35881c70696 0xc62767c9a10bea 0xb540908e9f13be) (w 0x373c72f87b11c82 0x1a343d681ed0dfe 0x3cac2e885bd1812 0xf841f386411362))))) (q (q (q (q (w 0x10b421983e507c6 0x29f24efc19b0872 0x2ce413987cb076a 0x2f2c6538ae31176) (w 0x4842fa8e9f093e 0x1ec43d187a51c82 0x1bfc5528dbd1b9e 0xf841eb83e70c82)) (q (w 0x1ebc200879107ca 0x10e4216843313be 0x29348224ee98336 0x42744f98f09932a) (w 0x17b41f683eb0242 0x10042fa8583093e 0x22cc72049f39d3e 0x3ba42eb87a313e6))) (q (q (w 0x1ec44ef87af07ae 0x10e4216843319fe 0x66c1f083e50f22 0x2bac61d8c9c93e7) (w 0x13a440a84d30a0a 0x1a5c3098e4116a6 0x19044f987a9048a 0x277c3d7840107ce)) (q (w 0xf9467f87b10242 0x10e4216843307c2 0x1fd464e49f38336 0x2a5c3e4806f1d9e) (w 0xf9c74f849f15c6 0xf944ef87af0802 0x10e4216843307c2 0x1fd64f987ad0336)))) (q (q (q (w 0xc943d181ed179d 0x1ea466c85d706c6 0x135c34887a50d86 0x13a46198ba31a2e) (w 0xb8434387f51c82 0x277c3d789f30f5a 0x10cc1f283e107ce 0x1e4c0cd8439085a)) (q (w 0x277e2c18f4e8feb 0x91a4f9c25f180d 0x422c5d98367053e 0x26544d088010f8e) (w 0x127c70e87b50f72 0x3ce43d18e410f5e 0x190436d8c3b1746 0xf841eb879107ce))) (q (q (w 0x66c21c842d0866 0x91e1d987f50f8a 0x39044d084e91511 0x1a5c70e82450f6a) (w 0x1ebc2e88c08853f 0x190412387a9053e 0xf941f183e107ce 0x66c21c842d0866)) (q (w 0x360c17786aa848f 0x1f944c389a10cf2 0x160c2fa86971ee6 0x383408d87b0853f) (w 0x1ebc14f87a90db6 0x30ec3d187f50f8a 0xf9c0cd83e1085a 0x1b6c60442ef8c82)))))) (q (q (q (q (q (w 0x91c17785d11e72 0x1e8c2fa843307c6 0x66c1f0842d1876 0x2952123c64107ce) (w 0x261c4d08801086e 0xc645a887730eee 0x184437f87b10242 0x1eb40f685bd05ae)) (q (w 0xf8c4d88f2b0ba2 0x1e8c2fa87f50f8a 0x66c1f0842d1876 0x91c3d2864107ce) (w 0x10de3c0908a85df 0x38e427681df0be1 0xbbc3d784370236 0x10e421983e507ae))) (q (q (w 0xf842168c3b0f46 0xd7432083e70336 0x1fd43e282470f4a 0xa7c17787ae848f) (w 0x30ec3d182470f52 0x10b41f083e70c82 0x91e3fa87c50336 0x422c2748cdf0039)) (q (w 0x11dc5268e4109ba 0xf5c3098f730bde 0x10b421983e507c2 0x1fd43e2819b0872) (w 0x77c66f86bc803b 0x1cc784429f89d2 0x13743d88a931d76 0x3f440a881b0c2a)))) (q (q (q (w 0x148c35489cf134a 0x1e4426984d70a0a 0x19bc1f283e107ae 0xfb41f584bb097a) (w 0x1004720849f0bda 0x66c21c842d0866 0x29d2177c6730bea 0x12f473486fd00e6)) (q (w 0x19cc2f683ed07d6 0x127c20085f5063e 0x13740909082886f 0x141454b44dd8ce6) (w 0x36438284d900e6 0x13747ab84370852 0xfb417784ed0f62 0xf5c3c885ed07d6))) (q (q (w 0x17d425d84bd0ce6 0xa7c720849f0802 0x30ec3d1801d0f52 0x1fd4123864107ce) (w 0x10b421983e107ca 0x191a00ec19b0872 0x48424f83191fc2 0x184414f87b11c82)) (q (w 0x7b42de8c090dfe 0x26c479585d10f5a 0x1e8c2fa801d0f5e 0xf841f386411876) (w 0x10b421983e507c6 0x19dc3fa819b0872 0x13b42f8401d848e 0x7600e8792848f))))) (q (q (q (q (w 0x24a214fc6131975 0x8042ef42ef98fa 0x2c7a21bc5c50b7a 0x7449b452389d6) (w 0x17160d689e4803b 0x40da2efc66f09c5 0x23544b845f18d3e 0x1e3439890608d7b)) (q (w 0x26c630c89fe8feb 0xb84617806717e9 0xdac63e875a939f 0x40c18449e586ae) (w 0x2a2606e86f894ab 0x23dc62d8db70011 0x31b426b4b1f8622 0x301e1878b5188b2))) (q (q (w 0x302652089a11de1 0x30be25484ad18d5 0x157413a83810549 0xa961df83b90abe) (w 0x30ee7148fa31d31 0x33fa2fbc5f71789 0x211a5e2c4ed1d4e 0x247437889210356)) (q (w 0x261c3fe868f0792 0x317c0af85f50b22 0x1bfc2ec822112de 0x37f44aa895f0b06) (w 0x28ac27688db03b6 0x24ea1e4c8f3038e 0x2c0c6c6893b9962 0x1f5c3ef8995149a)))) (q (q (q (w 0x12e455484010b06 0x11c65c85831272 0x17644b784b50f52 0x1a446fe895f12aa) (w 0x142c28989289457 0x24e4200893a98b7 0x3c2249dc0470b06 0x177c6588aeb1a82)) (q (w 0x26542c184010242 0xd5c1b58c5a98bf 0x207462f893a98b7 0x1f744ca8a4d1606) (w 0x17d42c887d70fbe 0x25a434885d912de 0x257c2c181c71272 0x3dc3d480471bfa))) (q (q (w 0x25540ec81c71456 0x36cc4a4493b83b6 0x21a4090840109d2 0x149c52687f09457) (w 0x127c24784950e4e 0x16945bc8149131a 0x17648264c5f8802 0x160c2fb8f0898d7)) (q (w 0x2aa22fbc1210802 0x25bc24f85f70fae 0x8c03c884718d6 0x42740f68c5f00de) (w 0x25a40908a2b1796 0x13a44a488691272 0x17de20089550b06 0x28ae03b807320fd))))))) (q (q (q (q (q (q (w 0x1e40fa87170151 0x314c481471780e6 0x1440a18cb103ea 0x11d438b87310f3a) (w 0xdfc13e873f0332 0x39146b487bd0f72 0x14c408d89d51c56 0x10042fb890905c2)) (q (w 0x23cc43489390b06 0x146274894912aa 0x305c06c8ce916f9 0xfec39885c30286) (w 0x12846868b130fa6 0x431c3d4447585c2 0x305c11585c300b6 0x13a44a4824b1f5e))) (q (q (w 0x80417090bf0ba2 0x17de48488c111e6 0x1f4c63590650ab9 0x50c3d4873100f6) (w 0xce47a980d901ee 0x11d442385f70486 0x42fc08782010ba2 0x23044798ea31e1e)) (q (w 0x13a44a489090a62 0x2c4c7b78f2e88eb 0xa64162896f093e 0x1bc03c822b108e) (w 0x804087853108ea 0x25244608909217e 0x1bc223ac5d109d2 0x13a41158c6b0582)))) (q (q (q (w 0x1c5e86086f08bef 0xdd46d385111111 0xecc3784903923a 0x314e4a486411206) (w 0x157c2ff85951d3d 0x261c3c587d3054a 0x524394872f0e62 0x314c4b786e5123a)) (q (w 0x25244b8893912d2 0xaaa2cac34b0242 0x26844cc8c81116e 0x5243948727130e) (w 0x247421487710ec6 0x12544b786e51b0e 0x25a42ca849f091e 0x4844a489711272))) (q (q (w 0x240c41145958696 0x3caa411c971123a 0x19d42c0831903da 0x52439389990b2a) (w 0x165609089711e72 0x1c1a481c07b14ad 0x8ac591833d026e 0x1ea4260859500de)) (q (w 0x17444b782c51206 0x21a44b888470622 0x1bc3408594826f 0x7f448185f71e56) (w 0x4dc3208717055e 0x7640e388c1060a 0x13a40ed895503a6 0x174479c88691276))))) (q (q (q (q (w 0x17da09bc84712e2 0x28cc3d4807b0406 0x24ec0ec8847026e 0x25c42e88f3910d2) (w 0xc246ba8f52826f 0x1cc43e988b08b2b 0x36408481431112 0x16562e885950bef)) (q (w 0x1e425081210bed 0x28fc2ca822a8bef 0x3d4c3d4868303fa 0x16562e88a330612) (w 0x1cc43c587d30549 0x1dc415081490e5e 0x17dc2ca834b1046 0x48409b84a100f2))) (q (q (w 0x1444af8f3908ea 0x255449d84e91292 0x25a40ed81d903a6 0x21a447981c71272) (w 0x157a028c9710792 0xf2624a81378a1a 0xfa028c05111b5 0x11fc05c403f8086)) (q (w 0x1b946a940438186 0x2b8c60487c88173 0x286c59e814888eb 0x18142cd45958242) (w 0xace1598bb88bef 0xfa38bc35d155d 0x208e0808035183e 0x247449dc6e71c19)))) (q (q (q (w 0x13b4411868e94af 0x179c16b8e6e955f 0x24222f3c15b021e 0x1f8451c876f05ea) (w 0x3640788d830f52 0x7ac2f385f51756 0x1bfc2eb822112aa 0x295c1d9835d155e)) (q (w 0xbb40e38df512de 0xbd62768dfd12be 0x1c5a2f3c3b308f5 0x28e6484892d05ae) (w 0x179e17a8e190bcd 0x1bfc10b8a291145 0x13b46fe895f1c1a 0xbf41b488889147))) (q (q (w 0x257a514c0d901fa 0x43c2768dfd1a6a 0x1db252bc94912de 0x14c4514851113fa) (w 0x22240d48847094a 0x295c218815d02b6 0x71c451890905ae 0x247417a894909da)) (q (w 0x25bc4b888db0bce 0x8fe372823e85eb 0x179c48e82f50bb2 0x1bfa17ac8db12e2) (w 0x25c446d82f50442 0x12962ef86a885eb 0x179e296848f1625 0x7cc451cfdd0291)))))) (q (q (q (q (q (w 0x19c45ee49fd80e6 0x1dbc40e82f71453 0x17d46c187e10fba 0x295c717895494af) (w 0x25242748dfd12be 0x34d44b74aaf86ba 0x1a345d185d91292 0x21a479c895f0236)) (q (w 0x314e1cc8b9e983f 0x38ec21d909b1abe 0x46c49c890918bf 0x2aa2635c99510d2) (w 0x38d441889550b02 0x100c398898718d6 0x1f4c3e487c707f6 0x257c2ae8b130ba2))) (q (q (w 0x21a408d85311a6a 0x25244b78aa9893e 0x71c60f86e70dca 0x2aa60e38aa8983f) (w 0x1c5c6e08a0f1381 0x1ee43118fca941f 0x113c4ea85e712be 0x39ac5d881eb1e06)) (q (w 0xe3476281f5049a 0x1fe43a68a0f06fe 0x39438286fd0e06 0x46c7bd901b01ba) (w 0x25bc51c83110a62 0x24e44b488c11552 0xd7443482ed038e 0x25ba0facc1f123a)))) (q (q (q (w 0x7d44a48bd5155e 0x25c40e38c1f123a 0x14602882f511b6 0x7d603980530291) (w 0xbd629085190021 0xbfa227c51b1f35 0x1ac23fcc0e306d2 0xaaa507c36b0bf6)) (q (w 0x1c0c3b0811f00e2 0xee413a87590e3a 0x11041f74071877e 0x11063718dd887df) (w 0xbf251cc5872155 0x1f743b7881d1452 0x1f862fa8d830fc2 0x410a514c51909a9))) (q (q (w 0x3f42914aa9897a 0x2abe27681588a47 0x307e26080f709a9 0x31ae2c38d011ba1) (w 0x10426b856d1b75 0x135401b89b298db 0x14742918d4302be 0x2d4470b49b38342)) (q (w 0x5646a183e101a2 0x327626a8bf70ada 0x350c69f856d09b5 0x13041f28b431c2e) (w 0x31b264ecc9d0d0a 0x208e64e88231832 0x372a636c6dd190d 0xa9c6224c9d87e2))))) (q (q (q (q (w 0xa5614a80b299bf 0x2baa1d8c3390761 0x33fe34b89831392 0x3372680c6d91fa5) (w 0x1b3a6a9caf50ce2 0x12443234bb5976a 0x13b468e88de9aeb 0x296e71d8a5a9b67)) (q (w 0x1f7a6ddc2930495 0x2c08647df93ee 0x372e2518cac821b 0x230a6e8c6931185) (w 0x3e444774dd98bb2 0x37d672488e91bb2 0x19ac334826d1b75 0x7b432f4dbb8672))) (q (q (w 0x103c4eb45af8b5e 0x205440d8a4d0fb6 0x3674473440f8b06 0x1f1c4d089c715d6) (w 0x197e34b8a530f92 0x239c1f680770841 0x11cc5498d9d1442 0x1f1c3e58995138e)) (q (w 0x127c34b88eb11c2 0x108632f85070a1a 0x83c031805d0179 0x195413580610656) (w 0x3474346824b090e 0xb9c17486d10d9e 0xf344078d610cfe 0x1b6c1638ffb07a6)))) (q (q (q (w 0xf32030c3a5111e 0x230a107c6cf1f7e 0x3764478465586de 0x294e79c88c28cbf) (w 0x224432a4d9d91d2 0x46c69a8d9c8cab 0x1b6c346865f11de 0x195632a88e511e2)) (q (w 0xecc32a8db310a1 0x2ae42aa465591e2 0x2ae65fd80b68cbf 0xf326cecdf10af9) (w 0x2e547d042b5856a 0x7346d34b95833e 0x1bd473b874111ce 0x2a5c01388c300e6))) (q (q (w 0x23a44928e931752 0x1f1c4ca849f11c2 0x294c57187cb1526 0x2b8c3e489a1141e) (w 0x1b6c472851110a2 0x36cc32a887109d2 0x230a0e6c3b311e2 0x73432ac8ef1c86)) (q (w 0x347447841cd91e2 0x282447441cd839a 0x1a5c47385f51bfa 0x230c47881cd11e6) (w 0x1bd646188f11c5e 0x23bc3a0c6e51b85 0x1bd647888c30dea 0x23c4438c5d91c9d))))))))) (q (q (q (q (q (q (q (q (w 0x10845684a099186 0x1bd427688510843 0x23cc2978a0911de 0x2eea37ac8f1039a) (w 0x3742159cbd70566 0x23946fa86e709d2 0x73447988f10dea 0x1bd66108980839b)) (q (w 0x282680986051d95 0x140a529cff50abd 0x122c14a40d581aa 0x1dc03986fc852b) (w 0x1a740358ada8a07 0x30864bb892895a3 0x396a6d3c5370ab9 0x416435d4db3858e))) (q (q (w 0x33fe2a08cfe8d77 0x351e16386e91a8d 0x18744ba8acb0f4d 0x40461f4acb8a5e) (w 0x14ae2958928987f 0x370e0d482c70185 0x95c2828b5915d5 0x26844c3858d09b6)) (q (w 0x42ec4614b5987d2 0x436009810c9ba3 0xf2a6ecc9f71b4d 0x1e45bc4df59772) (w 0xefc1c68eae9c33 0x15da64dcc9b077a 0x123c67e4e41834a 0x392614880b299fb)))) (q (q (q (w 0x2b8a72dc5030f4d 0x34472f4e6b9346 0x261c4d08c9481a3 0x17d432387fd192b) (w 0x3a9e149863c9cdf 0x11a2544c0e51511 0x98414244698a5e 0xcc4bc42858672)) (q (w 0xce0ec82010ba2 0x430a3f8c5a50fe1 0x22ac2c2842b08f2 0x2dc3418ce90562) (w 0x323c5654eaf8bb2 0x25d427283ed0976 0x2a2c3f38cf10b26 0x14bc4138829130e))) (q (q (w 0x164e2f784010b06 0x12ec56583ed1f51 0x352c2728cf100a6 0x10042c98c2b12ea) (w 0x2a2c41389870a5e 0x160c41487e71526 0x215c2d2905f0b27 0x152565c8290fce)) (q (w 0x265427284df0ce6 0x12046664c8f949a 0x45c7ca448195b6 0x45c37e4ccd8222) (w 0xa4c19641178222 0x28f25e3c207178e 0x34c4be4ecb8672 0x25f2066c0cd1d96))))) (q (q (q (q (w 0xcfc1a28a3d0196 0xb842c380cd0d0e 0x16741368b1a819b 0x161c103824b03c2) (w 0x3382069c0cd0032 0xc32670c0d305c2 0x3b2e0f0859d04da 0x33847658c170495)) (q (w 0x6406680d30b7e 0x5a066c2e10b0e 0x1a1c25f90130bee 0x2b6c034832d068a) (w 0x353412582e10b76 0x18a456785870fde 0x167c38683e081a7 0x79471a87928b77))) (q (q (w 0x34c2e0820b0b76 0x34e5678587019a 0x82c1f181e50b75 0x3342c385bf0b7a) (w 0x743d545f7959e 0x7962dd81e50f57 0x78476584c90b3d 0x1a943658a470d0e)) (q (w 0x17040348bc7065a 0xb842c381e50416 0x34c2fb8acf019a 0x66c45c40cd8bee) (w 0x172c2e488d881a7 0x18f2066c0cd0337 0x2ca2264c2eb086a 0x284a2ddcf0f1666)))) (q (q (q (w 0x17c400b45f78a82 0x4cc60545f18c66 0x2d0c47c8c108d97 0x403c1dc48b985c2) (w 0x1702509c503077e 0x2ca610585870336 0x2f1e47887171235 0x2f1a5b9c35d16e5)) (q (w 0xcac16a837f074a 0x1eaa5e3c20b1816 0x291c0dc4b299652 0x404c2cd41b98496) (w 0x3386802824a9823 0x172c6f68fd103ae 0x6342b884649bdb 0x182c0868fcd0136))) (q (q (w 0xb9c52384d902e2 0x37b45de832b14a2 0x3342c390130a36 0x34c105801700d2) (w 0x355a0b8c7ab1652 0x3c8c8098a391b5e 0x1a4066817109e2 0x2f1a0b8c7ab1652)) (q (w 0x1a406681c709da 0x6360b887ab1652 0x16843058a470fa9 0x5c2c39013031a) (w 0x1eac594806901a6 0x4140eb8d6e831b 0x161c60841058b96 0x33843d580170c16)))))) (q (q (q (q (q (w 0x1a410580d31fa2 0x11744ac45718f56 0x159c2b080bb08c6 0xa5c16885490ad2) (w 0x1b3c34282e70496 0x291c7ed832d0daa 0x17c00b80cd0b0e 0x384c069810500ca)) (q (w 0x16cc3d5820b00d2 0x34c7c242d18ae2 0x114c05e81b2865b 0x387c26980fd0a36) (w 0x16844f9815d02b6 0x182c1f8832d0d0a 0x161c0828e1305a2 0x5c10580d3019a))) (q (q (w 0x194034805f031a 0x148408641058f56 0x3e1434290a309a6 0x5c06980cd2026) (w 0x41608287ab031a 0x404c6088dd51471 0x355a0c6c5c90b0e 0xbaa168c46308ba)) (q (w 0xb9c1a3432d8486 0x114e07b9070868f 0x1ac413a84451251 0x362c64283bf0772) (w 0x159e2e48c6a8ac3 0x20322b4c1a51509 0x1f642ac855d0a0e 0xc5c78b83188ae3)))) (q (q (q (w 0x260413f89fe8b67 0x145c28d881284ff 0x25667f780d2901b 0x34a4f9c5cb1fb1) (w 0x40c2294a859f82 0x2ca611e8c8c88a7 0x423a5e3c10b2149 0x1b6c6504c6b8d3e)) (q (w 0x32362a38d00990b 0x12222ddc3a30b75 0xa146dd44899012 0x328630e8f749013) (w 0x359a5c8c5871721 0x40c5e24ce188b6 0x179e1fe85e6978b 0x238a45ccef51171))) (q (q (w 0x8e42c248e387b6 0x340606e8ff08b0b 0x3ed26b3c3db2051 0xd8c56c4d6f8242) (w 0x296e2988a5a95b3 0x27f26c5c0791b95 0xf6c78d49fd823a 0xf761ee84dc87b7)) (q (w 0x2ca26ecc770ac1 0xa1e06180bb050e 0x35b22b0cf0f1e31 0x312a63bc6dd0d3e) (w 0x22ac7aa4c4b948e 0x2bcc14185be9adb 0x1b846e44daf8cf6 0x372600887aa9b77))))) (q (q (q (q (w 0x1ab2609c2391825 0x21aa6e5c69909e6 0x2baa6eacc471492 0xda44e84ded8d2e) (w 0xe2c6d48eb693a3 0x37ae07a8dea9b53 0x1384237827b1da5 0x26546c68db70632)) (q (w 0x11be09082d71332 0x242447a892b11f9 0xb9c770824a9b1b 0xe442fb4e1f8d06) (w 0x107c1f7841c8bef 0x3b3e0d58efa87df 0x2c8a769c5a71401 0x4232261c22b0986))) (q (q (w 0x120c73d4ee98402 0xb9c4d68831143e 0x33e273dc2010d06 0x2f241664315862a) (w 0xf4c1e78261176a 0x189c55c42cd874a 0x25dc3f84ab98dae 0x2f425dac995149a)) (q (w 0x321a5e4cc3f0d0a 0x1a140f44bd18dbe 0x36920f4cbe7178a 0x36c2643c4bf0a2e) (w 0x71c31c4cf987f6 0x17d4184830b0696 0xe7e100839e8c73 0x149c2148c55026d)))) (q (q (q (w 0x9fa09bcb3b0a5a 0x28b46784b3b8a5e 0x325a516c5f5092e 0x14bc4764c5587fa) (w 0xd4416e8cdc992f 0x27dc84f813685bb 0x285c3c581ef1b4b 0x7be090829d077a)) (q (w 0x36960908da50f15 0x1d6c09b8a7d0f95 0x7bc09082dd17ca 0x23840e688df11ba) (w 0x13c6d241ef91d6 0x23ac0f787830f0e 0x13e46e812111c2 0x5120f7c1211fc9))) (q (q (w 0x4002812101d6 0xc5c02b87b68003 0x1c9c4cc89950636 0xd8c11b87230002) (w 0x2f941de83b9053a 0x609082dd03de 0x26644ca87b7062d 0x8de1f984da81d7)) (q (w 0x23a4492892b11cd 0x237c3488dfd0bae 0xfce27488c3039a 0x13a41f98d1711e5) (w 0x1c8e60b8d6087e7 0x23ba3dbc4a316f1 0xfce46183f317aa 0x268435883b51671))))))) (q (q (q (q (q (q (w 0xed624f8ae30f92 0x364151836116b5 0x141428684db1252 0xe041c38e89076a) (w 0x23cc67588ef009e 0x48464b85e71b0e 0x237c47088eb11ba 0xfa41f988e5039a)) (q (w 0x160c8434bd59186 0x42ec47488e711de 0x2f546fe83111c5e 0xfcc47288e11186) (w 0x23a449289de97ab 0x2f547178dfd11ce 0x230c1f988e5093e 0xd8404749df91de))) (q (q (w 0x22a435887150eae 0x1f343c687f51342 0x127c57187d30f92 0x376c1c383811d12) (w 0x23e0a480732136 0x14342888c3b0011 0x52484d8073011e 0x2a2c3958775028a)) (q (w 0x361c2f388e111d6 0x237c1f988e50242 0x14343ab408f839a 0x1e1c3e588a915c6) (w 0x1dd685d89de8e2b 0x1e0c3c589f708d1 0x1dd63ba88c28feb 0x3682454c3631cad)))) (q (q (q (w 0x136c25c810f0a0a 0x22a450e84d702b6 0x17d42c185ed07d2 0x249437f85d711ce) (w 0x237c4618dfd11d2 0x1bc3ba8851039a 0x23946e888ef093e 0x14443e749df87e6)) (q (w 0x385423d47cf86c6 0x23a42c986f688f7 0x23ac359869708f6 0x23940e688df11c2) (w 0x1bde3ba885107e6 0x30ac82783c716b1 0x261c52688050b22 0x1e643cb8b0307d6))) (q (q (w 0x24942c1841f1782 0x17d44618dfd11d2 0x383436b88ef093e 0x23ac50e86f711e6) (w 0x277c3ba885111c2 0x1bde47383f311ca 0x277c24f8f87083d 0x2f9c49283f311ca)) (q (w 0x174c34847758dee 0x1bde37b877511de 0x1bdc28889df152d 0x2ada3bac3f311ca) (w 0x27d4402c7c90cde 0x287629889df9b36 0x239c5f389250ee9 0x3744477849f1152))))) (q (q (q (q (w 0xfcc47281cd11be 0xd3237bc4ed0dee 0x1dd647988dd1e6e 0x1cc2888ba10011) (w 0x426c0a483b50822 0x2a2c395808f028a 0xe041c387151d12 0x48402785e71b0e)) (q (w 0x239447088eb0622 0x13e0e688df07e6 0x23bc02787751185 0x169442886b3036a) (w 0x23942978420811f 0x3cdc85f43b587e6 0x23cc64b88dd1186 0x23944288891011e))) (q (q (w 0x23e0e688df07e6 0x2ec45de90c70f89 0x3ce478c86c7148a 0x23cc02788dd069a) (w 0x239446185d1076a 0x1a0c2d2885107e6 0x892027c6f7011e 0x238c16283ed17e6)) (q (w 0x20a43d388351516 0x361c4d487d70942 0x14bc80a8f7d1302 0x23cc1bf85e70d2e) (w 0x42fc36b8f19021e 0x23ac4488f390402 0x17341f988e511c2 0x123c1fe8a98869b)))) (q (q (q (w 0x239c1a688c2876b 0x1f1c445434d91de 0xdfc7f18e3b0532 0x331c3138ab90a4a) (w 0x237464b88f30dae 0xfcc4728851069a 0x23bc2e681cd11be 0x1a0c2c08587009e)) (q (w 0x27d2027c6f7011e 0x2de2047c5270976 0x140c80e834d8aa6 0x3222208cb3f0e0a) (w 0x3f1c2ff8ebf14da 0x108634b852f0b26 0x1dc37c8749191d 0x407408a81210f8e))) (q (q (w 0x127c18f855d1532 0x23841f988e50a62 0x164e08d8d348aa7 0x154e42885530ca9) (w 0x154c479811b2161 0x239437b8851124a 0x23a40e688df07e6 0xd84420404f809e)) (q (w 0x185c69c41cd86a2 0x172c0eb90bc87e7 0x21c01b81e28aa7 0x8947c982b904c6) (w 0x1a473081d70aa6 0x78e1008e350b96 0x31aa2a9cfdb0da9 0x2bcc55945cb8dc2)))))) (q (q (q (q (q (w 0xfec86246558496 0xd8c26e855e8def 0x31c0c944dd8a22 0x7b42a940a98152) (w 0x31e2d485ad0c22 0x3e9a2a9c11b09c9 0x1aa22d4c4e52136 0x11162868555088a)) (q (w 0x1b841b782b30599 0x1dd61c3871a8e2b 0x8423e2c50713b9 0x3b847b6421180ba) (w 0x1ae2351c5870d46 0x390235cc929145e 0x13c47848358a3a 0x21462a38bd8809f))) (q (q (w 0x1712445c5471e39 0x2ccc02748918a8a 0x23762248b169187 0x237e2c385c71a99) (w 0xf6a470c69f0da1 0xc3a472c987132a 0x1c82473cbfd1c46 0x337401481230252)) (q (w 0xe2416b871715c2 0x14bc4e08cdc8247 0xa7430141299b2e 0x2b5c57146039252) (w 0x38040f18d2a8e2f 0x8da0f1c201064a 0x232c02748e98a36 0x54c0a78bc89197)))) (q (q (q (w 0x234444788d6829f 0xf345dc81b091d7 0x18ec85982bf00c2 0x1544763828f0496) (w 0xb84173813d0db6 0xafe1d285a50e46 0x3b1c05c8061107d 0x1c9c6ed88d7074a)) (q (w 0x43c6b48c570b06 0x1c8c17082bf0656 0xe9447585a50802 0x1b2424386110a4a) (w 0x3fec1be40618db6 0x358414182390486 0xe9476383251612 0x16c25980bc8507))) (q (q (w 0x2ec409a90230142 0x3fec11c828f0656 0x30a42438e3d0c76 0xba41738d771d1a) (w 0xe9476382830cfe 0x100420e40a18db6 0x60c3ce84d907d2 0x52427e81b10e5a)) (q (w 0x83c147832b021e 0x35dc74684870c76 0xe9409e867f0d0a 0x60e2d285510db6) (w 0x5242928b630e4d 0x1c8c0f6810f0da6 0xb340c18325064e 0x4f42d280a11692))))) (q (q (q (q (w 0x2862a886db074a 0x39542828b2b0aad 0x408c06588d10ace 0x19f42928bb1026a) (w 0xe943598e8d0da6 0x1a320c1c6db0aa2 0x1f4c0c187230b6a 0x19c08781490e62)) (q (w 0xe9409e8325064e 0x60e36d8b490142 0x233c24f85f50c95 0x20041e6829911ae) (w 0x5240d8872d1772 0x35942da832b021e 0xe94763813d117e 0x18441668b490aa2))) (q (q (w 0x3a3446886db0d1a 0x2841d281830cfe 0x60e56589808143 0x6c66a480ef0f55) (w 0x1eaa107c5a712c5 0x29ca083c10701ea 0x32dc6e342838d2e 0x348c3378aa6851f)) (q (w 0x2a6c4c142bf8a5e 0xb6c74b42cd9b8e 0xad615a8b0889fb 0x159e02e805b0655) (w 0x24a22dac2c719ed 0x32cc027463b9766 0x81405582968c97 0x130409a8ec2840b)))) (q (q (q (w 0x92628682488d93 0x2dc32984cf0b35 0x2f9c2c386e311f6 0x3fe447d48eb9aca) (w 0x241427684e910a6 0x2f9c2e880d911d6 0x1b9436d863c91d7 0x16741f8860c8c7b)) (q (w 0x17242c388ef9472 0x23ea0f3c1e711e3 0x20b2479cbe709d2 0x2414726849f1bb2) (w 0x39dc36d86e51212 0x161c47980b70c22 0xb5470349258b92 0x76c3518d8f009e))) (q (q (w 0x30443b784c5038e 0x194c417859b0b3a 0x24243788e4d0c52 0x2dc3088551112a) (w 0x2f9c2e4858711e6 0xefa314c92511ea 0x41e40b646a39e96 0x20dc48187ad0982)) (q (w 0x21cc3518299054e 0x27cc56985050a22 0x131406a8e5e82db 0x17cc2cd8c110996) (w 0x1844027835d02da 0x3f7c475892511ea 0x161c05b86c10d8a 0x223c482849f0b92)))))))) (q (q (q (q (q (q (q (w 0x3565f388f30c52 0x3d4c2ce826d11e1 0x223c7a380d503b6 0x17242c388eb0c52) (w 0x2a2c37d82f681ab 0x393441788290ede 0x231406a8d6482db 0x3e9470f8ee881ab)) (q (w 0x17243f78e770cb2 0x40646ad44c58b0e 0xc0c028420b8416 0x2dc0da86530b3a) (w 0x33402785c90b0e 0x13b442744cb9aca 0xfdc22f8d568b37 0x17242c38ffd156a))) (q (q (w 0xbe406e8e6488bf 0x18a45b287648c53 0x1a8e1ae858b1192 0x3c8a2cdc59b17cd) (w 0x161c2cd86c19e6e 0x3f7c0c6801a8b37 0x161c38584c90d3e 0x3340f3823d0472)) (q (w 0x17c416a86a28993 0xfec3528171085e 0x1eac0238d5b0812 0x79c11c824d0992) (w 0x13c360859b027a 0x17242c380b7019a 0x27ea0b8cbe70996 0xd7457b83bf0ce2)))) (q (q (q (w 0x7740e385f31916 0x355c066804f1472 0x77446b817107ea 0x5c426583f51472) (w 0x102403180bc8813 0x2b6c2e08207185a 0x41b451c81dd006a 0x161c21582d107ea)) (q (w 0x132c1d985510b92 0x161c55a81710016 0x18e0b884cb0b92 0x3520b8c5870d81) (w 0x1314463406380c6 0x18c2e48587016e 0x231a168c0d50172 0x18e03180d502e2))) (q (q (w 0x356c55a84c90865 0x161c31e86a50856 0x359436d80d30b92 0x2ebc1058ada87eb) (w 0xfd410386370526 0x172473d81e2840f 0xb44031820701a6 0x3542e48587016e)) (q (w 0x78e3388d0480c7 0x2f9c103c4e91199 0xb462a288e08417 0x3052031c0630415) (w 0x5c403143f58d2e 0x1a0c360406381aa 0x80436380d5864a 0x3520b8c5d10d1a))))) (q (q (q (q (w 0x174472340d58402 0xf0c27486f08813 0x1a44346820101a6 0x2fa262c5d102e2) (w 0x99e5d58267078a 0x92c0f583391ea5 0x21c7f680cb04ce 0x3974112822b00b6)) (q (w 0x1a3410080d3098a 0x3804753848b19da 0xa4c35288310d06 0x1744031817101aa) (w 0x227401d840c878b 0x4cc1cf822b1fda 0x42f4785815102a6 0x20c43418e01078a))) (q (q (w 0x3a9c3528ced0916 0x80406981710526 0x5c606a85d10d22 0x8ac01d80bb1139) (w 0x5440a98f85073e 0x80406990bd1e16 0xf0c20486f08077 0x8042e8868d01a6)) (q (w 0x2fc0c38e548177 0x15cc37840318062 0x15840f583090062 0x424c1f180cb04ce) (w 0xec05d8e5d044a 0x354346820101a6 0x121423c842b0d02 0x1a42e8869115b6)))) (q (q (q (w 0x98413282248063 0x89415c80868077 0x2ee10085d11bc2 0x54648c8341121d) (w 0xd740a48c090e51 0x54486281c710b6 0x2ec12f822b00de 0xfe478584d90a0a)) (q (w 0x174410080d307c6 0x2ee56d842b07f6 0x5465d881d52179 0x32c5a180bb009d) (w 0x39b46e7815107c6 0x1a0408780311b7a 0x26b468380690cf6 0x5c452285bf1946))) (q (q (w 0x174406980630402 0x24145bf88fa8063 0x7f472c40bb8062 0x54e0698ce882a3) (w 0x25fc07986831ba5 0x5cc1bc8f5502a6 0x21ca079c15101a6 0x18c47e80f31152)) (q (w 0x1b6c47a890511f6 0x3ce01885d10d1a 0x42486081fd1ef9 0x127c4d2851110e6) (w 0x242437886970a5e 0x34c34680bb01e6 0x18c47e85f50ba2 0x2ee018890511f6)))))) (q (q (q (q (q (w 0x2c745d98b3b0eb1 0x1f243e389a1138e 0x1a5c2f3855d0eae 0x141c286849f0a5e) (w 0x240447b849f134a 0x241403188fd0bea 0x14bc34b80bb009e 0x3ce018890911f6)) (q (w 0x3ce20a9c35d194d 0x54c47a81718db6 0x61e027806311fa 0x39406e8c6f0821) (w 0x179c3d384291fee 0x143437f8853093e 0x13c07981870a0e 0x240447b85d10176))) (q (q (w 0x2ee018890511f6 0x394531879917b5 0x2ea079c07707da 0x174437f88530236) (w 0xc66fe84e90062 0x15fa05dcf350005 0x28947264187895a 0xa4e01888c484cf)) (q (w 0x213c1cfc1031045 0xc4069868f0d22 0x2e8c37388c68787 0x2abc58c815e878b) (w 0x243402380028813 0x20cc0d5840901b2 0x1dbc40089211e42 0x236c63a8821103a)))) (q (q (q (w 0xd74469884f03be 0xa4c1e1804f078a 0xf0e2fa88570062 0x233a204c3610eb5) (w 0xf0e01880630786 0xc41e184ef109d 0x78e0f182f88787 0x103641087311f71)) (q (w 0xbe4208cc9f0ed9 0xd742068d050ce2 0x694419440d8bea 0x46c228857f1b16) (w 0x13a436c8c8d1986 0x12161f484bf0a3a 0x136c24283f511b5 0x147420680d909aa))) (q (q (w 0x103646785f509d2 0xf12242c1a70e29 0xf0c0188063081a 0x42401f8d48878b) (w 0xb842748e370a3a 0xa4c03183c5009e 0x2edc65e43c58062 0x2d42206c1391756)) (q (w 0x10346ac89790d92 0x13a43488d171866 0x4f4018829300c6 0x2ea1e1c3c50786) (w 0xfd446343c5853a 0x2e8c68b86e711b6 0x18c46785f509d2 0x235c1e1804f0062))))) (q (q (q (q (w 0x226c00443c38062 0x348c84d81450cde 0x26546af87d30e62 0x2fc21fac5590f8e) (w 0xe8c5f8440d8756 0x122e01888d68747 0x1e82262cc551d75 0x290c0a044c99ebe)) (q (w 0x131408a82db01ba 0x3cc1ae849f0992 0x5060a985070bea 0x2ecc3288fe7026d) (w 0x1cc44d088010fa6 0x1e9a262c7290e5a 0x37409f85030bce 0x1dbc1e283be8993))) (q (q (w 0x2cfc09b87d30f1a 0x17d4079835d028a 0xefc5d98fe8878b 0x27dc3c28821026e) (w 0xd743b68a410ede 0x1586454886e8997 0xb845a083a31665 0x4c403f801c8747)) (q (w 0x674557815f1a86 0x1a3200ec0fd09da 0x136a2b9c6db17c2 0x67c07e8deb1a36) (w 0x2694282851110de 0x34741a488db0d2e 0x383c490459b89da 0x21bc00e88331916)))) (q (q (q (w 0x166c46388a906ba 0x13122cdc49f0bea 0x141c26483c51d7a 0x54c1ae81411b12) (w 0x50624f85f50996 0x236c2ae89a318e9 0x2821e2c49f0692 0xf14050c5730346)) (q (w 0x34c569851110de 0x1316427849f0bea 0x141c4ca84731441 0x1a5c3e389a51352) (w 0x234c1a488db0aba 0x28424f85f51192 0x231c262836910de 0x166c42780f30282))) (q (q (w 0x2324469829301a6 0x233c24582ed0bea 0x11ea050c03100c6 0x22a44378379081a) (w 0x6c45a083a3118e 0x233c17080d30d96 0xf1452c886e8283 0x15820d8c8cf1152)) (q (w 0xb840d8840d19d2 0x3647fc41b1919e 0x6c446383a31a92 0xb840698141109e) (w 0xc403180a1009e 0x28624583c30526 0x17d44c389a108c1 0xf0c05088cc8283))))))) (q (q (q (q (w 0xd746ea40318062 0xc444789490143 0x6c4438890e8363 0x3e120d8c031119a) (w 0xa145228a3d0196 0x3c4475182e10cb2 0x20a454584e48527 0x35b4623854107f6)) (q (w 0x16c1f380cb16fa 0x43c77482930456 0x80475180331e22 0x223c4a482e1114a) (w 0x173434686e5121e 0x23ec0d8804f119a 0x189c5fd40338062 0x2e9c01940cb836a))) (q (q (w 0x2c32019c0310b9a 0x1bfc42941b194ca 0x3ce20dac0310b9a 0xa4e46280310dca) (w 0xe140018a050ae1 0xe1ae8b4d071e 0x10a469087f51b81 0x39406e87050e06)) (q (w 0x407434b89a90006 0xd7466085070a5e 0x393464889dc8007 0x205440f89c713ee) (w 0x141c001822f1d7e 0xd742978cc11352 0xe34b890111ee 0x11a42ac89a90f89)))) (q (q (w 0x1a5c2978e4d1676 0x207c4fb8815138e 0xe163158eae845f 0xe3e0848f550472) (w 0x13c297889b10e6 0x16947cf86970006 0x23f444a80310c82 0xcc0da88c500c6)) (w 0x21ca001c29311ea 0x1e466b41b59136 0xe8e6a780308527 0xf0e3e488271fe5))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,279806487811071712799530098695),(1,136904701296694),(3,596759038729728526199278665860),(4,19949194611137382822494212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,9187302793761097130097),(21,1477219162093846533),(23,15385039450175134900229),(24,136905305677878),(25,136904700592182),(29,1044939029009997990),(30,68916889231285583149793437),(31,120960775921797),(32,120960776290437),(33,7637744768020833730696),(36,3468280650071422345223),(39,1474612),(40,17047003262),(42,108209708004949294739537943),(48,42374193277438246228867163440466894873),(49,136904701681718),(53,1148550411634647175),(54,1008912431551160473),(56,3568500366627193193559335645011754499155574788),(69,71946615459846854524409326806384418862),(70,1052281677784264068520481103889),(71,53332488708166),(79,631419243840446821342454792354),(80,8523358261),(84,47525377332660031543659090632039858182),(88,571992890495377446),(91,9187550532977523703905),(92,136905372770497),(93,419274401176634160867116231973067919925268),(99,7261734054629727131314445433454662),(100,130869245464505973024653331),(101,9445881520549642690750),(102,127008962437301),(103,66497856775238581576958099),(104,77682892826202086195781779),(105,1966243),(106,1121523313560445097),(117,1860025133172187158),(121,34156139355750087683940357),(130,42374010715946587046437488984683856004),(131,131951932645510),(134,810733705035423879),(137,1396149973036507155),(139,1787965337627713540),(145,2398346975800010702872),(148,38386973733882840616460310),(155,15054128493345349836866),(156,104465887043719),(160,1878063173798952996),(167,815235655328145541),(168,9408884439712303276201),(169,4169419077553211580469),(170,4685936918814521745433),(181,47525620721578902731620965680362438670),(182,38387453493348343187152932),(184,1148554809680863401),(186,86441664509200697686990870),(193,38387195256960555451662360),(195,77379554481080115515359377),(196,66498963579883003948712076),(198,5050891988826462662457761843183748),(199,1040437078246555702),(205,15638257893),(216,77380144857964065150337189),(218,55011880726109111991148598),(219,23623245921),(220,9408663731992735826082),(221,1950091627557437476),(222,138003474841748),(225,12886237236),(226,1441214007528095761),(230,314470321470415540720478199869),(231,1315106069726666756),(232,1315106070263537668),(239,140204444491929),(241,114859316544163674591764500),(242,594281345004146879235148103814),(243,616566683636723439986317525124),(244,75264155639649756528189572),(245,1026919682631049348),(247,176475307450375),(250,153934245339143),(251,202326246514785),(258,71938096854073946101915783),(259,136903761657952),(260,1040455772629491847),(261,1121523316177567840),(262,71939646596776408078729384),(263,846789374361613980962442764313),(264,1035927981531652233),(265,2398355985748178935833),(270,9445746396616225054880),(279,943348697462780644102742220866),(283,990910679035838597),(285,32038895664264827462058000),(287,1121528813937238169),(290,69826572509281),(291,75263897394255869184082073),(292,314470321470447075263718572076),(293,102266259734690),(299,1603336999258267693),(300,1657386790648389669),(301,4685968444011913338905),(302,126034501461787381667758092),(307,4685981961960507056208),(311,16108069005),(315,1288081173763186710),(319,210015244501039),(321,572016532612694076),(322,105016045478050),(323,62871743399174749788635270),(324,8560329707621518287023),(325,436900847076032534),(326,837769598330101906),(327,572010482681421849),(329,3579091732646768836625),(330,16040190086),(335,1612358493171146850),(338,58492522448082074673705771915937243180),(345,77378373722796522057474193),(346,5192893615154119108663922715328674),(351,572010485164523542),(356,1927591222076416020),(358,572008833413980185),(359,12886237208),(360,1153061707440677054),(361,1013416029299310728),(366,292768064599416854),(373,139654822838458),(375,34897455101275552221723189660698893114725278105644),(378,121509860581509),(384,77380144799411770892746909),(385,69825498456117),(394,421967749342159461738577318738276605116420),(399,508963389252026390),(406,139654822838447),(411,126035017979635242799374362),(416,508960090381402120),(419,860288146155643045),(420,139649251811423),(422,29319956425902012231761928),(423,2150098845719558013830939430526982),(428,11807303351597028188180),(431,14905446626656480772125),(439,9408852893622244491421),(444,851279847053607069),(450,338961285132428904011992810226725143421025),(455,5050916748232080102142265502441569),(459,210015244501051),(463,636371608423685723653464670361),(464,1148524020670759074),(465,140754200354870),(471,10939588632),(472,1144019321397625006),(474,53332622827528),(481,8437796868765443411291076295139372),(483,1657386790648406055),(484,23623114829),(491,80273342496835),(492,125351909523523),(493,881516675298209404273119379460),(494,3800466173983124037655),(495,126045163959114853190877234),(496,887298196832829572),(497,896305396087570564),(498,950348591616016516),(499,124804368744580),(503,12102523333613012975620),(505,34155954870292205112000559),(506,1967626492089326796731329848459270),(508,125358017388676),(516,15089914069593136513070),(517,8264956589474239512672),(519,14056914439506230026321),(520,20736843796),(523,12102523333613684621382),(528,21103644623549703608220197558589866049),(532,15053020595190753755202),(534,923326993851793540),(536,972883632921452694),(537,932334193106534532),(539,614090803816416130059610931383),(540,986377388634980484),(541,1860038326841819161),(542,65894242622850078675615876),(544,1121528813736173784),(546,14021110830164813267021),(549,13577312605486631723077),(551,9445818456959042035872),(553,99515802632216),(556,118761350340756),(559,9187559539626888331397),(565,311994743623349217923564748808),(567,68623545440668261870596894294918135833),(569,227057674887247),(570,4169401060403775447076),(571,69826572509278),(576,1148555357289169030),(578,77077876451004021784985757),(580,4685981958109330333749),(588,1878056575118319633),(589,479170744036687511012086748975743252226077),(590,14020912666833674739757),(594,14021065786471622426646),(602,118759403888787),(609,574474000815780173888225616008),(612,2150175605558333572406813491634185),(622,7708187255892936311700969948192797),(627,1026939474309972100),(636,77378373754328316653076637),(637,15385007946422381330458),(638,1878068121399894035),(639,139654822863034),(641,1787965337627672585),(655,22951976985),(657,123708212748441),(660,980554901272097694702830632989),(661,2150175607069564678944540112306220),(677,314468810017930061361778638892),(678,125358822563987),(681,188022797156377),(685,1715924790651093072),(688,6198808632437464899649),(691,104465886683271),(692,77077913344508114605678737),(696,871541827770219226154515415084),(706,8892375605648972701865),(708,15436906723),(710,114855922523417888942424101),(713,62129319976985),(714,2213857015964125831176),(715,1603343596529418276),(724,56830176156968597671105403644186640402),(727,1022646678062659966637974544454),(728,13208620918393862373446),(729,93702598165046504173256710),(730,72846082603469412171366536),(731,1121523314164293758),(732,2924887),(733,8449478085502700003490),(738,77077323035185857238147225),(741,1148541614736023735),(749,136349911621725),(751,188024743313430),(752,188022797230102),(755,6510206998),(757,292764215570276360),(758,3984951637365066612804),(759,69826371182689),(760,77077839584555615481380999),(763,69826370871344),(769,148380726276937133354443399985792811409452),(772,633898146676441616215547707565),(774,131957301805228),(775,130307430383788),(784,13503521126143398363182),(785,13503584177088541343790),(786,13503584176538181550126),(788,6247229765882061438279230744109062),(790,9445881516150522241214),(792,124809335308436),(796,54710461045047084926672988),(797,63140520562491190380812954459311554604),(799,1144045712428351662),(802,99143871207526042492780593),(805,106115154288692),(810,77077359874610465344946338),(811,9408924973208125710498),(815,4501442454832206708796),(819,633898146602546534286789836975),(828,1878068121400131634),(841,1153058409308422313),(846,1148550411634647238),(860,4259615216634763967248433322393708887756169260),(861,945896811412547764048678862926),(862,17047683127),(865,141304090280127),(868,76774574895786305837498502),(890,4685896368825488080944),(891,109407917277206),(892,1769950938648330244),(894,1787965337157812228),(895,16712007833),(896,124824616366434476418564115),(897,1823994134176776196),(898,1842008532686258180),(899,99516138307731),(900,1932071729878958099),(901,137454121574547),(902,1044961022799282309),(903,226507918942300),(904,1445717610041311280),(905,594278926303732231058777817224),(907,4169401060404111065148),(908,3350799),(909,1751958533056086060),(910,1769972931565568044),(911,124826092160020613624643610),(912,1033125766064871882756),(913,8818579599613347905704),(914,3350805),(917,3449113),(919,3514649),(920,3547417),(922,3416349),(923,3514653),(924,3547421),(926,3514655),(927,3547423),(928,1121528812863496361),(929,32038674276312695781498884),(931,3350821),(933,3252519),(935,3350823),(936,262472305979671133941301526556),(937,14499618272979467206722),(938,1783483730447679532),(939,14942340130748496445506),(940,1819512527466643500),(941,1842030525603495980),(942,1824016129577287746),(945,3350833),(947,18790686728),(948,3121461),(951,3547445),(952,2398346971949840908296),(954,117571946960034927953240108),(957,3547447),(958,3252549),(959,3318085),(960,227056064020502),(966,3547457),(967,7121294493398921978018),(968,80273342496875),(969,92368775725188),(973,3023177),(974,3481929),(975,1616854393330737160),(977,1026900988382969956),(978,864771401797632064),(979,14610298737421724516418),(980,1143994578694602878),(981,131951194325124),(982,819735405523927094),(983,1035908187637710950),(984,684627416702812184),(985,99517749076101),(987,4169279426377646481416),(989,572007734573498423),(991,1008886589873487968),(999,436893148682518557),(1000,657604719426961424),(1002,1040435979809554582),(1004,193520556818509),(1005,3449189),(1006,3481957),(1007,2924897),(1008,34155954888289009623400468),(1009,36876406957859438825275430),(1011,3449191),(1012,3481959),(1016,7261414632850921361004237221888066),(1020,1387137824704405529),(1024,3481969),(1025,4422080338314117699579800034803847),(1026,194069976997948),(1028,77380144830929270763659426),(1029,7748194942241286616875219410231340),(1030,136354543149262),(1031,103915929854108),(1032,2251609932265689667761881548546063),(1033,136354073264332),(1035,1715933586945458268),(1036,1116993323170717828),(1042,15238406777397785845785),(1050,8302034751047790207121),(1053,1724912745834758166),(1056,314470321470415540720478142508),(1061,9445602264932789985425),(1064,77380661380305078804144288),(1067,548888),(1068,8523276341),(1073,1265571975343423510),(1077,175930383802428),(1078,77380144857964065217847501),(1084,1148541615004549255),(1089,2398346971949840891912),(1093,77380661380305079072579744),(1095,140204444623079),(1096,77077323026178108227592345),(1097,617046481572593734),(1099,13245334269153927553118),(1101,549492487161913373),(1103,940906974150813457501633282170),(1104,572019281861468189),(1105,2029367048981818032136),(1107,15053034108739421585474),(1108,508962289740161053),(1109,1085494517078286505),(1111,47522051017484428944849675546773340177),(1112,193520556703773),(1113,17114800353),(1114,1932114066714402908),(1115,1711563578248929325),(1116,864791745917010068),(1117,62128581517357),(1119,9445881510650816422063),(1121,869298643609600052),(1125,9408969986661927780404),(1130,1040439),(1134,208915397189701),(1135,1085494519158710445),(1137,1788117074862850052),(1138,1032566818524323957478663569412),(1139,8560320693825529356452),(1140,1013428677172691077),(1142,572008834085085209),(1143,616566683673625962274650161316),(1147,1491011),(1148,9408663734191759048854),(1153,8560329678483520364679),(1163,13577312604387119865903),(1168,1657386792057839633),(1169,14942159953224739758086),(1172,262470492037476332793191841836),(1173,4685981958111746375745),(1174,139650191073343),(1175,170428664832053),(1177,100617461989529),(1179,136349240836228),(1181,136904298733721),(1185,1657386792527700016),(1191,118753497489429),(1196,127558852305022),(1201,12618144956901021376537),(1203,1031445275443699845),(1205,14093884496543895789647),(1209,175926223011895),(1210,188023401332818),(1211,1540287703919771727),(1212,100617461989524),(1213,154488967798876),(1214,104465887043734),(1215,846776247090651269),(1216,210015244501054),(1217,210015244501047),(1218,945889561695021247654955565118),(1219,3416421),(1220,34156213174253781957345348),(1221,423376849557700628),(1222,423376849557700616),(1223,53331011772424),(1224,188022998482966),(1225,188025012019225),(1226,3383639),(1227,2810185),(1228,3383607),(1229,2547993),(1230,2287643992258225815572),(1231,210015244525623),(1232,3416445),(1233,3121505),(1234,4501491996077509541968),(1235,549498534677430364),(1236,549494686386733133),(1237,30225580658762184805892100),(1238,1071984270166614182),(1239,153935319080980),(1240,1720444884227965007),(1241,8302007699759789449364),(1242,1153061708313116883),(1243,369333654029254676),(1244,51678724390931),(1245,423383446627467281),(1246,13023973324872827199510),(1247,12655038443398636167190),(1248,188022797000726),(1249,1396149973036736534),(1250,170428463505461),(1251,3383679),(1252,3137917),(1253,69825162911804),(1254,4685981958111746293808),(1255,1148524020133961863),(1256,1387137825643929625),(1257,3800322042298951213078),(1258,188022998482969),(1259,1612349146651205702),(1260,990910679371653273),(1261,11363649242107861958661),(1262,2271904730338006202848682145497134),(1263,436900847076032572),(1264,3137889),(1265,210562987049040),(1266,67964530076134675750636250732641624093),(1267,1148554809748234456),(1268,226505905651792),(1269,193521630584861),(1270,2287666511357753368596),(1271,128105990357056),(1272,3456759802610970293228846808983953707041439748),(1273,127008962322565),(1274,436900847076130886),(1275,3514721),(1276,4685981958111746310204),(1278,463901001544572935),(1279,210015244632158),(1280,14094852773213029253142),(1281,1148524020133937302),(1283,210015244632126),(1284,8892371100950639263949),(1285,226505905651741),(1286,1720444882952658999),(1287,1711429986982141981),(1288,4685909879623900332057),(1289,6490650879656382514377613209911305),(1290,4058747612062395187222),(1291,2398355982998929981462),(1292,680105673052921950),(1293,1387141674270367780),(1294,53332488536124),(1295,8560158547195238596744),(1296,6936846556150277311807848685182980),(1297,92369245610036),(1299,3023207),(1300,986407079744086164),(1301,124825391345878697446154249),(1302,508962289807368240),(1303,2576128490155799620174094440783916),(1304,103366241001619),(1305,12617949331),(1306,1261037034399662085),(1307,1585329197751713884),(1308,1121523316177797284),(1309,1720444884026351671),(1311,1044962122310688903),(1312,3416373),(1315,1148522920622260386),(1316,3137857),(1317,208914457829467),(1318,3383655),(1319,436900845599203336),(1320,116010759012502),(1321,3579082725447514112020),(1322,103366241173657),(1323,4169428086949341995044),(1325,436899745551015961),(1326,1860056471401119766),(1327,65287455004398081054048273),(1328,10478187516018175410188),(1331,29318886388636702986174489),(1332,572019281996062785),(1333,1860016886029533206),(1334,3121509),(1335,169882734526524),(1336,1711437683899146269),(1338,2951794317512816099336),(1339,226503757905980),(1340,1121524411662123108),(1341,76775202125622708045914244),(1342,8539156906375245416729863998611478),(1343,549489736436662332),(1344,7969754636151019479173),(1345,484580037223544979833145699940831188074540),(1346,127556302217379),(1347,11990861078954968186946),(1348,14499438108649850052614),(1349,3449175),(1350,3137879),(1351,188025012019291),(1352,9445818464106941358256),(1353,3449161),(1354,436900846270709768),(1355,436899746759098376),(1356,436900846270726152),(1357,3137847),(1358,13134536697924198506501),(1359,1441221704109449264),(1360,279256165937225748),(1361,125906229543045),(1362,8855482116403384385732),(1363,4686022487209388245054),(1364,32039596730626465721270276),(1365,115461875466333),(1366,62871706577752443885592712),(1368,208923115077692),(1373,549492487027818556),(1374,1860038326841819158),(1375,226507583488060),(1376,572010485164671031),(1377,3121495),(1378,3514711),(1379,2810167),(1380,869283249036984348),(1381,14130777974245820211224),(1382,208915732856892),(1383,15571148963),(1384,1148550411634647246),(1385,486442092244631612),(1386,77380144655275139454468253),(1388,53330676531229),(1389,13826056326),(1390,9445602257235134111805),(1391,549492487161815069),(1392,2398355985748044693524),(1393,193521630584924),(1394,71939646596686239601205256),(1395,549492487162134588),(1396,9445818464106941382829),(1397,1711434936194211932),(1398,436900847076032537),(1399,69823686434869),(1400,1148555908722974926),(1401,1148555905367113890),(1402,549498532529684540),(1403,549498532529610800),(1404,3468357211266765602838),(1405,3468303168071438483481),(1406,1026924081684324520),(1407,208914457813083),(1408,175933739245628),(1409,3514697),(1410,14020074997303654973489),(1411,7707949547534311202693076124139580),(1413,1585329197751713809),(1414,77380144857964065150337196),(1415,208919893852252),(1416,1121528263174127640),(1417,436900846270726166),(1418,2213848007114865426452),(1421,103366375415972),(1422,1711434936193818669),(1423,767541564736407759832586698756),(1424,1071984270166999246),(1425,1040433780048076967),(1426,9482747975549525532736),(1427,572019281593335863),(1428,7121222419309793493125),(1430,1585320401457348685),(1431,1477242806694625348),(1432,114861087454136391097352260),(1433,869298644079460514),(1434,1143993478645817425),(1435,4169459615997507649616),(1436,4169450602750603296816),(1437,210015244525615),(1438,2531609),(1439,1842008533156159492),(1441,99517749108884),(1442,15237582613718174720022),(1443,4169256928720676110353),(1444,92368640614409),(1445,1612349146651058246),(1447,170975736021000),(1448,1049457474527338644),(1449,1860047126156328982),(1450,124830151204892793898000481),(1451,4169428084752600760402),(1453,2398346971949840908308),(1454,1116979029519540358),(1455,7674638256168252850185),(1456,122414069709916001290829830),(1457,227056064118822),(1459,23623114832),(1460,118761349423125),(1461,1477288985042141192),(1462,99140034721629315506159624),(1463,27649646672),(1464,11806425149670295044113),(1465,105563585749045),(1466,1878051626175340564),(1467,1589821250023628820),(1468,360326454774513672),(1469,53331683229718),(1470,7084410011351044554900),(1472,92369446510685),(1473,100615380787251),(1474,1031445275443626117),(1475,572010485298667549),(1476,4501491996077509443613),(1477,4685959436814604959773),(1478,77378373754332164943773841),(1479,140754200363233),(1480,616566683636723464728281989286),(1481,136904768757913),(1482,77380661164105355031191705),(1483,175926222913565),(1484,77380661164111952100982929),(1485,1477242804882251784),(1486,14093884496544566927454),(1487,30830043577577798159613956),(1489,17181909217),(1490,16711950529),(1491,136905372795105),(1492,188023400767507),(1493,139650863194285),(1494,1044962122512515238),(1495,1121523316177813670),(1496,10201784453),(1497,208914457518133),(1498,68623951143336044415591916655998500930),(1500,869298643609600157),(1501,77378373745326065200660625),(1503,6493974569610130817105),(1504,3984951637364395507720),(1505,1878060425020145700),(1506,9187505484883266052228),(1507,127558718234757),(1509,463909248217432089),(1510,972869339471618183),(1511,4685981958111746293798),(1512,77077913376038258994585776),(1513,25636626487),(1515,77378373722804218773110941),(1518,1711434936194211900),(1519,124826276807624027244011524),(1521,13134568224771730079753),(1523,136904701681880),(1524,1121528813870391512),(1525,2150098842696874529921138170052612),(1526,72846082535909922618753184),(1527,1044962122310926407),(1530,1148524020133937318),(1531,972892981387763865),(1532,4685981960859921547312),(1534,124807187701924),(1535,1896077570093490184),(1536,124806717800596),(1537,9445881521095975510191),(1538,69825162870839),(1539,8597155631329501946004),(1540,1878051626175340580),(1541,1040432131183132807),(1542,1130533264211607716),(1543,196819964190758),(1544,8707908163813708087502),(1545,105565801275548),(1547,131403921899695),(1548,116010624778388),(1549,1612349146651205670),(1550,12215050373),(1551,120960776052883),(1552,465523892308116344900812405517209194315820),(1553,1441221704109490224),(1554,100617260679231),(1555,9445602261084432236694),(1556,869296994543485073),(1557,196819494412326),(1559,9371959419221404950654),(1560,72241878051680065372356742),(1561,136904298922177),(1562,2398355985746165415956),(1563,4685981958111276548134),(1564,1153061708312854707),(1565,6937351639313526013230057001508883),(1566,1544778657351016455),(1567,972892978501722245),(1568,70126147164342885991891080),(1569,2251609936497299083896645445173292),(1570,69823350931504),(1571,25636626497),(1572,819740898450972726),(1573,77380661380303427321823394),(1574,1035913683047817277),(1575,93701196901639459355156502),(1576,25636626494),(1577,252559717614778690169397624836),(1579,124831036756731552424574998),(1580,572010485298987070),(1581,32039965665502442018947101),(1582,8818548026581495365654),(1583,68628332559757983886442310105427001350),(1584,990910679371653277),(1585,990910679371653253),(1586,9187509969790390550692),(1587,13208440776058035019846),(1588,981897982156210240),(1590,77077913376038260135559344),(1592,1603343596663906372),(1593,25502244924),(1594,1711437684973281340),(1595,1148550411634614491),(1596,208913383784507),(1597,208913383776285),(1598,115465993148859566883962927),(1599,11252991316006586122306),(1600,1396146124343336982),(1601,14020966698481915232301),(1602,9408960995957830770838),(1603,123709756448921),(1605,756683909819277361),(1606,9408961000907780808911),(1607,15238334719805694197814),(1609,1747451633954234372),(1610,1878060425019949116),(1611,572010483352526873),(1612,108312969494662),(1613,792313664997628419433094979632),(1614,1031448024223162516),(1616,572013784102199318),(1617,8781695141205171814550),(1618,136349911359549),(1619,508962289740382268),(1620,2398355985746165399560),(1621,9408924967160811716770),(1622,360325355262885896),(1623,1878056576125116461),(1624,1477236207812550661),(1626,235846922059784),(1628,1026939476390346884),(1629,196819964190818),(1631,631422266376505428678762954924),(1632,69825498677308),(1634,1130534363924848806),(1635,9408961006405741690977),(1636,2941239),(1637,1657386792057962544),(1638,262463238002884740209696759812),(1639,193520556818461),(1640,32040297616812779986280454),(1641,990907379897245849),(1642,138000857333908),(1644,99515802632220),(1645,869294244891959444),(1646,2398355985748178911254),(1647,572019279445590033),(1648,628946386297930151885222052014),(1649,77380661420845722727334094),(1650,4686022494356415168604),(1651,66498484090639526938181777),(1652,815249400767201437),(1655,153933305790471),(1656,195719848542285),(1657,3468280650071422443539),(1658,130307430326404),(1659,68009752068149049088393352),(1660,9408879933364500742215),(1661,508963389252026435),(1662,23623114831),(1663,572019281861771319),(1664,29139474259987),(1665,9408961004756541432034),(1666,1711434935858372661),(1668,119859250946199),(1669,549498534677430301),(1670,193520556818449),(1671,227057674805313),(1672,311994441502579288907440308268),(1673,4685981960860659843152),(1674,9408911458013143376062),(1675,140204444491992),(1676,9408924972108614082722),(1678,140204444418241),(1679,92368641204305),(1681,436900847076130838),(1682,7969817696441138839687),(1683,188024743510038),(1684,463924094242095186),(1686,69825498357789),(1687,436900847076139068),(1688,7969808679346279424133),(1689,227056064118866),(1690,62129319976982),(1691,1612350795918622799),(1693,1080995317645164711),(1694,995411522635939862),(1695,1049447026616762533),(1696,180326148710470),(1697,972865490711117959),(1698,436900847075950614),(1699,8892402629996791210129),(1700,8412530547011919970436),(1701,196819964190821),(1702,8892375604550803300525),(1704,1324087980348203017),(1705,3984789487985929674774),(1706,140204444623077),(1708,99517077823622),(1710,188023401332758),(1711,188022796787731),(1712,8486358058452854882472),(1713,1121527164602982497),(1715,218276010115076),(1716,4058747620860099084310),(1717,77378373745327714468077713),(1719,423368604092932116),(1720,227055661228087),(1721,1860118046267359326),(1722,1657386792662171727),(1723,9408965514402811355326),(1724,1477242804748099601),(1725,1153061699789250623),(1726,235304011939902),(1727,69826572312584),(1728,1477242804882317329),(1729,1603340847884836900),(1730,436900847076204566),(1731,6510305302),(1732,62128917159996),(1733,508944142966112273),(1734,628942455813060655077682364470),(1735,1126026915805282482),(1736,1387141674270367764),(1737,1955580071587468197908),(1738,1261038135790510105),(1740,72845344589573134576918664),(1741,23623114844),(1742,633902377437149884405962490016),(1743,100616455241875),(1745,53332488634423),(1747,193522570109008),(1748,4686022494354267406391),(1749,9445881521099398504670),(1750,9445881514501254799550),(1751,631425288912419899384035377314),(1753,77380144655278989489971345),(1754,3578983631412573446166),(1755,1396149973036736537),(1756,1544801748974714930),(1757,77077323035185856701276317),(1758,140204444549313),(1759,233650919079944),(1760,175926223028277),(1761,72845455346594921403482248),(1762,1153058409308528856),(1763,1396185707164639257),(1764,8855419053362740609158),(1765,208913585365052),(1766,572019281861550140),(1767,140204444549345),(1770,8523358268),(1771,9408970018003512787175),(1773,153933305790481),(1774,77380144857964063808102545),(1775,1720444883153985591),(1776,9187518980837935972488),(1777,1720444884228038750),(1778,32038674285319895036256262),(1779,3468267139274218094614),(1780,175926223028253),(1781,120960775856275),(1782,1711437684973281372),(1783,8302007694811383079048),(1784,1153061706366836926),(1785,77379554490087314971697305),(1786,58337681351883070110957725),(1787,11437553318590417354774),(1788,4685909879623900373014),(1789,131957301805245),(1790,136904701575337),(1791,2695489),(1793,188574767890526),(1794,15680241429891399680048),(1796,4685968444013859700798),(1797,977389433182896292),(1798,17181909145),(1800,140204444623001),(1801,1148524020133838998),(1802,136905372786841),(1803,99517749035161),(1804,360326454774513681),(1805,70126220757660547287163015),(1806,188023401234454),(1808,140204444623080),(1810,1603343596529541197),(1811,1144046262788145329),(1812,1396277519539691539),(1813,7010587004604886327390),(1814,9408924972660920205478),(1815,136904567357609),(1816,13577312588992816218159),(1817,108209708004949294739537926),(1819,100617461989533),(1820,981897982155882520),(1821,1860038327311720473),(1822,131957436235919),(1823,115465033918153986870272025),(1825,140204444623017),(1826,463926293264908310),(1828,113262516625542),(1829,9445746381771072995481),(1830,210015244632161),(1831,136905372795073),(1832,269902968640626434001976442908),(1833,262470492037476332790507159556),(1837,262470492037476332790977019913),(1838,1044931881915957381),(1839,9482775003198496850098),(1841,131951059804241),(1842,6247229765882061438279230744051718),(1843,53332488634393),(1844,14610298741271156064322),(1845,209464549187676),(1847,4169459612148075888700),(1848,1787965339640979460),(1849,188025011847193),(1850,1062977070778040357),(1851,140754200338601),(1852,262470492037476332793393225774),(1854,1148550411634647206),(1855,1071984270166999175),(1856,972861642218995845),(1857,972865490711109768),(1858,972865490711019653),(1859,1720444884228038718),(1860,34156176199688194714189870),(1861,196819964190771),(1862,9408965514403885097150),(1863,1013416029299212421),(1864,720662262310944904),(1865,180326819823684),(1866,1711434935388569645),(1868,188022797033491),(1869,4685909882373350547478),(1870,9445746397715199426717),(1871,7748515315999771992157),(1872,1441187619047645232),(1874,47153641555681391724101660),(1876,1860056472005361726),(1877,1445725306287276094),(1878,1044962122311188519),(1880,10939998260),(1881,188574432329788),(1882,279808000370424893023302664236),(1883,14093884496544365289527),(1884,13577312604387119996945),(1885,54500498012690629584539541415739326468),(1887,1711434935388610605),(1888,208914457567291),(1889,1144014922813980820),(1890,1783483730917580844),(1892,9445881521098123124919),(1893,70126147164347284642439316),(1894,11806335077677747380245),(1895,8302007703607811670161),(1896,140204444229785),(1897,945889557857544497983025111062),(1898,1035947774888738918),(1899,1157565304919687264),(1900,130869245464507622292094995),(1901,1143993478645227529),(1902,9408708777335999340706),(1903,77380661164111952570761376),(1905,119860593524904),(1906,1085469776657326242),(1907,1711427238203236405),(1909,71946493676246669305866396131615981574),(1910,67132261031769992436841700808414363654),(1911,92369446248509),(1913,188021991727111),(1915,1603338098971279396),(1916,1153061707239112815),(1918,1040457421158785193),(1919,423374102657736729),(1920,1031427681043259561),(1922,981897982155915292),(1923,1896106160080855138),(1926,14611262516537202278444),(1927,869299743725289634),(1929,8892371075658583130262),(1930,1387144423049437204),(1935,8892344059559316570269),(1938,10884056434532395089986),(1939,136905372475545),(1940,10883889788148015767558),(1941,9187519004477435986054),(1942,76775645027646455489609894),(1944,16644833375),(1945,194070715285542),(1948,140754200354985),(1949,8892375605650314879142),(1950,1117016417277452433),(1951,1116984526607818884),(1952,136349105725449),(1953,7121298999746992775313),(1954,1121528813937500376),(1955,9408961000907847622825),(1956,6678505071188846551193),(1958,8486321998865147633718),(1960,4169419078103302979652),(1961,846776247426293908),(1962,815247201408360596),(1964,9482747976646218530880),(1965,13208377720165357772847),(1966,75264192600716637436690569),(1967,29058342920),(1968,15089733919008555704326),(1969,508945242477723665),(1970,1121528813467279513),(1971,1148554259522642124),(1972,815249950523097250),(1973,9187559496739021783136),(1974,596757225156504618829234905250),(1976,76775977064509790529798294),(1977,1612358493171146853),(1979,262470492037476332790977060868),(1980,1148549312122773638),(1981,3468258130973773971476),(1983,1035951068121276512),(1984,1711498158716493877),(1985,1878091761571389541),(1988,1035927981732978822),(1990,56631359045670),(1991,91816133926992),(1992,8523751527),(1995,4685909894467978494007),(1996,4169256927621164466193),(1998,1121524411662205030),(2003,32040334654432609967423492),(2006,1481746407194722384),(2009,1477234008789229576),(2011,2576145826151573220057150113767430),(2012,18790686740),(2013,21103786620225480697445307646606786604),(2014,2213857015963387609108),(2017,2213847999418284015624),(2018,7748727289708029807475261425639446),(2020,2150158270771006118239079124811820),(2023,1265563176498815001),(2026,1585336895406874641),(2027,8302016732800721682577),(2036,15089945617330784911409),(2037,1144014372185055295),(2048,8117414157133615865989),(2049,125358352932996),(2051,124830114095222515898761238),(2052,124830151204862002941321241),(2053,1400689311288639550),(2054,292766964819337241),(2055,14610330271414336610353),(2056,139652943732942),(2057,125908712800453),(2059,124830483246286120871256161),(2062,6308438023),(2063,1153061159295574142),(2066,188022797328406),(2067,188025011920918),(2069,1080956279209861169),(2070,1008890439170834528),(2071,120960977666244),(2072,270246217769000985),(2073,116011228913830),(2074,139650796011693),(2076,2398315440155648008200),(2077,228700096479240),(2078,9371815281490656215056),(2079,270246217768968212),(2080,188030649163798),(2083,1022615853111018776672552345622),(2084,126458870366279),(2085,423374102791921684),(2087,1612350795918647375),(2088,193520556679197),(2089,53332488495159),(2090,463021614547717266309927780396),(2091,122113314206249757130063927),(2093,1062975420302393508),(2094,123314344747334449559617602),(2096,3568500366793346693032449944603238202729480198),(2097,6652892823512800986274956222971970),(2099,8032705816200787119276511040028681),(2101,1044961022799651021),(2103,1143996227424518168),(2105,15237506057472647356471),(2106,89168609670513698986409990),(2107,46525129951315658936051423037645537286),(2109,6530440169055987089428),(2110,8855473088856519876672),(2112,106691504051659259825561609),(2113,255045270354460627693520470041),(2114,31133455853808297070477337),(2116,4685909882373350547481),(2120,1117019159948828766),(2122,1878034033653751828),(2123,30240126771225),(2124,6247261965319256811479373325680646),(2125,153933305790469),(2126,56628540022791),(2127,1012731970867714610003559235590),(2128,69219305189674169667272909),(2129,118761014583444),(2131,123314344747336098625716290),(2132,815249399357120573),(2134,1121528813870391449),(2135,23019380801),(2138,4538408008819061309486),(2139,61146779985817524438604509915531132972),(2140,77379554359468629844836509),(2144,7121258459653295325332),(2148,304567405914248757810381144108)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722759 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x42445c8bb11a91 0x33a453d43c585c2 0xfec1128e5d1156 0x20e443a84e5058a) (w 0x20a46868ccf1516 0x405c29789810f8e 0x3dc41bf8321021e 0x1b5c2e6806301aa)) (q (w 0x231c0c780331132 0xc01883a30dca 0x63e019830301ab 0x38dc67481d30709) (w 0x1b940198063078a 0xc1708acf0746 0xc2190c0310b9a 0x302c66c43c59c2a))) (q (q (w 0x50a206c2e11172 0x140c33983ed153a 0x2a2c6af84e111c6 0x202c41788290e62) (w 0x43c2f38d870f4e 0x3afc1e18987081a 0x21f444089a9045e 0x14bc2d2884910ee)) (q (w 0xf14190889b0d2e 0x14bc34b818f009e 0xc019864100c6 0x35401883a30dca) (w 0x18e51f87a88067 0xb1402d8bb1010d 0x1441128de11e26 0x8041e285cd12b2)))) (q (q (q (w 0xe8c36b803311b6 0x1a4a001c0030062 0x173472740318dce 0x3567cc88468067) (w 0x236a0c7c1fd1e75 0x9b4307422f9bfa 0xb9407b830c8643 0xf0e19a89288747)) (q (w 0x1dc21e2c4cf045d 0x103614c82c51db6 0x89403781ed1145 0xd742068461845a) (w 0x48448e82d70de2 0xdc031446990d2 0x8b41308b22806f 0xb8c17280370452))) (q (q (w 0x13c600830b061e 0x1bfc028800308d2 0x236c2e8868d0ba2 0x306426a4037878a) (w 0x149c812406389da 0xdc274822e878b 0x1e481e822c806f 0xfa4656447b80de)) (q (w 0x3ce43738949093e 0xdc434847b12de 0x122e2e886ff00a2 0x13160fe82ad0449) (w 0x1bfc43481210915 0x122e00188db0ba2 0xdc24586e5203d 0x261c4d08b30806f))))) (q (q (q (q (w 0x42466d448b8bea 0x27422acc04f0997 0x3b9423045738ede 0x892230c2d505c6) (w 0x3dc3d4840d0406 0xc1c18587b30696 0x13c37888c108c2 0x1a2402883b308d2)) (q (w 0x21a409084e9203e 0x236c001822f09da 0x524288897a881b 0x3aea230c4cb1112) (w 0x26644ca879d1876 0x32b4393872d07d6 0x23dc2f38d870292 0x3cc234c1210622))) (q (q (w 0x25a42d28461009e 0x21a423d80030242 0x127c46d868909da 0x17d411784e91292) (w 0x103448e86e512de 0xdc51c8955203e 0x30047a3403780a2 0x239a117c1091eaa)) (q (w 0x167451c83f11bf6 0xfa47a8440d8b0e 0x5442c0863107f6 0x21d40848f551e8e) (w 0x36f448c85050a22 0x1b52230c88f0ba2 0xdfc29286111bae 0x1ff46db85550c8e)))) (q (q (q (w 0x11ee00187730f92 0x166e3fe88e50ff5 0x16ca2f0c5e11441 0x13243a681451336) (w 0xb5c18888f70eae 0x183e03981210bce 0x14341f5848b08f5 0x17d407984690c1e)) (q (w 0x361c24f85d10b4a 0x317a079c0030242 0x1f4c3e38731132a 0x11ee090831111ee) (w 0x246436b86271bb9 0x15742e8848d093e 0x20e4298901d08f6 0x11ee01b80030b4a))) (q (q (w 0x7b402385871e55 0x3cc18c85b31222 0xc09085a505ae 0x76c48840f3922a) (w 0x3cc0278461045e 0x4dc288874f10ea 0x157c2928cc71232 0x1cc44cc87d30aba)) (q (w 0x11ec6ed84a10e4e 0xc090831111ee 0x8da079c915006e 0x1c211bc01105ea) (w 0xefc127875b026e 0x27dc3c182f718e6 0x266452089a10e5e 0x39406e87730ef2)))))) (q (q (q (q (q (w 0x229c35642f586ba 0x177c3ad8d0508c3 0x14b44d0899518e6 0x26343948727049e) (w 0x15c0a485950ee2 0xbd418c8b9f009a 0xd7410983870702 0xb5c090831111ee)) (q (w 0xc07980e501ba 0x35c4393404d8b4a 0x84e0018121028a 0xaaa026c0f3009a) (w 0xa943af81370942 0xc4447b871b0eb6 0xe041c387310fa6 0x4de397878b0772))) (q (q (w 0x2534152c1db0819 0x4dc2f4896117ba 0x26846fe85d10006 0x1a0c7a341378e52) (w 0xbd60848f550612 0x1cbc4d0878b1905 0x4142206c3610e52 0x1e9c30086b11346)) (q (w 0x36c20681490a06 0x299c1b082310a22 0x361c18888f70bce 0xb72118c0030242) (w 0xe2400142dd8702 0x14441b1871688f7 0xc18888f714ce 0x1a0c184447b88f6)))) (q (q (q (w 0x1c22cacf471826 0xc4447b83bf026e 0x2584001812105ba 0x1bf4833814880e3) (w 0x7bc4ca872b13ee 0x1c43c187870f16 0x23dc1b180e101b6 0x258400181210622)) (q (w 0x84c118847b14ce 0x223c001831111ee 0x35c45b74071809e 0x3cc0268070826f) (w 0x174401b8dbd006e 0x223c37f8864809b 0x100c27240718ba2 0x1a6432f40f3825e))) (q (q (w 0x4dc001412f8a0e 0x84e24f817110aa 0x19042a886f10d19 0x6ec41742318ba2) (w 0x167430881c70d6e 0x17d442e85871ac6 0xc16b86970be6 0xe7414141bb8a5e)) (q (w 0x14bc00181bb08f7 0xdc30c86468377 0x4b418e463d893e 0x24a430d864d04e6) (w 0x20ac3bd88010c7a 0x14341ce8981105e 0xc4447b89a50a0e 0x1a5c29788610006))))) (q (q (q (q (w 0x1f1a31ec49f006e 0x21742aa8d631ae6 0xd5431e85f50d4e 0xc16b81bb06ce) (w 0x127c01b86970a5e 0x1adc45a882c8377 0x1a9c42e8d630c22 0x18f634b852f0bea)) (q (w 0x287a326c1db11cd 0x7f43d88683147e 0x3d544bf83090486 0x269428888490212) (w 0x8c40dd804f1466 0x17441a5863d093e 0x18f601b86970a5e 0x219429785f508f5))) (q (q (w 0x3ce40b886e5006e 0x37f4274885b0006 0x216c109823088f7 0x11ec118cdfd09d2) (w 0x226c1c788488cb3 0x1b5c01b852f0d2e 0x11ec42a865910ca 0x216c79c884d0b16)) (q (w 0x37ea1c7cdfd09d2 0x19341f8859d0ca6 0x161c6b18efd03b6 0x3ce42e8838f10ba) (w 0xe3e6fe84e910b6 0x216c2e882130375 0x22a0ddcdfd09d2 0x1e3477583b704e6)))) (q (q (q (w 0x37e44178053024e 0x21541c58ddf0162 0x219403886e5006e 0xe3c02782d70376) (w 0x3ce46fe84e910b6 0xc18888f70b4a 0xd74091405390c2 0x22e24f813680e3)) (q (w 0x17441ae86ff00a5 0x7f43418f3a8163 0x21240848f550612 0x8c41a5836310ca) (w 0x2c402786ff00a6 0x18ea058c3b30ba2 0x18f44324127963a 0x1b9c36d86e510b6))) (q (q (w 0x1bfc79c805310aa 0x2334029c5d10162 0x25145888c328163 0x14c49d884e8377) (w 0x213a109c053119a 0x18cc6d6423180a6 0xc1c488c684e7 0x2a0a1c7c21300a6)) (q (w 0x42b446b425784ae 0xede02982310162 0xb3c5c9839f0d1d 0x2c427780530426) (w 0x17d457a439f8462 0x233c1ae869708f7 0x13bc5f3839f009e 0x8c41c780b1076e))))))) (q (q (q (q (q (q (w 0x77c01b438f80a6 0x231c11880b1071e 0x231a058c0530426 0xe74553421380a6) (w 0x3b745c6438f8a6e 0x3b44109439f9732 0xdc46a80028427 0x632109c213076f)) (q (w 0x213a0c6c5f1085e 0x28a2109c0530426 0x16340a045f1897e 0x16364d085f5192a) (w 0x18ee31a8f691cbd 0x7a62768d3103d1 0xd741c4812d19b9 0x22c109463d85ae))) (q (q (w 0x7a2329c0030162 0x12844428843033a 0x13c1c4813715b2 0x84c05880530c7a) (w 0x14e32980030462 0x14e0298e150461 0x2c61c5902b142d 0x4de48c8cff1221)) (q (w 0x1eea0f4c0110879 0x84e487887b06c6 0x1e943df908912b1 0xafa118c3fb07c6) (w 0x415c46b43e38716 0x4024387443d91a6 0x196682988c68ca7 0x306232fcdfd0f25)))) (q (q (q (w 0xfe631810b007e 0x235a32fcc1f0cbe 0x158646388cf0ac2 0x235c437849f1711) (w 0xdc34b852f164a 0x37f42b083b31a3a 0x35222b0c5c90b9a 0x2332349ccb90d0a)) (q (w 0x1a4c0848dfd0ac2 0x197c0058dfd0d1e 0x18446d445618b92 0x15862b086908cbf) (w 0x200c09080b1118d 0x1e346f4886e8163 0x1a8e506838b105e 0x233c7f5847b11ad))) (q (q (w 0x3bbc463447b918e 0x42423dc47b0d4b 0x1b9c34b803f0d26 0x2f9c68b868f006e) (w 0xc188856117d2 0x11ea2b0c04f1bfa 0x2fa46fe80030622 0x1b6401b86970a3a)) (q (w 0x363c12184fe8d27 0x1eac61882e5041a 0x17242c380030622 0xc16580b0841b) (w 0x17242c38a3f00a6 0x1dec4178bd28163 0x3b2c16a81190632 0x8245c881ed0162))))) (q (q (q (q (w 0x131c2689013041a 0x161c2e4845f154a 0x1b642b580370d26 0x2fa46fe80530006) (w 0x2c628e851b0a2e 0x83601b869708f5 0x371400183110c66 0x4de35181368597)) (q (w 0x371400183110419 0x19ec10483ac88bf 0x21e413986cd068a 0xb2c001831108be) (w 0xd1653f88c68413 0xd121d6c0eb0e4d 0x19fc34a830d0696 0x9cc3668b5106fe))) (q (q (w 0x37f4165868b191a 0x37142a687ab0216 0xc188820d17d2 0x8366e28be91bfa) (w 0x14942a38137006d 0x14140018209041a 0x147428d8be91bfa 0x372209bc0b11b8a)) (q (w 0x153409b8209802e 0x145c5f480b11b8a 0x2334058cc330a36 0x39ac6f641379bfa) (w 0xdc09b88cf11ae 0x37f40198d1d17ce 0x84c00141378a0a 0xc32c88cc841b)))) (q (q (q (w 0x2c409b8dfd0a0a 0x4de09083e28163 0x2c602780b10ac1 0x61a104c01b0411) (w 0x18647044187834a 0xb2e08c81488427 0xdfc1c580cb006d 0x81c05840cb8006)) (q (w 0x3db419d8e0a840f 0x237c3268efd03b6 0x7bc84f433b8b0e 0x21ec28984290772) (w 0x23dc1a58379041a 0x2504452804f0622 0x14e429e838b0242 0xc029890f11da))) (q (q (w 0x197a0f7c0b109d2 0x1efc43d8e7f06c6 0x28cc7a9810b0212 0xc487818f03de) (w 0x173444780370d2e 0x63e02780b109d2 0x42443d83631869 0xc84332420d81b2)) (q (w 0x18ac2c2842b08f2 0xc240f788ab0562 0xcec0c78683041a 0x81c44780370716) (w 0x48448788a5009e 0x25142e6800300a6 0x11820c7c0b109d2 0x38ec4d08af507fa)))))) (q (q (q (q (q (w 0x1e1484f867101d6 0x41dc8cdd0f06 0x48418888f706c6 0x1bc0a0903a8003) (w 0x894115893d038e 0x7be2e88053175e 0x19c41858bdd0815 0x26844cc831905aa)) (q (w 0x24f2103c7290e4e 0x76c3c2820d8282 0x1cc1169061038e 0x7b4103814900de) (w 0x13c18888f703de 0x63c00181211282 0x243c1b180530ba2 0x21ea0f7c0b109d2))) (q (q (w 0x81e1a5836305ea 0x1f742ef881d17b9 0x17d40a085910f6a 0x54449e858107f6) (w 0x3d540e381db1e8e 0xc0298121045e 0x174434686f1040e 0x13a4487818f0c82)) (q (w 0x41820a8c04f0162 0x23dc3c2872919de 0x76c106422f8622 0x16dc0f7420d838e) (w 0x340c31d803b04c2 0x8bc1068c011832 0x16540008f53070e 0x2504452815110f6)))) (q (q (q (w 0x1acc00180530242 0x174434686f1040e 0x13a4487818f0c82 0x240a000c04f0162) (w 0x3e643d5883d20f6 0x406c810b01ee 0x174434686f1040e 0x13a4090890f009e)) (q (w 0x190400180530162 0x2c427488cd031e 0x13940fe8bee8003 0x20a44668a8b1eaa) (w 0x36f401b854117a6 0x1a0c00180530242 0x408483750612 0x1744466403b809e))) (q (q (w 0x206a01dc03b02a3 0xa94058418f9e0e 0x1eaa0f7c04f0066 0x3cb408580f70406) (w 0x2ff4103c0d32182 0x83606984c51666 0xdac289850b0d71 0x11cc40e8bdd1bda)) (q (w 0x16443eb87dd138e 0x81c1258581065e 0x1a5c069831111ee 0x316c6f642078bea) (w 0x3d72152c69717ba 0x206c3ed85910b02 0x130c0378d7f054a 0x90c13881fd055a))))) (q (q (q (q (w 0x8340e381d3040e 0x23340f7893d0bea 0x21ec0a88dbd006e 0xc18888f70076) (w 0x401989451282 0x13a40584001809e 0x28fc26140018002 0x1eac12182ad0d06)) (q (w 0x42451890c10612 0x8340ec80d306ea 0xee01985d102e2 0x16042c890090fad) (w 0x17d41338611016e 0x40018053093e 0x33941cd89dc816f 0x361c2f389a9057e))) (q (q (w 0x2dc4b088850a22 0xc4447b85a50d2e 0x14bc01d80030242 0x5c410681c7009a) (w 0xcc00080530ba2 0x3a244d240b7809e 0x179c15f839b072a 0x21f424f85111b0e)) (q (w 0x14bc34b80b712a2 0x174402681ef0076 0x13c019831111ee 0x402980030242) (w 0x2de46a80368077 0xf6a0a8c0031b7a 0x426c0fb88cf0a62 0x1cc44c389951002)))) (q (q (q (w 0x1f4c3e487c70f9a 0x48401988d715c6 0x14c0a885c90006 0x2e040f7c03b0002) (w 0xc5a0fbc03b0002 0x2aaa103c37f169e 0xf3412f81ef1a7e 0x1a146b58b49040e)) (q (w 0x132c1848afd05aa 0x1a240fb83750212 0x48401d81510b92 0x14c001803301a6) (w 0x231a019c0b1009e 0xee18888f714ce 0x14c00181730066 0x1a644d241518002))) (q (q (w 0xe120f7c5270a0e 0x1acc11c86f10676 0x1a340268f55159e 0x14c08480330ba2) (w 0x13c05880010aa2 0x42402740b182a2 0x7de0a087c882a3 0xda0f4c01703d1)) (q (w 0x2b9471d86270a5e 0x173400080530006 0x23dc24d88d6840f 0x1e2c46988c70622) (w 0x83639887d30e5e 0x83410386d70195 0x38fc28180370292 0x26644ca89c71c52)))))))) (q (q (q (q (q (q (q (w 0x418888f70b4a 0x231c00180530242 0x1d2c058886f0066 0x52406d85028197) (w 0x1e9c0658727135e 0x14c090831111ee 0x2c443788d30006 0x149c2848d848197)) (q (w 0x331c352843c840f 0x41d42d989c10a4a 0x52406d807316c2 0x1dec3988995135e) (w 0x1f4c3e380370f1a 0x32c2879051026e 0x231c43785e7040e 0xc4447b85a50242))) (q (q (w 0x14c01980b10006 0x144443a40cb8002 0x5242ae84131d36 0x14bc32987270f8e) (w 0x223c01b81212012 0x14c01980b10006 0x2c606585d10002 0xcc00085510de1)) (q (w 0x2c406585d10d1a 0xcc359804c8067 0x600080530196 0x28ec1258635006d) (w 0xce3088003065e 0x1dc51a8b3d13b5 0x26f46d340b181ca 0x127c08c8537073a)))) (q (q (q (w 0x4de2a082cc8197 0x140a106c619145d 0x3b7a12fc14901ba 0x1da46c842a58db6) (w 0x15c53542bf8d56 0x1cc0a48b790e4e 0x9e43ac411d823a 0x12745d986470ca2)) (q (w 0x1ddc52089a11002 0x522166c5f50ee6 0x183c23442f58a06 0x4846c382d70162) (w 0x234c133804c8643 0x1f22133c0530bca 0x14341f58ae30916 0x169413383208677))) (q (q (w 0x127c2fa80010006 0x2da133c0530676 0x245444081a7054a 0x41a5835d06d2) (w 0x7d45cf42a58006 0x3743bd87310632 0xa9463982bf1042 0x17a411a894111a6)) (q (w 0xb5c18888f70b4a 0x14c00080030242 0xb3420a8c9483eb 0x1c0c3a485b30ee6) (w 0x5240a280731512 0x2c42fa831111ee 0x1a64237423585ae 0x12745ee83eb0cde))))) (q (q (q (q (w 0x1c9c52089a1192a 0x17d418888f70e52 0x51406e82348643 0x334211ac1210642) (w 0x1c9c4cc831904f6 0x1406e899d028a 0x1244093400585ae 0x3bcc08e85df1c4a)) (q (w 0x9ec57f8b9f0806 0x26546db831907b6 0x1c9c4c389a11332 0x48418888f70e52) (w 0x47616b80b10bea 0x1dcc166898717c5 0x2a2438187490b66 0x5240a2807305e6))) (q (q (w 0xd9c1aa8005023a 0x2c413381f5046a 0xb5c18888f70b4a 0x34c00180530242) (w 0x162fa80010c82 0x63208ec38b19b9 0x8e45d78f2d0906 0x2c0f3823d051a)) (q (w 0x30c4009800105da 0xc18885870b92 0x402429789e8824f 0x14c00185d1009a) (w 0x2b8c28684c8831b 0x1cbc4fb8149028a 0x49c0f683190ef2 0x63446788d31ac6)))) (q (q (q (w 0xc4447b849f1b0e 0xc090800105ae 0x49e02980050c82 0x1c720c6c20b119d) (w 0x271c6c8803306ce 0x51439487271482 0x16cc62087491512 0x3cac2df8047147e)) (q (w 0x36dc18c81ed04f6 0xb5c18888f70b4a 0xc02981210002 0x2e420f3c5870ba2) (w 0x3cb40b8890f09d2 0x1d54314827106ba 0xfec01985df163a 0xb5c5d785bf1882))) (q (q (w 0x268452085d10b0e 0x1dec4178ac50ee6 0x51406e86fd00de 0xc4447b814900e6) (w 0x79c3bc872f2136 0x34c0028127031a 0xc09080010c82 0x147443a403380a6)) (q (w 0x82e274803109aa 0x243c0b88137006d 0x41ae80530006 0x82c26087aa826f) (w 0x41ae813713e6 0x9340e388ee826f 0x80c09b8e651436 0x1cc06c80dd0066)))))) (q (q (q (q (q (w 0x1cbc4e88149028a 0x79c3b987791482 0x48416b831111ee 0x14c32080d30006) (w 0x14093818d0ba2 0xafa019c5870002 0x25040fa82a501ca 0x400185e30bd2)) (q (w 0x47401b413780a6 0x13a401889e71222 0x14c090800105ae 0x2da018c5d10006) (w 0xda4488887d06de 0xcc49e803106ba 0xc093818d026e 0x14000864101a6))) (q (q (w 0xe1ae900c8003 0x822002c369057d 0x61c2bc821d0a8a 0x1607180048063) (w 0x42e685d111ad 0x1acc02688d68067 0x223c0008053076e 0x223c1db4037876e)) (q (w 0x1346e78944809b 0xedc0008033006e 0x378c4e48c748003 0xde34b8af68067) (w 0x40ba026c2a71845 0x14746f540538a2e 0x21ac5248e86816f 0x101c7db411d8722)))) (q (q (q (w 0x4de1c08774824f 0x3eca0b8d0af1325 0x188a0c3c8331692 0x36c28184670fe6) (w 0x262c4c6886f0a92 0x3a341e9869f0346 0x149435986e51192 0x446886410802)) (q (w 0x9345f5418d8c22 0xdfc1d08113062e 0x13a44668187031a 0x1dec3ce8cb11a3a) (w 0x7c427287bd0f72 0x39142008d69213a 0x233c2c188d31192 0x195c00088d10ba6))) (q (q (w 0x3a32089c525111a 0x233471580610cfe 0x44c4628ba5074a 0x190400088d10a4a) (w 0x38aa030c5d3119e 0x1b4c74685250cfe 0x15cc4374113874a 0xb845dc87ed009e)) (q (w 0x1c8c3178cbb05aa 0x23442c181130c22 0x1b9400083a5056a 0xdd40274113911a) (w 0x3a340578af0830f 0x2ee4655862f052e 0xdfc0f68db306ee 0x1b9416b8db70632))))) (q (q (q (q (w 0x13a057c2c70242 0x68c057818d873e 0x1dec3988ddb1066 0x1b9444689d50f7a) (w 0x48400088d10802 0x20446b440af919a 0x14c40ca8cf10332 0x3ac53e87d70e76)) (q (w 0x9341b983cd06fe 0x233c65581f10b06 0x174c32b80611796 0x223446988c90d1a) (w 0x234420081210dca 0x36d402740618002 0x2334057886f00c2 0x48400088d10802))) (q (q (w 0x2be3728ba280c3 0x44c467406180c2 0x18603088c50172 0x1b940308e0d109d) (w 0x44e19f82ea80c3 0x23c2ff83571081 0x17bc4d38ae71352 0x1a5c46483490802)) (q (w 0x2344288806111b6 0x2e446741958002 0x2e643788cd032a 0x213c0d18b49131d) (w 0x23544628e0d15aa 0x4468888d0802 0x233403088db0dca 0x236a030c0af0172)))) (q (q (q (w 0xda47de40af9a2e 0xdfc55040b981c6 0x17d42fc8416832b 0x194430b82a883cf) (w 0x2a2c4ea41f58c8e 0x2334276884f0802 0x82e00088d1174a 0x235c5d281b71199)) (q (w 0x6de10587cb00c2 0x7860f08373060d 0x236a0dbc1b71a39 0x446881b7048a) (w 0x18446b8ba5119a 0x288c4d7884e80c3 0x18446c41b781b2 0x68c1638aac8417))) (q (q (w 0x99e74f804e846b 0x280a138cc811c61 0x3940a3428d85d2 0x9dc054429780ee) (w 0x1cc2818117028a 0x17c47eb40a980ee 0xa962008c8e84ef 0x22cc46c42b58e92)) (q (w 0xd740a842bf91b6 0x30d2163c8c70d4a 0x231c1c480d90232 0x288a166c20b058e) (w 0xee44278785212a 0x231c1c482c7059a 0x2342105c0d90416 0x235c37686130002))))))) (q (q (q (q (q (q (w 0x59438f42cd91b6 0xbae31c804e82cb 0x3ee2179c9731189 0x333a18bc7870e56) (w 0x103449487d30a5a 0xe040db82070e62 0x9d409c88c50242 0xc5c1dc83bf06fe)) (q (w 0x3564427886f0a22 0x3641638a230212 0x18446388d31192 0x18401d41b7809e) (w 0x21ac6aa88da8077 0xc245d8834b1a92 0xec46282e11172 0x333c2ae849f11ae))) (q (q (w 0x4f421f81b7009e 0x231201dc061118e 0x18408781211172 0x26546af85a8862f) (w 0xec3e987c70e62 0x6dc18b8d8711a6 0x4468804f087e 0x3584179403b8a62)) (q (w 0x136c2908b7d1826 0x2d0c85486911a7e 0x13b48518a551c2e 0x231c000803b109e) (w 0x10fc0db804f00c2 0x35846b888c48077 0x136c2908b7d1826 0x385c5a186911a7e)))) (q (q (q (w 0x213c27690a314aa 0x13c03088c70002 0xec3c1843f036e 0xc865d48e5a85e7) (w 0xc5c6c381490bce 0x1e1c4ca872b05e6 0x13c0db803b0f06 0x234421f88d31192)) (q (w 0x140c1a6403b8002 0x13942ef87a70d5a 0x10fc46988c90bce 0x36fa179cba90802) (w 0x28d47e1872d005a 0x1e9c59f850301ca 0x10fc46988c90852 0x123c1ee433b86ba))) (q (q (w 0xd74179833b12ee 0x2ea42008061118e 0x23a179c00111a2 0x140c51a433f8a0e) (w 0x10a43d38b3f068b 0x27dc67e87a705ea 0xbcc410881f0e62 0x10fc46988c91752)) (q (w 0x44688401067e 0x514264814885e7 0xd2408a833a8693 0x265439887c719fa) (w 0x100419f82f30f7a 0x234421f88d31192 0xbce03088c70002 0x45473480210df9))))) (q (q (q (q (w 0x52c6678a61023e 0x1ca43e48737028a 0x14440718b750592 0xb6413a8c208043) (w 0x141c6e083bf0cee 0x26543c582f906b2 0x1c9c3978a4116ea 0xf0a19dc35d0e52)) (q (w 0x9d4293852d04a6 0xefc6678a6102fa 0x1e143e487370772 0xd742888b750592) (w 0x235c70888da84a7 0xcfc2c18f510842 0xfa41f88401119e 0x21bc07e852109b6))) (q (q (w 0x10fc46988c904a6 0x184463800111a2 0xd26179884f09da 0x14c40ce8d1f1625) (w 0x10043908189018a 0x136c3c9845d008e 0x23440b98521046e 0x1304217842b0002)) (q (w 0x213c27680d908b2 0x1bf47348d28846f 0x26843e384dc869b 0x1ef43da89950f1a) (w 0xcfc4fa84e30a5a 0x37c1a684070096 0x12e411b886f0a22 0xd2406c802308b2)))) (q (q (q (w 0x18446388d31192 0x13b400088d1087e 0x2872011c2f3109e 0x12e03088c706ba) (w 0x3e9c34c85271135 0x144406f80e70096 0x231c00088d111a6 0x2ed43cb404b80c2)) (q (w 0x160c7a88421083a 0xfc420088cf067e 0x21bc29084db07d2 0x36422c84b90096) (w 0x18446388d31192 0x13b400088d1087e 0xd2401182f3109e 0x3ec02740238076))) (q (q (w 0x157c223817e8077 0x2dd416487c90e6e 0x21bc288825301bf 0x232451182c701fa) (w 0x36403088c711a6 0xdfc4be804e81cf 0x14c461a88c51ef6 0xb1c463811b0416)) (q (w 0x8207dc06101b2 0x6da010c51101be 0x840bf855f088e 0xb1c46988c90a22) (w 0x1ca439a806101b2 0x2dd2010c7310fa6 0x37e394833b0a1a 0x13c084802110dd)))))) (q (q (q (q (q (w 0x234446988c901be 0x36416388c70002 0x43c07d402180c2 0x213c06c8021028a) (w 0x2d0c625402181ce 0x1a42073c6d705c2 0xb9402740fb980e 0x14941ae89de8213)) (q (w 0xd2c27680fa836f 0x12e418b89df109e 0x234420089f50516 0x6dc07dc04f0002) (w 0x18446385050802 0x149400088d10042 0x1a442cc8d48836f 0xfc4ec84db0d0a))) (q (q (w 0xfe02784ed00c6 0x1cc439f80a91935 0x12843de87190f1a 0x263427284290f4e) (w 0x10042f3850d1626 0x213c18b8d8701f6 0x234c464804f007e 0x44688061118e)) (q (w 0x13247bd40638a4a 0x2632054c98f0236 0x52a105cf7b0992 0x143405442378676) (w 0x213c200833f13be 0x234446988c909da 0x231c1ae85250002 0x3e9c10540a980c2)))) (q (q (q (w 0x374072820b8a1a 0x46c6c38f7b1a46 0x446888d31192 0x184463835d0a4a) (w 0x1a6c2c184fc84a7 0xbdc1278929039e 0x1c943a380e905b6 0x3494462424f8852)) (q (w 0x7c01487931436 0x234446988c9049e 0x184463835d0002 0x3f2417c424f909e) (w 0x9d412782c986b2 0x1e343b783b9077e 0x144428687bd0f6a 0x23246c38d2309c2))) (q (q (w 0x184463835d11a6 0xefc13a82c8849f 0x34cc3b242c98772 0x234446988c90592) (w 0x149403088c70002 0x1e0a164c4d50972 0x12e400088d11a66 0x141c57342e589aa)) (q (w 0xb9416442f38d32 0x184463835d05e6 0x2ddc3ec42c98a4a 0xd7429282c90a1a) (w 0x34a2164c061118e 0xb9600088d10a1a 0x1e4c692812d1189 0x12c39280e9003e))))) (q (q (q (q (w 0xb2406282e50852 0x234c464824f05e6 0x184463835d0a4a 0x94c42784670d0a) (w 0x3b8c26a84b90982 0x18c05484d5097e 0x8e0108023036e 0x14c401f850501f5)) (q (w 0xa2c20383f48097 0x39c46b40638a62 0xd2c6ea831f11b6 0x299c46282e10612) (w 0x213c18b80630a22 0x2234464804f0096 0x184463800111a2 0x2324105404b8a62))) (q (q (w 0xbcc00088d111a6 0xd747bd80e501ba 0x399a031c061118e 0xd7408d80631a5e) (w 0x18e03088c70a62 0x446884011439 0x184463804b06ba 0x1b5c4b385dc8153)) (q (w 0x349470686ff0f26 0x48c34284c1118a 0x141428884d510de 0x18c42784ed0152) (w 0x12c1ae830311b6 0x8c0008061118e 0x40447440218042 0xd8c634402389d6)))) (q (q (q (w 0x74c027404b9e0a 0x2a6183804e80c7 0x13a062c30b009d 0xdb402740e78612) (w 0x3ee1b9804e81d3 0x13a081c103009d 0xc3c0274123861a 0x3be077804e836f)) (q (w 0x13a07bc0f7009d 0x42c02740ff81fe 0x74e0ec804e8217 0xdf20ecc2e1009d) (w 0xb8c027420b85da 0x94e1b8804e849f 0x7aa0edc1db009d 0xc1402741eb85da))) (q (q (w 0xb8658d804e8593 0x13a171c379009d 0x2fdc02742e592f2 0xbe65a1804e85ef) (w 0x13a182cb7d009d 0x3004027430797fa 0xc2e176880e8613 0x13a01ec03d009d)) (q (w 0x4e4027430d99d2 0xc3e70b804e8273 0x13a18bc707009d 0x1b4027433b9c6e) (w 0xd2625a804e80db 0x13a1a6cec3009d 0x3c0402743578f1e 0xdb65f6804e86b3))))))))) (q (q (q (q (q (q (q (q (w 0x13a1b7cf49009d 0x42a4027437194aa 0xdd65e3804e86e7 0x13a1bccbc5009d) (w 0x334c027437d980e 0xe1e519804e870b 0x13a1cac9cf009d 0x794027439f8b76)) (q (w 0xede6a6804e83cb 0x4321e1c453009d 0x2a8c027410d85da 0x336066804e85db) (w 0x13a1eecc87009d 0x306402743e399aa 0x101e499804e87eb 0x13a205c8e7009d))) (q (q (w 0x53c02743a38746 0x104e364804e829f 0x13a20ac8df009d 0x784027442198c2) (w 0x78661384f8809f 0x10f628c85210411 0x151c1d286e11b39 0x656071819488a7)) (q (w 0x1166350824f0d0d 0x48e12782530245 0x1bd20b7c50102dd 0x416a22ec391054e) (w 0x11602284d704de 0x26ca22fc3090b3d 0xd44204446189d6 0xd9c0e48a5686a3)))) (q (q (q (w 0x14442ad8a708813 0x11a60808b8488cf 0x226a237c0db1371 0x26840f1447b8cde) (w 0x3f1427241e39482 0x120e4e38995157a 0x122c63d802d0e85 0xb62fa89a11786)) (q (w 0x122e09685311c89 0x55a24dcf9112e1 0xd6c66e449d96ba 0x4dc64944b585ae) (w 0x10bc2598286826f 0x3e40488189086a 0x360ce800d0016 0x2dd207cc36910e5))) (q (q (w 0x3f0a143c3690a22 0x12fc0f444b386d2 0x3b4c5ef41e98982 0x14bc090843b12c6) (w 0x31225fc9c7132a 0xe8436744c381ee 0x3d9c370857c898b 0x13263378e66898f)) (q (w 0x137a265c5f90d52 0x10144ca8a4d1696 0x132a268c52d0c2a 0x14c43ec89a30a1a) (w 0x26542978a008997 0x1b7431644dd938e 0xe5e29b839689c7 0xfa27cc52119cd))))) (q (q (q (q (w 0x2d243db403f8206 0x47405744fd9066 0x100427e81a50d4a 0x184463800111a2) (w 0x235c08d88d909d2 0x10045a48b78815f 0x1b8c2ba848d0962 0x4468811b015e)) (q (w 0x12d2057c8d909d2 0x235a25ac389025a 0x1b6437188db19be 0x20cc437835b1c1a) (w 0x213c0d5803f0342 0x236403088c7015e 0x1a942568276807f 0x17dc1dc8c8b058e))) (q (q (w 0x20bc3c6839109d2 0x236403088c7188e 0x1b8c16688db11ae 0xfc2bb85790db2) (w 0xfe46c84e900c2 0x14743528dd5057d 0xfc46c8061118e 0xfc01088cc807f)) (q (w 0x2e8c466403f91b2 0x235a030c8d90042 0x1b6437188db08ee 0x149401088cd00c2) (w 0x236400088d1007e 0x3b5201fc2ad0043 0x6da030c8130002 0x4844c540af83a6)))) (q (q (q (w 0xc4c25e8e1c84ef 0xab618888f7062a 0xa9c0108ecf1089 0xb1e44b8c66857f) (w 0x256a166c3931389 0x3e74489885f047e 0x75c010423f8002 0x216c5658c5083af)) (q (w 0x219c0008ba510be 0x21741d2886906fe 0x216c12288648627 0x437386e510be) (w 0x8443488671cee 0x82189c3a50626 0xd6401043158baa 0x15c467e852a86b3))) (q (q (w 0x80610080208727 0x13f62df8f790b81 0x25c2042c0850041 0x128c75c44ffa122) (w 0x150c05381968a03 0x65e2e78020814f 0x82036c06d0041 0x8b401041d383a6)) (q (w 0x2be0578020845b 0x82031c0630041 0x175c010407d80fa 0x80e10180208a33) (w 0x22b20edc1db0041 0x42406243af875e 0x332418e40ef81de 0x88e11180208a57)))))) (q (q (q (q (q (w 0x2ba0fec1fd0041 0x19fc07340af81fe 0x92c60183cc81ff 0x390c01045438742) (w 0x153671780208a93 0xdc22adc0011efd 0x14441c7456183b2 0xe3e34b8907110e)) (q (w 0x350c0ac83490275 0x1b42758021035a 0xd2629f84e08277 0xb4a1abc3570041) (w 0x4c409987ab029e 0x4ec0d68eb106da 0x1504019413b80da 0x13ac09d8158829f))) (q (q (w 0x16ba036c06d035a 0x3d94010413b949a 0x15ae3a0802086db 0x25ba036c10300d9) (w 0x11fc059456b8ad6 0x8e415e8b290186 0xf2a15ec07f0352 0x2ce72480b30616)) (q (w 0xc2e37386db1291 0x11fe2fa8ba51279 0x15c63568b6905f9 0x13b41228e2f08fd) (w 0x191c24f893c88ff 0x31c47068e2f0dce 0x15ce27684db07d2 0x2b2443d86e707a9)))) (q (q (q (w 0x191c324849f0532 0xda4282857301fa 0x1fec35586a90696 0x15ce03688150fae) (w 0x15cc4e385411bc5 0x84309869708fe 0x30fc69e846888ff 0x4c4099815f0f5e)) (q (w 0x67c21880fd021e 0x45d2893f09da 0x144445a881e88d3 0x1774234887f14e2) (w 0x24fc37f864100da 0x11a623f8001174a 0x2e9449f849f1715 0x1eaa2b9c00108fe))) (q (q (w 0x10c454081310266 0x17d42b9887f033e 0x1904276800114f2 0x14bc23486ff08fe) (w 0x11fc0008ba5127e 0xe7441d899e88d3 0x15d685080608ae7 0x11fc234885911fd)) (q (w 0x82234c00100da 0x11a409e83b3047e 0x22147318466847f 0x119e036819f0352) (w 0x14dc34b8adf00d9 0x210c3e38d0c88ff 0x1eac272807f132a 0x1fe08781310802))))) (q (q (q (q (w 0x1fc48282d70ae5 0x3f4087815f1a86 0x119c23f88850862 0x13b40368f270a6e) (w 0x118203fc23f08d2 0x4f40dd423f81fa 0x1fe2348f2700fe 0x6ee2768d1d0ad6)) (q (w 0x1ac2230c4ed0a99 0x2642233c3690a22 0x119c4448431021e 0x1b42008e0d0616) (w 0x1ee440e800112be 0x1fc23089550bea 0x10c60dd84ed1a3a 0x257c7068d350615))) (q (q (w 0x347409681bb0002 0x3542233c07f09da 0x7bc234c3c71e4a 0x413c1f58401083e) (w 0x127c2fa8c711856 0x3834717830b12aa 0x257c4b4813d10ae 0x13b468e800100fe)) (q (w 0x1fa43ee879d0376 0x119c01084311002 0x6ee14387c880ff 0x19a2218c2290041) (w 0x189c5688d1908f2 0x119e2e386df0d3a 0x270a23cc5111575 0x7fc010447fa016)))) (q (q (q (w 0x13ac448903483ff 0x1764330456b8a2e 0x4371863f0042 0x24dc1f082410f56) (w 0x1acc22d84510856 0x22f42ec8b8e8ae7 0x15cc46086dd0042 0x822b9c7ab07c2)) (q (w 0x15cc1fc4227844e 0x15cc22087aa8ae7 0x15ce1f088bd09d2 0x2a122bbc5d90041) (w 0x841d782cf0b9e 0x32640378228859f 0x843d585d90382 0x3432114c3e1117a))) (q (q (w 0xb143ce87d10f9a 0xfe42008ce1083a 0x1eac2ec824107d2 0x22f400087af0042) (w 0x14bc359822907c2 0x2302114c5730f7e 0x8445e82291c86 0x3192114c3e10f56)) (q (w 0xf840e08e770cb6 0x1eac11485d30b3a 0x24dc0108c9907ce 0x8a609e82ce8383) (w 0x14a120c0011eb1 0x1b74445405389d2 0xf8625885b4859f 0x8d220ec42b1411))))))) (q (q (q (q (q (q (w 0x68c1594235895e 0x12be2f28d108567 0xdca005c00b0579 0x421b42bd86ba) (w 0x79606981e486e7 0x4a221bc5e513b9 0x14b41da41298716 0xc60d28030876b)) (q (w 0x19120f1c35d03c5 0x95430145738bf2 0xade15b802084ab 0x8215cc2b90041) (w 0x75401042bb8576 0xb06160802083ab 0x82161c2c30041 0xac401042c5858a))) (q (q (w 0xabe15780208563 0x8210fc21f0041 0x20c01042198432 0x20604080208107) (w 0x8203dc07b0041 0x7e4010421b8436 0x7ee0fd802083f3 0x820eec1dd0041)) (q (w 0x85401042218442 0x85e10b8020842b 0x82112c2250041 0xd7406f40218456) (w 0x8ae0ed859e81bf 0x17022bec2c30041 0xc542cf45858402 0x16667878df48b2b)))) (q (q (q (w 0x24dc12384ed1e89 0x10b41f281c10f56 0x85e10b81bf0872 0x1eac2d4c5770d19) (w 0x33022dac9370b5f 0x76418682670096 0x10e421683e50382 0x8da025c1bf0866)) (q (w 0x13643d380d90a06 0x5b4282850d0c3a 0x5b61ae8d011982 0x7e4200833f0096) (w 0x1e943d48c970f5a 0x1b8c37286d70f7e 0x7043c883d70b6a 0x10e403083e5038e))) (q (q (w 0x24dc0df842d0866 0xcfc0b640618f56 0xcb4343416d8802 0x1eb40b681d90096) (w 0x38e43d287a9192e 0x91c37286d70f5e 0x1eac3c883d70002 0xf940e383e70382)) (q (w 0x6fc2198439085a 0x30e4192404b8f7e 0x6fe19c820a82db 0x91a196c3150455) (w 0xf940e087ab06da 0x41d78439085a 0x3e5a123c13d126e 0x804195436d86c6))))) (q (q (q (q (w 0x1b8c2bb868a875f 0x10ce3d58937085b 0x10ce21984e9126d 0x24dc2dac6e50b51) (w 0x3e022dbc7ab0f4a 0xb146478665102a 0x184421487d10e9e 0x17bc246848f0942)) (q (w 0x16543d185832106 0x3304286868d0096 0x1ea434b81550a5e 0x15dc200833f1c42) (w 0x7043d5879107ae 0xd7412387b107ce 0x1ebc21987bf0b6e 0x892025c9370002))) (q (q (w 0x7b43318b0d04d2 0x1b942f78e450c22 0x55429787a50586 0xcb471087a30f52) (w 0xf9c0e087ab0aee 0x48400087af0096 0x10b20e0c2470f62 0x7043df826989d2)) (q (w 0x18417041c18f56 0x1a1c3618113064a 0x1b5c0e183e50872 0x1eb40ec85af0dca) (w 0x1ec41f387ab0382 0x1860258937048e 0x15c2008297173d 0x51c01282fa80af)))) (q (q (q (w 0x41d402a402581ca 0x44e0ff806080ab 0x255a0e0c3150cc9 0x244a0e1c9650002) (w 0xbee000885f00fe 0xcb615d82b10495 0x1f410d8d9f00c1 0x10042a9421b8106)) (q (w 0xf961008bf487af 0xf9e30283f10b45 0x221c26081a70311 0x62606c80e309b2) (w 0x10b616b81211b25 0x3c3c56d80690fa9 0x403443344338b0a 0x104417f443986ba))) (q (q (w 0x364433891b06ba 0x1ba418a866a8823 0x184426245958586 0x22f414f8cbb12e2) (w 0xd2c0c083d4898b 0x3643fc82ff110e 0x219c26287ed0ede 0x126a0c0c5810cf6)) (q (w 0x2e6a24dc95d0dc2 0x2c0c2d7c8451e82 0x13140c087eb0582 0x160431881d70936) (w 0x10ac60885a30cf6 0x10042758867085e 0x25b428d83f112ba 0x13a423184570b2a)))))) (q (q (q (q (q (w 0x21147a0879e8b6f 0x100415b82c1098a 0x12ca2ddc5810cf6 0x26c04c88871e82) (w 0x18c406c85bb0302 0x146c1f884eb10ce 0x118c22b859512da 0x3d043db409b89d2)) (q (w 0xe842a74181908a 0x6040d7857b07a6 0x168410f81d70236 0x22f4217842b0136) (w 0x257420084eb10ce 0x16544b6851b07e2 0x16dc274846308ae 0x16547c8896c8137))) (q (q (w 0x25c44ae846308ae 0x26e274809b0dc2 0x3d04251811b14e9 0x3644338099108a) (w 0x15ec29283d68133 0x2c0c56285af035e 0x26424d84c50fd6 0x168460685810c62)) (q (w 0x16544b6809b038e 0x13ac433846308ae 0x146c1f8895d0802 0x3d4059409989d2) (w 0x1ec03084c109b2 0x12b406180bf0102 0xfc421581af0582 0xe8468a409b8a36)))) (q (q (q (w 0x2d4c4b885250c22 0x22f408d89930aa6 0x2574059c9950802 0x338c14f89708303) (w 0x30342b785630b02 0x182c0eb84650b42 0x16bc3cb8a4d0302 0x2574200842b0c82)) (q (w 0x12ac30285948303 0x2ac03d8cf688c7 0x3dc01f809d00c2 0x13c17688c3030e) (w 0x168434183070612 0x146c232809903b6 0x13e27488bd07e2 0x13c79e84570301))) (q (q (w 0xfc42758867085e 0x13a4231896d0a36 0x16bc0598796809f 0x136204cc95d0802) (w 0x1ec03084c101ee 0xb0404d80c30102 0x9bc3058099035e 0x118c4b6804f08aa)) (q (w 0x13ac433851b07e2 0x1d743ac404f89d2 0x149408d898c8133 0x71c20881da8137) (w 0xc5460885a30c62 0x13ac217842b0c0a 0x13c274851b07e2 0xa7419a9076813b))))) (q (q (q (q (w 0xefc1dc811f0546 0x221c5d4814502f6 0x265439787370f0a 0x1d943b68a41012e) (w 0x25947b182ff108a 0x2242008867126a 0x16bc6ff81c48113 0x221c04b80ab908a)) (q (w 0x76c1ae808901c6 0x2262008867038e 0x2ea40a289af00a9 0x1e1c4ca8a4d0e56) (w 0x241a02ac4010f06 0x1a0c0878121064e 0x2d4c2ef8b048167 0x1ca439389a1132a))) (q (q (w 0xee41bf80b3028a 0x1840238055077e 0x1604200893501ee 0x274a02ac36301b2) (w 0x221c02a80b38236 0xe47b18845012e 0x2242d0863101b2 0x257420084eb10ce)) (q (w 0xfc404e896d1236 0xe6274804f0a36 0x3d0402ac11b16f1 0x1192044c48d1e7a) (w 0x257420080890072 0x146c1f884eb10ce 0xd6201cc42f09d2 0xcbc199837b13a2)))) (q (q (q (w 0x22404c85528113 0xa8c14e8825120e 0x1dbc4ca8b970772 0x208440a878d0ef6) (w 0xd8c200893512ca 0x241a044c91b110e 0xe045d9837b06b2 0x105a04cc91b065e)) (q (w 0x12443bf86470f36 0x26449487591d6a 0x2e5c1dc82a3053a 0xd8c49a89650b16) (w 0x35d204cc91b110e 0x3841f7417b8c2a 0x1e9c3be85030296 0x1cac4008ba902f6))) (q (q (w 0x1e1c3c489951526 0x25942c580990f06 0x142c4438401126a 0x221c1b180890d62) (w 0xe246a940899236 0x6061fa84d88133 0x1a6468281db02a2 0x20544ca851e838b)) (q (w 0x13ac43381c505ff 0xac1f741c589d2 0x1e9c3be85030296 0x2a4c4008ba902f6) (w 0x206c40e8731132a 0xae2008821102a 0x1e9c3ca8491082d 0x1dc03985030e0a)))))))) (q (q (q (q (q (q (w 0xd2c0a88190860f 0x1d44197c6b11dce 0x694183841f0922 0x24d44b285510b5e) (w 0x694197433382e6 0x14040bd88450ea2 0x5cc49a89650aa2 0x2a4c5d48332865f)) (q (w 0xcbc3fd87ff132a 0x162c04481c50056 0x13ac433893512ca 0x182c274891b0802) (w 0x10fc01c85f304de 0x13a404e896d12ba 0xae027851b07e2 0xda01cc1ff0649))) (q (q (w 0x4144228971054e 0x17c0328013017a 0x10bc215858515b6 0x4e0cd896d0b0e) (w 0xa247138a510ca9 0x4c5908adb00d2 0x10e448382010b0a 0x17cc137860b03ba)) (q (w 0x3044835822b0b3e 0x161c45e842b0336 0x13ac015842f083a 0x2fa009c3f109d2) (w 0x10b2027c0c300b2 0x71c21989070312 0x8ac2cf826f0c16 0x4c48d819b1822)))) (q (q (q (w 0x146c1f888bd0856 0x107427484eb10ce 0x4e0158587085e 0x145415485f91285) (w 0x1d6c38d87c30ebe 0x1b8435e890680b3 0x39d42b840658dce 0x254c2f985870336)) (q (w 0x22634b8c750d56 0x2762c3819b0b39 0x3a3a05ec0f102b1 0x4cc03041058106) (w 0x2f20c4ce8302ba 0x1f403040bd8262 0xba403041c58312 0x6242b3806084df))) (q (q (w 0x2f408281c48513 0x7e404a8598817b 0x41616082230186 0xca41bf86831309) (w 0x804803810f0656 0x88a0e2c9c7132a 0x20c74042a983aa 0xcce1d283d2865f)) (q (w 0xcd6099813100c1 0xd2c15e868506f9 0x14841f884da86fb 0x130469280608703) (w 0x1ff428043ef8d0a 0x101a208c58d107a 0xae4523441783a6 0x7fc0e3832b0446))))) (q (q (q (q (w 0x40b408181b30fc2 0x86c0ad815d01b2 0x2140d9441d914a 0x40c215c15b02b2) (w 0xecc20e88fb096a 0x15dc4a28001127e 0x146449e887b06c6 0x4152216c9470dfe)) (q (w 0xdec28585130546 0xbac1dd904f1eb6 0x1e143f280e705f2 0x40c1bc858d0d0a) (w 0xc441c484b5183a 0xeee1b185830766 0x2d440ea8a472065 0xae415781b8885f))) (q (q (w 0x6cc0f6842f0446 0x20c3f2815f1856 0x4c481680610b1a 0x10b41dd88fb0266) (w 0x15dc49e894506c6 0x437f8519127e 0x2504452891f128e 0x8b20dcc3b310f6)) (q (w 0x7fc70943bb858a 0x774386442d8266 0x622217c19b0b0e 0xa6401041899d0a) (w 0x7ec111446383da 0x4c410d86fe88cb 0x126e03e80830f7e 0x449f807f0839)))) (q (q (q (w 0x15dc4a2854d127a 0x29a44a4441d8dfe 0x3f443d835b083a 0x1fc487815b0206) (w 0x24f424d8001127e 0x1bfc2bb89450a9a 0x17d41ae8410883b 0x29a44a481b9003a)) (q (w 0x4c48168061082e 0x15dc4a2841d0266 0x24fc2a6893d0dfe 0x7603f890f0002) (w 0xd742c68773125d 0x1ed48208cb88267 0x4cc1be858d183a 0x23ec03f890f0dfe))) (q (q (w 0x449f858b003a 0x177c75b4133821e 0x1fac3f48ac51056 0x10044a4829f0c26) (w 0x4cc07e81b886fb 0x23ec03f890f06fa 0x449f8583003a 0x15dc37f4133821e)) (q (w 0x4ce09989450373 0x32e403e84c100c1 0xab21bec32f02b6 0x1f842048c2b0396) (w 0x25144cc8995149a 0xd742bb876515c2 0x153437f893d1e2a 0x243c000893f1282)))))) (q (q (q (w 0x7447d82d700fe 0x24f4099837c803b 0x7406c81338a9a 0x740818132803b) (w 0x8b47c48430803b 0x76276801c8267 0xcac19483470041 0xcac0fc824a855b)) (q (w 0xd1e47c8a4705ce 0x101a1bec2bb0459 0x744a3440783b6 0x10460cb80208813) (w 0x24c005441d8402 0xadc04182a88017 0x1a14174865500c2 0xf9421682010d06))) (w 0x1a0c240809e8127 0x80411c82430cfe 0xe9404983e5085a 0x127)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,35737819324441),(2,4501491972985013379097),(3,596759038729728526199278665860),(4,19949194611137382822494212),(5,869289846107152517),(6,594278926820155492881434476677),(8,119860593524869),(9,125909182652621),(11,119860593524871),(13,119860593524883),(14,136904231297120),(16,127555161342088),(17,123708816695429),(18,93097618525725993520513029),(21,1035953823477866701),(22,8458044611211885939178449555259421),(23,15385039450175134900229),(24,633902377990565719615758114961),(25,4685981958111746572348),(27,572016530666463280),(28,104465887019143),(29,86321931657268),(30,68916889231285581740482612),(31,12953460911),(32,120960776290437),(33,7637744768020833730696),(34,594280437830031705011209175173),(36,3468280650071422345223),(37,80273342496821),(38,11806488226453558624273),(39,7674638256168252833927),(40,17047003262),(41,136904298946756),(42,43985162936328),(43,5679250496457277828404485644533778),(44,4103490941773701207984193983292535953768546320),(48,9798992004),(49,11611185204),(50,141302345244854),(53,1148550411634647175),(54,12953264180),(56,292764215905845272),(61,9731907719),(62,10268778631),(63,16711688345),(64,9731907717),(65,10268778629),(66,10268844169),(68,517280378028273759018942774414242744803378),(69,62128917061687),(70,1052281677784264068520481103889),(71,53332488708166),(73,9408879915220948238489),(76,486424497910898710),(77,122600244322312),(78,129757876101284),(80,8523358261),(83,10552109610749409837073),(84,103366039732276),(85,74958713987345482345054233),(87,103364361756724),(88,454892702778204165),(89,463906499304071193),(91,123709554925715),(92,247727118509875222),(93,419274401176634160867116231973067919925268),(94,8302007716803964567705),(98,97867541938228),(99,7261734054629727131314445433454662),(100,130869245464505973024653331),(101,572019281593032729),(102,127008962437172),(103,66497856775238581576958099),(104,77682892826202086195781779),(105,1966243),(106,628917065935567755369899040788),(111,695754342413069666802706325524),(115,103366039601204),(116,106115557187636),(117,1860025133172187158),(119,90170222338100),(121,188022797033479),(123,10000425012),(124,819740898182479925),(125,106115557072948),(127,138001326964788),(129,10268876852),(130,4219219097729119114063711906701448),(131,131951932645510),(132,12013690932),(133,10000310324),(134,702645114753835061),(137,100616522317956),(139,1787965337627713540),(142,572019281995767868),(145,842263300809064500),(147,21103786607845172909191965181984776231),(148,4685909879624235933718),(151,436900847009005628),(153,8560325178182092259462),(155,262473513872351470606270898180),(156,104465886666804),(157,124828342955560722450145350),(160,1878063173798952996),(167,572019281996062780),(168,10537312308),(169,4169419077553211580469),(170,4685936918814521745433),(178,124826092160020613624643613),(181,47525620721578902731620965680362438670),(182,9445881514498905792678),(183,121508518396059),(184,69825901109273),(186,86441664509200697686990870),(189,1657386792527913039),(192,990899681168097332),(193,38387195256960555451662360),(195,106115556941876),(196,972878135564640392),(198,77380661164097658315481140),(199,1715962174986035298),(202,7046926482374817718297),(203,16175145191),(205,15638257893),(216,77380144857964065150337189),(218,55011880726109111991148598),(219,103365100077108),(220,16712081561),(221,1589823998332739604),(222,138003474841748),(223,860291444220592181),(224,8892402629997059768496),(225,876646),(226,1860113651978985566),(230,314470321470415540720478199869),(231,1315106069726666756),(232,1315106070263537668),(233,11074052148),(234,11611185285),(235,15369347237),(236,12282388532),(237,15369281588),(238,15369281669),(239,140204444491929),(240,633883637795498102418650144918),(241,1878060422603907092),(242,72544109497576520995094580),(243,12102523340762456391750),(244,14161658060),(245,1026915284114505781),(247,59380138205264),(250,7464679435843839591967668968980496),(251,1589832797647241252),(252,12282355879),(253,11745419399),(254,15503581351),(255,12282290311),(256,15503646887),(257,15503515783),(258,71938096854073946101915783),(259,53332421091350),(260,131956026753228),(261,851282595698409525),(262,21103786620225480697436294949592555564),(263,846789374361613980962442764313),(264,1035927981531652233),(265,38387564173825980926386238),(266,11208532105),(267,6161955698679944888452),(268,15637815463),(269,1049439328760152201),(270,9445746396616225054880),(271,15637815461),(272,15637717129),(273,96768164659336),(274,127555161342116),(275,1044931881714614408),(276,16174571673),(277,1044961022799544372),(278,127555161325704),(279,8437762201606905936544709327659030),(280,38552297669038292593661851045628141593),(282,8892253987565024190600),(283,17614360272522651085228542244522459144),(285,32038895664264827462058000),(287,123705931047065),(288,1157562001888428096),(290,69826572509281),(291,84122438516868),(292,314470321470447075263718572076),(293,102266259734690),(295,12550823988),(297,103916399468596),(298,18112881625602677411431079099828224049),(299,484580037223544979833145699940831389499438),(300,1657386790648389669),(301,4685968444011913338905),(302,126034501461787381667758092),(303,119996218070699937080983573),(307,7748515290158765678644),(308,16712081633),(311,100617327526020),(312,911217564834384499353651109910),(313,9445881510652964102334),(315,423376851570991124),(319,210015244501039),(321,572016532612694076),(322,105016045478050),(323,1878054374484451348),(324,65289004846184688071622788),(325,436900847076032534),(326,1148524020133707923),(327,572010482681421849),(329,3579091732646768836625),(330,16040190086),(331,1261037034399776773),(335,1612358493171146850),(338,1860148281226281014),(342,8560113500203580047496),(343,11879702673),(344,16174686383),(345,9445602261083559796881),(346,1860202157296042038),(347,12953460909),(348,11879686289),(349,16174686381),(350,97866803060797),(351,614086269532584511198001111089),(352,12953460881),(353,16174817457),(354,16174686353),(355,38387896287281850947977286),(356,103914923008052),(357,153935319080968),(358,170428262178869),(359,9408924968811891384480),(360,1153061707440677054),(361,1013416029299310728),(366,35738087776278),(368,103366375276596),(369,851275997957562420),(370,100616321007668),(373,53802659718060205822148660),(374,125906027847732),(375,34897455101275552221723189660698893114725278105644),(377,53332622925884),(378,14647975838706609340434),(379,972892981387534388),(380,97868145918004),(381,136896043286552),(383,25569222681),(384,77380144799411770892746909),(385,69825498456117),(386,7084410009700300652596),(387,446469242895894759199221553935214574714889),(388,124805576818740),(389,1157562006384918624),(390,801736402056486964),(391,97867541979188),(393,869299743725125656),(394,16175145189),(395,84672462872628),(399,508963389252026390),(400,6936846558870360405940764328271881),(406,132503634845858),(407,118757524684933),(409,9445881489759424348320),(410,100615582834820),(411,126035017979635242799374362),(413,100616321081396),(415,6510305350),(416,508960090381402120),(418,119996218070699937080950789),(419,1148518521837469846),(420,188021991923734),(422,1144014920733589556),(423,2150098845719558013830939430526982),(424,1842030526073380910),(427,869298644213579828),(428,125906699345972),(431,14905446626656480772125),(438,4685909894467978453021),(439,6420205617060791918644),(440,103366039642164),(441,72544330867513709645316279),(442,127558717841460),(444,9187505484881386831924),(446,1085495065156288648),(448,1031443075682246804),(450,990907379897016372),(451,12617670708),(455,1116992773616033889),(457,871541827770138161361222746156),(458,1148524020133584948),(459,210015244525627),(463,8449478085502699847732),(464,1148524020670759074),(465,103365100068916),(470,1265549982359281686),(471,127006345191574),(472,1144019321397625006),(474,6510206984),(475,8892375604550803234868),(477,1085495064552153224),(481,81922609283096),(482,188022998654998),(483,1657386790648406055),(484,23623114829),(491,188023401332761),(492,125351909523523),(493,881516675298209404273119379460),(494,123709756219444),(495,126045163959114853190877234),(496,8892344059556766269576),(497,137999716352052),(498,1148544911525994674),(499,1085495068914720932),(503,7969943799979484283012),(505,34155954870292205112000559),(506,116009483796532),(508,125358017388676),(515,125906363555892),(516,15033639008),(517,8560320693825529217076),(518,154487558250541),(519,14056914439506230026321),(520,1085494515601817736),(521,76774574895770362650345524),(522,1085494519158644788),(523,100615582687284),(526,1085494516071661704),(528,990910679371456564),(532,15053020595190753755202),(533,67707815756635976940830868),(534,1148524020133732487),(535,15504023685),(536,127554490237064),(537,574474002033355361343142985890),(539,277332120254960645426268094510),(540,1116976274834120757),(541,1860038326841819161),(542,131956228079773),(544,1121528813736173784),(546,14021110830164813267021),(549,13577312605486631723077),(551,9445818456959042035872),(553,77077323008157111104757920),(556,1148542163887808564),(558,4685981953161528049681),(559,8560320682279046381620),(560,16711983257),(561,127552476028967),(562,792729752691605639),(563,9408924972111030132898),(564,500914421603220151530335048480121118056457),(565,311994743623349217923564748808),(567,51678992867347),(569,227057674887247),(570,4169401060403775447076),(571,69826572509278),(572,549492486222348317),(573,436900846472011805),(575,38387896201690914952224790),(577,124830151204862002739994646),(578,77077876451004021784985757),(580,4685981958109330333749),(581,463926293466374182),(588,1878056575118319633),(590,74959304481359860092436614),(594,14021065786471622426646),(599,38085258954455229361668140),(602,35737819324445),(607,15237582615366770827268),(609,97867541930036),(611,631424381738367772259096469664),(612,67626475421721),(613,62128917159961),(616,1860048775423991887),(622,1860056472475148310),(625,1148550411231813822),(627,1026939474309972100),(636,7564011834922329342097),(637,15385007946422381330458),(638,9408884439714182250630),(639,1144050660229914718),(640,1657386792527601681),(641,1787965337627672585),(652,16712016101),(655,22951976985),(657,123708212748441),(660,980554901272097694702830632989),(661,13245041498340280549398),(673,633902378359356468307674103970),(676,17114800369),(677,314468810017930061361778638892),(678,16711983320),(681,188022797156377),(684,106113879220276),(685,1121519461041315936),(688,103366375186484),(691,104465886683271),(692,77077913344508114605678737),(693,68010157896526919519019161),(697,12102523340762456309809),(698,69219305189674169667272806),(699,16712081641),(702,1085495066498482312),(706,1044962122311188663),(708,15436906723),(710,15385557416364722659388),(713,62129319976985),(715,1603343596529418276),(717,111527576301047291872198660),(724,17181909233),(727,12102181084233474818073),(728,13208620918393862373446),(729,93702598165046504173256710),(730,16712081601),(732,2924887),(738,77077323035185857238147225),(741,1148541614736023735),(749,136349911621725),(751,188024743313430),(752,6936846556150277302795149120815108),(755,6510206998),(757,292764215570276360),(758,3984951637365066612804),(759,69826371182689),(760,120411020042388),(772,633898146676441616215547707565),(774,131957301805228),(784,13503521126143398363182),(786,13503584176538181550126),(788,6247229765882061438279230744109062),(798,4362526773),(805,106115154288692),(819,633898146602546534286789836975),(828,1878068121400131634),(846,1148550411634647238),(861,945896811412547764048678862926),(862,17047683127),(890,4685896368825488080944),(891,109407917277206),(892,1769950938648330244),(894,1787965337157812228),(895,16712007833),(896,124824616366434476418564115),(897,1823994134176776196),(898,1842008532686258180),(900,1932071729878958099),(901,137454121574547),(904,1445717610041311280),(905,594278926303732231058777817224),(909,1751958533056086060),(912,1033125766064871882756),(917,3449113),(919,3514649),(920,3547417),(924,3547421),(926,3514655),(927,3547423),(935,3350823),(936,262472305979671133941301526556),(937,14499618272979467206722),(938,1783483730447679532),(939,14942340130748496445506),(940,1819512527466643500),(942,1824016129577287746),(945,3350833),(947,18790686728),(951,3547445),(957,3547447),(958,3252549),(960,227056064020502),(966,3547457),(973,3023177),(974,3481929),(979,14610298737421724516418),(981,131951194325124),(987,4169279426377646481416),(999,436893148682518557),(1004,193520556818509),(1005,3449189),(1007,2924897),(1009,36876406957859438825275430),(1011,3449191),(1012,3481959),(1016,7261414632850921361004237221888066),(1024,3481969),(1026,194069976997948),(1028,77380144830929270763659426),(1030,136354543149262),(1033,136354073264332),(1035,1715933586945458268),(1036,1116993323170717828),(1050,8302034751047790207121),(1056,314470321470415540720478142508),(1061,9445602264932789985425),(1064,77380661380305078804144288),(1067,548888),(1073,1265571975343423510),(1077,175930383802428),(1078,77380144857964065217847501),(1089,2398346971949840891912),(1096,77077323026178108227592345),(1097,617046481572593734),(1101,549492487161913373),(1103,940906974150813457501633282170),(1104,572019281861468189),(1108,508962289740161053),(1111,47522051017484428944849675546773340177),(1112,193520556703773),(1113,17114800353),(1115,1711563578248929325),(1117,62128581517357),(1119,9445881510650816422063),(1121,869298643609600052),(1125,9408969986661927780404),(1130,1040439),(1134,208915397189701),(1137,1788117074862850052),(1147,1491011),(1163,13577312604387119865903),(1168,1657386792057839633),(1169,14942159953224739758086),(1172,262470492037476332793191841836),(1173,4685981958111746375745),(1174,139650191073343),(1175,170428664832053),(1179,136349240836228),(1191,118753497489429),(1201,12618144956901021376537),(1205,14093884496543895789647),(1210,188023401332818),(1216,210015244501054),(1217,210015244501047),(1219,3416421),(1220,34156213174253781957345348),(1221,423376849557700628),(1222,423376849557700616),(1223,53331011772424),(1225,188025012019225),(1226,3383639),(1227,2810185),(1228,3383607),(1230,2287643992258225815572),(1231,210015244525623),(1232,3416445),(1236,549494686386733133),(1237,30225580658762184805892100),(1238,1071984270166614182),(1239,153935319080980),(1240,1720444884227965007),(1242,1153061708313116883),(1243,369333654029254676),(1244,51678724390931),(1245,423383446627467281),(1246,13023973324872827199510),(1247,12655038443398636167190),(1251,3383679),(1253,69825162911804),(1254,4685981958111746293808),(1256,1387137825643929625),(1257,3800322042298951213078),(1258,188022998482969),(1259,1612349146651205702),(1263,436900847076032572),(1264,3137889),(1265,210562987049040),(1266,67964530076134675750636250732641624093),(1268,226505905651792),(1269,193521630584861),(1270,2287666511357753368596),(1271,128105990357056),(1272,3456759802610970293228846808983953707041439748),(1274,436900847076130886),(1275,3514721),(1276,4685981958111746310204),(1278,463901001544572935),(1279,210015244632158),(1283,210015244632126),(1285,226505905651741),(1286,1720444882952658999),(1287,1711429986982141981),(1288,4685909879623900332057),(1289,6490650879656382514377613209911305),(1290,4058747612062395187222),(1292,680105673052921950),(1293,1387141674270367780),(1296,6936846556150277311807848685182980),(1299,3023207),(1301,124825391345878697446154249),(1302,508962289807368240),(1303,2576128490155799620174094440783916),(1307,1585329197751713884),(1311,1044962122310688903),(1312,3416373),(1315,1148522920622260386),(1317,208914457829467),(1318,3383655),(1319,436900845599203336),(1321,3579082725447514112020),(1323,4169428086949341995044),(1325,436899745551015961),(1326,1860056471401119766),(1327,65287455004398081054048273),(1332,572019281996062785),(1334,3121509),(1335,169882734526524),(1336,1711437683899146269),(1338,2951794317512816099336),(1339,226503757905980),(1347,11990861078954968186946),(1348,14499438108649850052614),(1349,3449175),(1350,3137879),(1351,188025012019291),(1352,9445818464106941358256),(1353,3449161),(1354,436900846270709768),(1355,436899746759098376),(1356,436900846270726152),(1357,3137847),(1359,1441221704109449264),(1364,32039596730626465721270276),(1368,208923115077692),(1373,549492487027818556),(1374,1860038326841819158),(1375,226507583488060),(1376,572010485164671031),(1377,3121495),(1378,3514711),(1379,2810167),(1381,14130777974245820211224),(1382,208915732856892),(1385,486442092244631612),(1390,9445602257235134111805),(1393,193521630584924),(1396,9445818464106941382829),(1397,1711434936194211932),(1398,436900847076032537),(1399,69823686434869),(1401,1148555905367113890),(1402,549498532529684540),(1403,549498532529610800),(1404,3468357211266765602838),(1405,3468303168071438483481),(1408,175933739245628),(1409,3514697),(1411,7707949547534311202693076124139580),(1413,1585329197751713809),(1414,77380144857964065150337196),(1415,208919893852252),(1416,1121528263174127640),(1417,436900846270726166),(1418,2213848007114865426452),(1422,1711434936193818669),(1423,767541564736407759832586698756),(1427,572019281593335863),(1430,1585320401457348685),(1431,1477242806694625348),(1434,1143993478645817425),(1435,4169459615997507649616),(1436,4169450602750603296816),(1437,210015244525615),(1439,1842008533156159492),(1442,15237582613718174720022),(1443,4169256928720676110353),(1449,1860047126156328982),(1450,124830151204892793898000481),(1451,4169428084752600760402),(1453,2398346971949840908308),(1455,7674638256168252850185),(1457,227056064118822),(1459,23623114832),(1461,1477288985042141192),(1462,99140034721629315506159624),(1464,11806425149670295044113),(1465,105563585749045),(1466,1878051626175340564),(1467,1589821250023628820),(1468,360326454774513672),(1469,53331683229718),(1473,100615380787251),(1475,572010485298667549),(1482,77380661164105355031191705),(1484,77380661164111952100982929),(1486,14093884496544566927454),(1487,30830043577577798159613956),(1489,17181909217),(1490,16711950529),(1491,136905372795105),(1492,188023400767507),(1493,139650863194285),(1494,1044962122512515238),(1496,10201784453),(1497,208914457518133),(1500,869298643609600157),(1501,77378373745326065200660625),(1503,6493974569610130817105),(1504,3984951637364395507720),(1505,1878060425020145700),(1509,463909248217432089),(1510,972869339471618183),(1511,4685981958111746293798),(1512,77077913376038258994585776),(1513,25636626487),(1515,77378373722804218773110941),(1518,1711434936194211900),(1530,1148524020133937318),(1532,4685981960859921547312),(1535,1896077570093490184),(1538,69825162870839),(1540,1878051626175340580),(1543,196819964190758),(1544,8707908163813708087502),(1545,105565801275548),(1547,131403921899695),(1549,1612349146651205670),(1550,12215050373),(1554,100617260679231),(1556,869296994543485073),(1557,196819494412326),(1559,9371959419221404950654),(1562,2398355985746165415956),(1563,4685981958111276548134),(1566,1544778657351016455),(1569,2251609936497299083896645445173292),(1570,69823350931504),(1571,25636626497),(1572,819740898450972726),(1573,77380661380303427321823394),(1574,1035913683047817277),(1575,93701196901639459355156502),(1576,25636626494),(1577,252559717614778690169397624836),(1579,124831036756731552424574998),(1580,572010485298987070),(1582,8818548026581495365654),(1590,77077913376038260135559344),(1594,1711437684973281340),(1595,1148550411634614491),(1596,208913383784507),(1598,115465993148859566883962927),(1599,11252991316006586122306),(1602,9408960995957830770838),(1610,1878060425019949116),(1611,572010483352526873),(1613,792313664997628419433094979632),(1614,1031448024223162516),(1616,572013784102199318),(1617,8781695141205171814550),(1618,136349911359549),(1619,508962289740382268),(1620,2398355985746165399560),(1622,360325355262885896),(1623,1878056576125116461),(1624,1477236207812550661),(1626,235846922059784),(1629,196819964190818),(1631,631422266376505428678762954924),(1632,69825498677308),(1634,1130534363924848806),(1637,1657386792057962544),(1638,262463238002884740209696759812),(1640,32040297616812779986280454),(1650,4686022494356415168604),(1651,66498484090639526938181777),(1656,195719848542285),(1657,3468280650071422443539),(1658,130307430326404),(1660,9408879933364500742215),(1661,508963389252026435),(1662,23623114831),(1666,1711434935858372661),(1668,119859250946199),(1669,549498534677430301),(1670,193520556818449),(1671,227057674805313),(1673,4685981960860659843152),(1674,9408911458013143376062),(1675,140204444491992),(1678,140204444418241),(1683,188024743510038),(1686,69825498357789),(1690,62129319976982),(1691,1612350795918622799),(1693,1080995317645164711),(1696,180326148710470),(1698,436900847075950614),(1699,8892402629996791210129),(1701,196819964190821),(1705,3984789487985929674774),(1710,188023401332758),(1711,188022796787731),(1715,218276010115076),(1716,4058747620860099084310),(1719,423368604092932116),(1720,227055661228087),(1723,9408965514402811355326),(1724,1477242804748099601),(1725,1153061699789250623),(1726,235304011939902),(1728,1477242804882317329),(1729,1603340847884836900),(1731,6510305302),(1732,62128917159996),(1733,508944142966112273),(1734,628942455813060655077682364470),(1736,1387141674270367764),(1738,1261038135790510105),(1740,72845344589573134576918664),(1741,23623114844),(1743,100616455241875),(1745,53332488634423),(1747,193522570109008),(1749,9445881521099398504670),(1751,631425288912419899384035377314),(1755,1396149973036736537),(1756,1544801748974714930),(1757,77077323035185856701276317),(1760,175926223028277),(1761,72845455346594921403482248),(1763,1396185707164639257),(1765,208913585365052),(1766,572019281861550140),(1770,8523358268),(1773,153933305790481),(1775,1720444883153985591),(1778,32038674285319895036256262),(1779,3468267139274218094614),(1781,120960775856275),(1782,1711437684973281372),(1783,8302007694811383079048),(1784,1153061706366836926),(1785,77379554490087314971697305),(1787,11437553318590417354774),(1789,131957301805245),(1793,188574767890526),(1794,15680241429891399680048),(1796,4685968444013859700798),(1798,17181909145),(1801,1148524020133838998),(1804,360326454774513681),(1805,70126220757660547287163015),(1806,188023401234454),(1810,1603343596529541197),(1813,7010587004604886327390),(1814,9408924972660920205478),(1817,108209708004949294739537926),(1821,1860038327311720473),(1822,131957436235919),(1826,463926293264908310),(1829,9445746381771072995481),(1830,210015244632161),(1832,269902968640626434001976442908),(1833,262470492037476332790507159556),(1841,131951059804241),(1844,14610298741271156064322),(1847,4169459612148075888700),(1848,1787965339640979460),(1849,188025011847193),(1852,262470492037476332793393225774),(1854,1148550411634647206),(1859,1720444884228038718),(1860,34156176199688194714189870),(1861,196819964190771),(1862,9408965514403885097150),(1864,720662262310944904),(1865,180326819823684),(1866,1711434935388569645),(1868,188022797033491),(1870,9445746397715199426717),(1872,1441187619047645232),(1874,47153641555681391724101660),(1876,1860056472005361726),(1877,1445725306287276094),(1878,1044962122311188519),(1881,188574432329788),(1882,279808000370424893023302664236),(1883,14093884496544365289527),(1885,54500498012690629584539541415739326468),(1887,1711434935388610605),(1888,208914457567291),(1890,1783483730917580844),(1892,9445881521098123124919),(1894,11806335077677747380245),(1899,1157565304919687264),(1900,130869245464507622292094995),(1910,67132261031769992436841700808414363654),(1913,188021991727111),(1915,1603338098971279396),(1916,1153061707239112815),(1919,423374102657736729),(1926,14611262516537202278444),(1927,869299743725289634),(1935,8892344059559316570269),(1940,10883889788148015767558),(1942,76775645027646455489609894),(1944,16644833375),(1945,194070715285542),(1950,1117016417277452433),(1951,1116984526607818884),(1952,136349105725449),(1953,7121298999746992775313),(1958,8486321998865147633718),(1960,4169419078103302979652),(1965,13208377720165357772847),(1967,29058342920),(1968,15089733919008555704326),(1971,1148554259522642124),(1973,9187559496739021783136),(1977,1612358493171146853),(1979,262470492037476332790977060868),(1981,3468258130973773971476),(1985,1878091761571389541),(1990,56631359045670),(1991,91816133926992),(1992,8523751527),(2006,1481746407194722384),(2012,18790686740),(2013,21103786620225480697445307646606786604),(2014,2213857015963387609108),(2023,1265563176498815001),(2026,1585336895406874641),(2036,15089945617330784911409),(2048,8117414157133615865989),(2049,125358352932996),(2055,14610330271414336610353),(2056,139652943732942),(2062,6308438023),(2067,188025011920918),(2072,270246217769000985),(2074,139650796011693),(2076,2398315440155648008200),(2079,270246217768968212),(2083,1022615853111018776672552345622),(2084,126458870366279),(2085,423374102791921684),(2087,1612350795918647375),(2088,193520556679197),(2089,53332488495159),(2094,123314344747334449559617602),(2097,6652892823512800986274956222971970),(2103,1143996227424518168),(2105,15237506057472647356471),(2110,8855473088856519876672),(2112,106691504051659259825561609),(2113,255045270354460627693520470041),(2114,31133455853808297070477337),(2123,30240126771225),(2124,6247261965319256811479373325680646),(2125,153933305790469),(2126,56628540022791),(2129,118761014583444),(2131,123314344747336098625716290),(2138,4538408008819061309486),(2139,61146779985817524438604509915531132972),(2140,77379554359468629844836509),(2148,304567405914248757810381144108)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722759 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18204fc1310519 0x1f4041822101de 0x90e0e381408443 0x140a146c2ad0861) (w 0x7242c842a99752 0x18c78742ad8bfe 0x92c031822c8903 0x19aa24dc1fb00ba)) (q (w 0x12ce18a86070576 0x36ba262c5c710d9 0x14863138c6d15d2 0x1a8431a82b70495) (w 0x153e36886d307a2 0x8222b1c1af0319 0x27c22982890046 0x172c1d284eb035a))) (q (q (w 0x357c02b84e48513 0x114e0d683d480af 0x15be13982d10411 0xf4c08685652145) (w 0x92c36882b7026a 0xcac33f82e905ce 0x8041f288bf090a 0xe942b7828901a6)) (q (w 0x6c00b804a81a7 0x69c180410d8022 0x15ac428810c8513 0x392c22783390416) (w 0x6b41148b9508a6 0x43616184eb00da 0x182105c49b0449 0x4600d80170022)))) (q (q (q (w 0x2f445488017894e 0x189c63b81970586 0x8a62758df28037 0x2f627581ad0179) (w 0xd5c1e6848105c1 0x20c02542e78586 0x86c0ae404b80fa 0xc06174804a8437)) (q (w 0xce60ff807b0445 0x4da227cfe90851 0x20c03040298052 0x48c158820b045a) (w 0x3bc18a803b06de 0x2b4104403b83b6 0x2b602780c1012e 0x2b425684a90411))) (q (q (w 0xa8c03b8ccc815b 0x4de69b8e888247 0xc82104c091177d 0x1344749841f11ba) (w 0xc864ca8401093e 0x1ac21b7c06306f9 0x88a1bec7a70bf2 0x3d0a20fc323050a)) (q (w 0xfc85c44818582 0x216a2b2c1a707a6 0x1a4146456b8812 0x66c5d684fd147e) (w 0x10722b8c2010b0e 0x4c41d4804b065a 0x8044d68ca3064a 0xf2a1d4c627032e))))) (q (q (q (q (w 0x1a0c2c2457b833e 0x1a427e458587ca 0x8041d2832b0b0a 0x822c2c3e50d06) (w 0x16460cb82b103fa 0xe640798e99173d 0x16662988b0a8b2b 0x339a2dbc45b1bf5)) (q (w 0x116412545bb833a 0x171e1d2884a88b3 0x172647a806d10a5 0x31e22e6c06d10b9) (w 0x173448845cf86aa 0x31dc26280108b9b 0x1eaa262c6270dba 0x89a2e8c07b0102))) (q (q (w 0x1822eac1db062a 0x3e00c800f002a 0x1c4a00ac1690191 0x329c42e40198346) (w 0x1162064c85b10ca 0x39f42c3841503fa 0x1b7c1994169801e 0x105607e85ba8667)) (q (w 0x38b2080c101048d 0xc540f542478402 0xe5c4d8892888b3 0x14cc10945378a6e) (w 0x254a109ce091f76 0x113c4414533862a 0x1e9c16d82d90a06 0x2d6c1c1844e85b3)))) (q (q (q (w 0x97c61a42db986a 0x4441a2811684bf 0x27dc67e87a704be 0x37043c3878b0e56) (w 0x1df42b9411186ba 0x113c76283ff02f6 0x2a4c40083bf0546 0x1f4c3e587cd0f1a)) (q (w 0xd74088855d0706 0x1c4464d4117893e 0xe341c1844f1d12 0x127c08b81110a6a) (w 0x45e28c868c8223 0x97e43f80fd10bd 0xd1625484ad0021 0x10c056809100c1))) (q (q (w 0x42021c5d1034a 0x3cf402180c3012e 0x182008c5d1034a 0x48c0a5404380f6) (w 0x1ca41dc83bf028a 0x128414940978f0a 0x19fc69d86ce815b 0x2602091c3270656)) (q (w 0x271c58e89ff041a 0x1a5c3e487c71342 0xa4e3088372841b 0xc9e24789e312d5) (w 0x30c0fc865d0af9 0x400404880811772 0x3c16181a30566 0xd541cc89288123)))))) (q (q (q (q (q (w 0x10a47b08fbd133a 0xd9c7de40c38232 0x46421480c31ec2 0x1bc11a8f408187) (w 0x7740408104846b 0x3c2424105801e 0xe0e0078f1e8567 0x3c5eb82b71e1d)) (q (w 0xffe52590b6871b 0x1d52242ca6f1b21 0xe82254c35506ce 0x3c12543a1801e) (w 0x12b60078af28497 0x230a171c00f05c5 0x3c5dc4535801e 0x15f60078a468ae7))) (q (q (w 0x2e622ddc00f1775 0x3c61445d7801e 0xc36007830c8bb3 0x20222eec00f1e1d) (w 0x3c1cf45e3801e 0xa160078284873f 0x6322f2c00f1895 0x3c11f418d801e)) (q (w 0x78600781e0847f 0x150a233c00f08cd 0x3c0494543801e 0xee007803a8127) (w 0x10ca1d4c00f0751 0x3c2b24433801e 0x153e007854e8acb 0x107a2f4c00f1729)))) (q (q (q (w 0x3c196441f801e 0x82e007820a865b 0x158a290c00f0a41 0x3c1734563801e) (w 0xd5e007835685cf 0x126a1a3c00f068d 0xa546a3400f801e 0x9ac136804f017e)) (q (w 0x6bc2dd83d30bba 0x1632027c6e90962 0xb0411140bf81b2 0x114c81a81be84db) (w 0x1ba40d682c307a6 0x564076804a837f 0x1b7c2f440ed82ba 0xa561b4847882bb))) (q (q (w 0xffa24dc6db022d 0x261c4d0880119e2 0x1f243e6835506ce 0x160c24f8ae3194e) (w 0xa41dc43ff8bea 0x1f243c68b751812 0xd7445d855f0fa6 0x37b42078d128053)) (q (w 0x244c207c6130bea 0x8b22ddc911123a 0x4ea108c2250422 0x10ca09dc4010c26) (w 0x3cb42df82390c6e 0x10ce2c3819b0402 0x25c42198f9112b9 0x31f412b45bf92da))))) (q (q (q (q (w 0x1fec4158bdd1766 0x14f43f488150fae 0x3dcc2c1813b09e6 0x17de2fa869708ee) (w 0xba409a806906e5 0x1844192832b0d06 0x20b44c089ff06fe 0x1f5c14b83db158a)) (q (w 0x46c2a081c50e4e 0x25b44b8886712ca 0x50a09ac20112a6 0x4d44ae43739e82) (w 0x241c2df89530bee 0x25b44b289350d7a 0x350209ac91b12e2 0x16fe22684431f5a))) (q (q (w 0x180e22484431311 0x1a5c202853d058d 0x36dc54d8a06858f 0x180e2268602880b) (w 0xd7407182d913a1 0x15d4009881285b3 0x4d405089708aeb 0x1fec2258e92826b)) (q (w 0x125c3f58a4d1606 0x181621989068897 0xa5a305c6b51b6e 0x1cc42a08a210236) (w 0x259449a89951042 0x4d4356881508e6 0x25b443389710d2e 0x246c30586468c1f)))) (q (q (q (w 0x25c44b684970bf2 0x241c09084828c17 0x120e4b8819b0866 0x20843bd891b0c16) (w 0x1ab440e8801102a 0x182e4a989710d2e 0x183c3058e251ce5 0x20544ca886712ba)) (q (w 0x1a5c356881b0fb6 0x182e4b6813512e2 0x152c517861b0809 0x10161b383550a7a) (w 0x18642548e0311c5 0x1c9c517839b052e 0x484202848308fe 0x259449a8433120e))) (q (q (w 0x246c4b8869712da 0x219c4a9836712ba 0x2004177454b8c16 0x205440e89c708e6) (w 0x24d42a585f515d6 0x1a5c4b6813512ca 0x182c1b3835512e2 0x25c42a0848285df)) (q (w 0x17e4354881512ba 0x219c4b689710d2e 0x35e411d4483826a 0x254c1f58bf918fa) (w 0x271c54988010906 0x1aa440a881b103a 0x259417785f9092e 0x25c434b896d026a))))))) (q (q (q (q (q (q (w 0xd9c1aa88671236 0xf7c254423b8c16 0x11fc813839b0f6a 0x14e434b82d70242) (w 0x1ab44a986050976 0x219c4b282ff1bda 0x246c34b896d026a 0x3e4411d897112ba)) (q (w 0x272a11dc96d12e2 0x25c409a823b06ba 0x140c2018b78826b 0x40fc21480dd1ec2) (w 0x48424f85e71cd2 0x1b4c31a85728477 0xbbe37081a70a9e 0x25b44b289350475))) (q (q (w 0x14177888685ff 0x19f42ba89530bea 0x9cc16886d1189e 0xdfc17f89470dc2) (w 0x4844ae896d1b6e 0x1d42002c525120e 0xb464b289350a7e 0x37416882f51cd1)) (q (w 0x29043978d9113a2 0x24d400287730ef2 0x241c09082d712ca 0x2547a08148800b) (w 0x1de406c81910e5e 0xe846db89ed06ee 0xbbc0d382f586fe 0x14342898947110e)))) (q (q (q (w 0x14144ae8525000a 0x15a002c9070242 0x10ec400872f04e2 0x1dac3b68999132a) (w 0x4846c889ed0eca 0x3cc4cb8b2e80af 0x179c21442718806 0x136c1f482711ec2)) (q (w 0x127c090805701b2 0x259449a855109e2 0x219c483850512da 0xbfe0718fbc84e3) (w 0x3d821efd031120d 0x1f0c2728057187a 0x1d4428a83fd0922 0x4844b2893507be))) (q (q (w 0x25b41388057920e 0x2b14693427190ce 0x36dc40a87790d56 0x1b842b7837f1c76) (w 0x10fc226850d128e 0x246c09a800504e2 0x219c483812112ba 0x194413c8058800b)) (q (w 0x200402ccd8b0c8e 0x11241bf8db70eee 0x25b44b282d10a9e 0x69c74e848d0242) (w 0x221c48d89470dc2 0x219c09a85310a4a 0xd541a5890712ba 0x141b486a706ce))))) (q (q (q (q (w 0x2b1401285e084e3 0x1dcc3bc8a410e5e 0xe6480e8cd085a3 0x143416883191b6e) (w 0xd9c1aa812105ae 0x36dc1cc871a8633 0xb5c28a82d10f82 0x1fec02c42d18242)) (q (w 0x110c2b7837f1c76 0x1b84168843f0892 0x1a9c1388319128e 0x141b4835506ce) (w 0x259449a89070242 0x219c48d813512da 0x1a4149400592ba 0x254c08383e91cde))) (q (q (w 0x66c19584d509a6 0xf942c286830d0a 0x221c1d2896d0402 0x154424f851109e2) (w 0x1a609a850512da 0x251c069c6e101a5 0x246c09a8069020f 0x3d041f48a9480d3)) (q (w 0xf94342848109a6 0x14c42788271874a 0x4d44b68551093e 0x221c1a5850510ce) (w 0xacc4a3429386d2 0x1a41b488870526 0x4d44ae891b000a 0x254c0098380800b)))) (q (q (q (w 0x1a66c88bdd01b2 0xf4425782990c91 0x1a41a583550d4e 0x2c741bf827b0ade) (w 0x1dbc4d088011b6e 0x1ef43da87b90ef6 0xb5c0908af909c2 0x2574359896d120e)) (q (w 0x221c15981a70dc2 0x1a6427984f5128e 0x1421385070a16 0x1609a88671236) (w 0xbbc034c12105e9 0x9ee8188887034e 0x3512009c0131939 0x48400289470a62))) (q (q (w 0x221a149c867120e 0x203428e8273032a 0x12143da8d26832b 0xf6a139c12116ea) (w 0x205440d89950fb6 0x254c2fa86b105a3 0x9cc06c80e50026 0x65413d85251ece)) (q (w 0x25b44b282930dc2 0x144ae891b026a 0x4e43389070242 0x484177837f1339) (w 0x3d0465a4195920e 0xe846db80950ef2 0x64422b856f06fe 0x69c6dd819501b2)))))) (q (q (q (q (q (w 0x149479886e10a3a 0x241c090891b026a 0xda4443834b10ce 0x10ec14b859484e7) (w 0x1f1c39889951c76 0x30a13dc1210fa6 0x407404d84bb07fa 0x24d44228f411376)) (q (w 0x10fc483812112ca 0xb0400842939ece 0x3d9c14984f901ea 0x69c09a88670a8a) (w 0x15bc1bf8de681eb 0x62c0c8816108ae 0x3d40ca8dbb01b2 0x251c370851d034e))) (q (q (w 0x24d4139827b146e 0x257448d813512da 0x241c09082d7000a 0xda4443834b10ce) (w 0x34c79840138026 0x1ab2069c13512ba 0x15543e489a10992 0x41c4b68867093e)) (q (w 0x33e42d740f5826a 0x9c43418481087a 0x127c1d2820107ca 0x15543e58a9312da) (w 0x25b44a384f1093e 0x221c1a58867026a 0x221c15980f506d2 0x257406980f506d2)))) (q (q (q (w 0x1448d8013026a 0x143473c823a800b 0x1292009c52d0a4e 0x3be42df40d3958a) (w 0x221c3a881a700d2 0x4844b2893505fe 0x3d628289470dc2 0x110c6a0879b00b1)) (q (w 0xd9c35387510892 0x14fc07a836906aa 0x246c4b2893509e6 0x14c429281210802) (w 0x25b409a8005120e 0x3a24358405990ce 0x18445a988150b9e 0x14740d380690da6))) (q (q (w 0x14ec29f82ff110e 0x2f2c0f88121126a 0x251c37085250802 0x25b400289070a62) (w 0x16448d813510ce 0xf4416084b680d3 0x205406940f59be2 0xdfc6db80eb0ef2)) (q (w 0x1d74744843f01ea 0x69c74e853b0a7e 0xd541b388870eb2 0x164034834b06d2) (w 0x149429889470dc2 0x246c09a8965126a 0x10045e581f10242 0x241c002896d10ce))))) (q (q (q (q (w 0x1a6090831e80b3 0x1aac6a084f700ad 0x364406e90990d62 0x251c37083d10696) (w 0x221c16081a300d2 0x36dc4e885af06fe 0x1dec3b789a10f3a 0x35743de87b50f72)) (q (w 0x246c09a893500b2 0x427409082d70802 0x25b40028867120e 0x219c2c9894680af) (w 0x17645af405992da 0xdcc0a181af068a 0x38c08d8b530e4e 0x1a842e58401110e))) (q (q (w 0x1b8436986110da2 0x38f4159891b074a 0xe942d288670da6 0x4d400280590dc2) (w 0x5b2069c0571236 0x352c615861103da 0xd142bf802b12a6 0x1e743f485af035e)) (q (w 0x3d9c40683d70f72 0x172c06985250a8e 0x169443380590dc2 0xe944b680050802) (w 0x1648d813500ae 0x30a015c2c10041 0xda47bd40578a7e 0x10a47b08f7a80b3)))) (q (q (q (w 0x46c069d01d0bce 0x24d4283853101eb 0xd744b68d8912ca 0x71c2f9809c820f) (w 0x54c23a8ad312a6 0xd744b6849f020e 0x41e4ae8867000a 0x5120a9c59312d9)) (q (w 0x3d8411b40df81be 0x14b473484290a06 0x27a20b6c401067e 0x41a0cac4d10926) (w 0x3872083c86702a6 0x54e25d8dcb1586 0x8ee0028439120d 0xa6415380111089))) (q (q (w 0x113416c401192da 0x78c5ba853b0a7e 0x38c04b8f7b1482 0x17e40f1427186ba) (w 0x25e1ae809705b6 0x1ca40e7c1cf1811 0x1d1445d85030ece 0xd743ab87510f4e)) (q (w 0x25c06e80e504e2 0x2082139c53b0a7e 0x1e9c35885031ebe 0x1e14509427b8ea2) (w 0x125c1f58c95195a 0x15c44a985f504f6 0x14ec29f809701ba 0x9c411d8107026a)))))))) (q (q (q (q (q (q (q (w 0x141ae893512ca 0x154a149c86712da 0x14541fe86b11586 0xefa159c7c30852) (w 0x39bc3c28625053a 0x108c24b83eb192a 0x403c57a42d98bea 0xb64159869915ee)) (q (w 0x15c43fb89530bea 0x3743818f610dfa 0xa4c7bd901d01ca 0x25b44b2893504e2) (w 0x41c43381350d66 0x2574002835d0476 0x1e0209ac8670236 0x3ee458a87270cee))) (q (q (w 0xefa11dc11b06ba 0x1a6c57a42938e22 0xa8c14e8ec50eaa 0xa4e5bc85030526) (w 0x9ec6ae86991d65 0xd74149849704e6 0x259408d82710802 0xace11d80dd126a)) (q (w 0x1ef437e878d1e19 0x17ec1398d5d203a 0xd744b289350bf2 0x8ec06e80e50236) (w 0xa4c24882b285b3 0xd744b2893505b2 0x8ec06e84010236 0x12ec6dc851e8567)))) (q (q (q (w 0x125c248827b0d32 0x17d452b829305e2 0x8ec06e82b30b06 0x259449a840104e2) (w 0x25b409a811b06ba 0x16083800510ce 0x29040758add1b21 0x41e0a387290e4e)) (q (w 0x58c223848f1ca5 0x5f40bf855702ce 0x1cc03b83690a22 0x259449a80e30286) (w 0x1ce29888670236 0x71c0e48533044d 0x3744f883671436 0xa5c0f681f100de))) (q (q (w 0xb3457d898f028a 0x46c4b2893505ae 0xb0c200853110ce 0x106209ac0051236) (w 0x12840a18557129e 0x254a0a3c8451e82 0x1aac2f985ff0382 0x1844124848d06ce)) (q (w 0x27fc5898697072e 0x68c19989711b36 0x1cc4438135120e 0x246c00289350586) (w 0x100429888670236 0x1e743e3882d028e 0x1cc43b787391342 0x1ee44ca8ac50ef6))))) (q (q (q (q (w 0x10041eb87bd0f6a 0x14c4433811b12ba 0x314a039c55109e2 0x46c4ce8d6f1372) (w 0x143406141358a62 0x275428f855707fa 0x16cc3bc8ac513ee 0x2c409a8a890e92)) (q (w 0x119c5e88953091a 0xb5c147901d12e2 0x46c4b28935120e 0xb0c2d2853110ce) (w 0x1cc00281971236 0x238c54686ba8163 0x1d5c3d380e50fee 0x1c9c3e384450286))) (q (q (w 0x2d542f38d87102a 0x10744b8806f0d2e 0x65c05882010b0a 0x19044b289350586) (w 0x219c08d891b000a 0x1ce03985a50a62 0xe5c42083671d29 0x2db2058c6971c9a)) (q (w 0x41c39680d90f3a 0x7a42468f410292 0x1ba41448e9d0ad2 0x25c4002851d059e) (w 0x221c0d3840115de 0x246c433811b0172 0x26a083c073128e 0x140838f67046a)))) (q (q (q (w 0x221c2008aef12e2 0x1cc4a3811b0172 0x2fd204dc8671236 0x1b4c33f86110b62) (w 0x19cc29283a51d92 0x264c70e8d5d12e2 0xdcc3938995149a 0xe0c027888701c6)) (q (w 0x2574200809b120e 0x251c37488670236 0x1448d82c300e6 0x8cc140816a8137) (w 0x359c39987f30c42 0xa5c28f8d5f0d7e 0x1c9c39e8ac5105e 0xff471d87790ef6))) (q (q (w 0x2bbc05c839d1b8e 0x2e62a086970236 0xd4043805b1c35 0x80420e804f044a) (w 0x65c4b880b9120e 0xb0c04d85a50036 0x14374864110ce 0xd648d8073128e)) (q (w 0x13e08d80e300b1 0xd746c387d901a5 0x14c44ea89950f8e 0x257420080598236) (w 0xd44a38965126a 0x1434069407390ce 0x241c0908d45010f 0xd741798965126a)))))) (q (q (q (q (q (w 0x38b204dc867006a 0x34c100850d0dee 0x3754179809b12e2 0x65c1ae811b0a62) (w 0x144b2893500e6 0x1ce4338035128e 0x36ac0cb82011989 0x25c44ae86270dba)) (q (w 0x40fc4838dd50476 0x219c002888701c6 0x149401a835d00e6 0x168c2468b6a8137) (w 0xc54259860703ae 0x24d4200846b12a6 0x182471640b98c82 0x65c100862718ee))) (q (q (w 0x179415d80b912ba 0x26643ce892f120e 0x46c3b387270e5a 0x219c6ea89710dba) (w 0x1cc002803506ba 0x12c40d28e9c8173 0x25c436e80b91e82 0x219c002809b1baa)) (q (w 0x149401a835d00e6 0x2b3472886aa8137 0x1a7c40940b98d2e 0x65c123890681a7) (w 0x10044cc895d125e 0x26344b8872707f6 0x1408d8dd50ece 0x26c01a835d10ce)))) (q (q (q (w 0xd60508034820f 0x219c04d804f110d 0x36647b38e9c809f 0x25c436e804f034a) (w 0x3d0425882c5006a 0x219c039810700de 0x9d41df4005800a 0x1c0c520878b1dda)) (q (w 0x32a40e587290e5e 0x38c1ad90390296 0x13e40c8156806b 0x31d2039c19f071d) (w 0x7c217895305a2 0x205c538401f92ca 0x66c015409b8a22 0xc744a9884503da))) (q (q (w 0x8343bd85f51faa 0xe74286882f0506 0x259449a8ac11306 0x127c122895d025e) (w 0x15ca015c2d70a5e 0x27846864107807e 0xac04288451306 0x782015c52f000a)) (q (w 0x67c4838819071a 0x7c04d88870056 0x14bc12286eb12ba 0x25b42a880050d66) (w 0x25b418f895c803f 0x265469386ac8057 0x28dc3e487c71342 0x80c06882168137))))) (q (q (q (q (w 0x161c2e0859d0b7a 0x2f7444f89530336 0xfec270866f0972 0x1f1c58989a1132a) (w 0x141424f8d0d0f92 0x26c288888701fa 0x66c0f540d192da 0xddc0fe82230042)) (q (w 0x4d616084810ae6 0x3441e98107079d 0x3f40ab8135108a 0x26c2888887033e) (w 0x2112083c00512da 0x6442f4809501a2 0xe9c1d08573056e 0x14140ab8c1d020e))) (q (q (w 0x1444443819f01fa 0x144b680930136 0x13f410a859c81a3 0x227c4a9819b0b0e) (w 0x2654270866f17ba 0x34343e487c71342 0x34403e8085108a 0x144444380fd033e)) (q (w 0x14015809b0a0a 0x14c400f897112da 0x2cb421b401f9236 0x1394813827f08e2) (w 0x271c26e89f71aba 0x29c440a881f132a 0x25c429789350a22 0x119c0d8822c8057)))) (q (q (q (w 0x1b7c16181970c4e 0xf4c13583a08137 0x21140d485d71b86 0x1f1c2ab848d0942) (w 0x26c4ae8d5d132a 0x2c1a04dc6df0586 0x257433781970c4e 0x26844ca8d5d09c2)) (q (w 0x12842ab87c90f8e 0x1b7c04d8085108a 0x190400285110056 0x2062015c5310586) (w 0x267c42289070122 0x2b143e3882d1a1a 0x33c49b4091932a 0x8460e85730406))) (q (q (w 0x25740cb841d0b22 0x14c416180911aba 0x2460cf80fd02ae 0x24604885051981) (w 0x10da04dc2c302b9 0x10044e384dd04fe 0x179c58987c70a1a 0x1284686812f1576)) (q (w 0x242067c6970a62 0x25c40678845010a 0x24d401588870136 0x246c00f8641000a) (w 0xae0258e90803f 0x127c2aa880516ad 0x27c0cf802a8123 0x9142888971110e))))))) (q (q (q (q (q (q (w 0xa0a015c0050122 0x25c41bf89530bea 0x257404983af0866 0xae002896d0056) (w 0x1bc0428a4f1089 0x221c0cf80fd02ae 0x14298810f1a5a 0x155a067c95d0802)) (q (w 0x211428884a11e66 0x384c2e3888703da 0x33c4b886df0136 0x14c4087800512ba) (w 0x33e161812d120e 0x10741008d9f0095 0x241c01582c3019e 0x43c48d8531025a))) (q (q (w 0x127200fc005003e 0x11cc3e3402b833e 0x143c284855d0eae 0x33e24f852f06be) (w 0x143c284839b0425 0x14bc1a98365019e 0x10d400c40cf893e 0xd0c1258d090522)) (q (w 0xb04240809502ae 0x3f5200cc19f010a 0x4b452e88450f8e 0x6440c5839d0032) (w 0x33c443819f01fa 0x144b289350a0a 0x154400f834b1236 0x2c9c4b8896d0a5e)))) (q (q (q (w 0x104204ac97112da 0x21140f6895d010a 0x4b4686831d1aba 0x20b43bd8a8b13ee) (w 0xdfc4c0882f1052 0x25416180730796 0x246c002831105ae 0x25c4297801f0696)) (q (w 0x2560e289e880e7 0x25b424f824512ba 0x13a067c9710a5e 0x3f442280850016) (w 0x260441689f71a1a 0x67c2bd837f0bba 0x33c1618369110e 0x246c0028073120e))) (q (q (w 0x25c4297801f0696 0x1cfc05281928017 0x16642f387d31252 0x6440b08019108a) (w 0x141c28680fd0316 0x15444b289350a0a 0x66298896d033e 0x66c2c38ead0639)) (q (w 0x2bac74489530732 0x19bc1fd83fd0d52 0xf1427084e512ba 0x1dec4d089951aba) (w 0x28dc3e987c90f8e 0x241c16b812d0032 0xd541a5891b126a 0x7c1b4888706ce))))) (q (q (q (q (w 0x664b68531000a 0x12c0158a1912b9 0x6404f842d0126 0x2c48d80050a62) (w 0x25b400f8369110e 0x2c1b488870136 0x2e00f891b000a 0x257424f852f0129)) (q (w 0x3aac1dc4019848a 0xc04146401f8a5e 0xae0cb82010652 0x2a039c0f10201) (w 0xa2049c9710606 0x256288849f1152 0x2a6425e812b1e51 0x25d46ae8e93054a))) (q (q (w 0x127c29889350802 0x22a44a9409b932a 0x2a4c04d895d0ae2 0x127c5b387c70f96) (w 0x12d4483809312da 0x11ec4fa409f8016 0x33e20080a58a22 0x1404f83a912ba)) (q (w 0x12d448385310126 0x22c483409f8016 0x13a068c96d0016 0x3f40ce8085001a) (w 0x248465388450a0a 0x26c4ae857112a6 0x1f2c3e68a931002 0xc441ae8b670f8e)))) (q (q (q (w 0x2c049800501a2 0x127c04f88870aa2 0x18f4005404f92da 0x3e3c111409b920e) (w 0x1c841f68ef681a3 0x71c0eb82fd12a6 0x342080c005027a 0xaec33b81011126)) (q (w 0x261c4ca834709be 0x43c092812b0ede 0x2c4c3e987c90f8e 0x2c1ae84a11a1a) (w 0x13c1d4895d0802 0x26c04f85310126 0x824589400b800a 0xb140ab810f1032))) (q (q (w 0x2c422819d010a 0xea44ae84010a62 0x3f404d804f0126 0x2e002809f110e) (w 0x222027c1c70671 0x26842bc821d2022 0x20bc41385050ede 0x15045e98c0509fe)) (q (w 0x13ac0d682d712e2 0x226002800b128e 0x1cc0258bcd0445 0x1a54366409381e2) (w 0x2ffc40d409b8d5a 0x135c03783e90136 0x114c132809305a6 0x26d442283a1056e)))))) (q (q (q (q (q (w 0x203423e8f3d1be2 0x171411485050a2e 0x22427581ad0a4a 0x251c1b4800500ca) (w 0x27e483891b0016 0x1a042d0821f1821 0x9941d040d189a6 0x6b472584530126)) (q (w 0xbc2cd409389d6 0x254c2fa86510ffa 0x136c049829901a2 0x3cf42288455108a) (w 0x224410e848d1ece 0x6b44b2857f0af2 0x251c275891b12da 0x232017c0050016))) (q (q (w 0x207439f88af0bf2 0x135c1f4809b1042 0xe8412682b70126 0x37c44da884506fe) (w 0x131c246847d1e7a 0x145c406851b0a8e 0x22404f802f0a0a 0x6b44b2893500ca)) (q (w 0x13ac48d836912da 0x14005812d128e 0x251a017c887120e 0xadc1d04065847e) (w 0x2c032802e8113 0x59c27d402f800a 0x6fc017408d8a76 0x246c0058947000a)))) (q (q (q (w 0x1401786e9021a 0x19448d800b128e 0x221a017c00b000a 0x24e0178907096a) (w 0x15e42bf84511ecd 0x2dc2f880108137 0xe244cc87831d42 0x241c27580fd125e)) (q (w 0x2c4a38093005e 0x12d40174011800a 0x1b7404d4093920e 0x1dec4178c4712e2) (w 0x68428e8523125e 0x142758093110e 0xbc483800b128e 0x1d44d540118022))) (q (q (w 0x2a4c38482fd0836 0x1e143c3878b1482 0xdfc2d08b7107d2 0xcac13182d50d06) (w 0x11c0ff82230652 0x364039824d03ae 0x128c1ad815b068e 0x774022402f8b16)) (q (w 0xbc40c814d07ee 0x24d42b8895d0802 0xa9c1ad8c4512e2 0x13ac0c481ab108a) (w 0x251c05e891b12da 0xbe00280110016 0x5341bf81ff0655 0x1e342c68b7100e6))))) (q (q (q (q (w 0x254c49088070ffa 0x6240d58845005e 0x221c1ad84eb12da 0x4400280bd1236) (w 0x1352017c00b128e 0x25c41a3823d02de 0xafc06b8c45008b 0x3c4260813105d2)) (q (w 0x221c1ad802f0096 0x2f448d84eb12da 0x1400589470022 0x624098804a805f) (w 0x13ac01781a101da 0x14008800b128e 0x251c05e8004805f 0x8203ac0110016))) (q (q (w 0x311414c822308b2 0x246c01789711756 0x379434d81648127 0x293465d85ad04fa) (w 0x71c2c182fd0eca 0xb5418a822312a6 0xca4146824d0576 0xcac1bf8093068e)) (q (w 0x257402381ff0802 0x56c01580d900e6 0xbc1888965065e 0x6240d0888706b6) (w 0x2c4a3801109d6 0xae03a891b000a 0x144c150873f115d 0x15044e58c45105e)))) (q (q (q (w 0x1b42049c391188e 0x88c19184e301a6 0x3d9c2f282bb03aa 0x8c04989710dba) (w 0xd6c015810f1032 0x6ac0d08845110e 0xbc4b289350312 0x4427580751236)) (q (w 0x8e002800b128e 0x1cfc05383371251 0x142c289829b0542 0x1a5c622882f104e) (w 0xd741c88c471396 0x5840d08887008a 0xba442280d702b2 0x21407884c10262))) (q (q (w 0x24d427580230096 0x44005894712ca 0x1603a891b000a 0x8b42ce82b70c19) (w 0x21fc12288888017 0x2444b74011910a 0xda42888b8712be 0x8e00280010022)) (q (w 0x15344aa402b8a5e 0x9c37c82b4805f 0x1f1c3e58a931d26 0x157454c81250256) (w 0x17e412a83f2804f 0x2b4c296869b216a 0x8c288833f052a 0x100424f835b1152))))))))) (q (q (q (q (q (q (q (q (w 0x257c4b4896f123a 0x1400080110056 0x365409088628047 0xd043369080808b) (w 0x127c23c8ae300eb 0xda428890970802 0x21a44af893912de 0x1400080110056)) (q (w 0x25142ad89488057 0x2472015c0050056 0x215c0114093a0fa 0xac09e807f0812) (w 0x6ec4584023800a 0x425c42f402b893e 0x9dc6bd899c8137 0x1160718121008a))) (q (q (w 0xda4288849b0191 0x26c20086db008a 0x25442a40458002 0x116022909710c2) (w 0x13b4653854d1221 0x25603f83690a22 0x140228005096a 0x12d448c40458046)) (q (w 0x11484b886500fe 0x1d414a4045800a 0x1444200849f1162 0x200475a864e80eb) (w 0x1a6c2fd85f904aa 0x157c14a8ad30f9a 0x214c03f88f51152 0x244293852d00ea)))) (q (q (q (w 0x23fc07c849f0a22 0x23dc0228901120a 0xaa022c0050002 0xae000885f01c6) (w 0x1d204dc5832109 0x127c188849b07b2 0x35a40878122813f 0x3b247468611090e)) (q (w 0x1d2053ce2b0cfe 0x2ddc45840759216 0x27c03a835b0a22 0x1d624f831101c6) (w 0x293440083c70b55 0x1f342968e891d6a 0x1a6c2fd85f90f8e 0x2b4c2af80910cda))) (q (q (w 0xda42888295067e 0xac200807510ae 0x4204458402b893e 0x275203ac511152e) (w 0x123c3f887eb158a 0x25442c18075092a 0x23c49886b30936 0xc44288800112b6)) (q (w 0x2194000895b0802 0x1f24828816c811f 0x2941438115023e 0x24c4047891913a6) (w 0x44ad840112c2 0xac43280e3000a 0xae02280050046 0xbec45484611295))))) (q (q (q (q (w 0x13a047c13d0002 0x1cc16a82fd0572 0xca43b781b301b2 0x1f4c1a3821b0856) (w 0x3e345b3810f03da 0x13b424f807f1a6a 0x2541ad80050dfe 0x1140158023011e)) (q (w 0x14c40524045800a 0x1144ad84011232 0x14000802b00fe 0xa424d88748057) (w 0xc7c00983ff10fa 0x48424f888110ee 0x21fc2008bcb03e2 0x26c43e40138002))) (q (q (w 0x21fc24f88770936 0x442009c0130002 0x4c43a8b731b12 0x10044408877067e) (w 0x2214002800110fe 0x1fc04588748027 0x200423440299092 0x15743e387cd16c6)) (q (w 0x127c19f81951532 0x14c4048850d0802 0x212403f8b730052 0x21fc43b88810026) (w 0x14000802b110a 0x112c18340138046 0x1f8c6078143097a 0x7b43938797142a)))) (q (q (q (w 0x18440a98bf516a6 0x1b4c087867f0d2a 0x1b6c1d28c851d92 0x14941b4840101c6) (w 0xa4059890e8053 0x449f8941123e 0x21ec84b88fb128a 0x4c00280230ad6)) (q (w 0x42c180a68053 0xae1d286db0802 0x243c015849b1279 0x425c47d8001127e) (w 0x15ac43d80291dfe 0x4e00980050046 0x8e48e807f10d1 0xa642e807f1221))) (q (q (w 0x143738ba30009 0x13e7c88908808b 0x447f84e91a3a 0x23e84b807391ea) (w 0xda4047903f1209 0x23e00980e3000a 0x27bc2dd85f71239 0x13a4348854d1a2e)) (q (w 0x448989151216 0x2560228091800a 0x25404dcba51231 0x23e0098005011e) (w 0x184c4e390731d0d 0x246403f8864812b 0x1bfc0a789ee80ff 0xbec68b8023000a)))))) (q (q (q (q (q (w 0x21541b484ef00fe 0x140478ba5000a 0x12d447f408f8026 0x40fc47f409f8002) (w 0xd6c00280010166 0x2ea053c08f01c6 0x208414e87290ede 0x17d463a803703c6)) (q (w 0x153468b894b12be 0x4493895709d2 0xee45c189d0806f 0x2ce1ad87830eca) (w 0xd62c18a2b0069 0x345c49c896912aa 0x45418884e90a9a 0x2cc09d89d3023e))) (q (q (w 0xd6c01b89d3021e 0x254201bc00501c6 0x2cc274854d006a 0x43c4b089310622) (w 0x256c4e9811f022a 0x1405380370002 0x118a01ac08f0026 0x20dc61b86f5010a)) (q (w 0x14642a0845d125a 0x1acc2448d8d10a6 0x27c200835b0766 0x214c0ef8908806f) (w 0x4c0028037096a 0x257a01bc035011e 0x15344a581df1b9a 0x442f800109de)))) (q (q (q (w 0x62204fc35b000a 0x20fc053c1ab010a 0x24ac42e854108ba 0x3b0486489d68167) (w 0x268452682ad17ba 0x28b43fe87fb130e 0x29c42382a70a02 0x21a44aa85830bea)) (q (w 0x13a42a68d170166 0x27c053c40110ae 0x4c01b835b000a 0x3daa01bc035011e) (w 0x142a8835b1baa 0x23c01a803710ca 0x24ac44440358026 0x21fc2a68d1710fa))) (q (q (w 0x21fc20084e90002 0x1402288750002 0x4e01a88850026 0x9e24f8401004d) (w 0x2fd42b982190799 0x3b24369867f182e 0x9fc29b4035874a 0x1f1c4d089c7163a)) (q (w 0x132c6d38d870f92 0x127c29786970236 0x44938957127e 0x23745434037800a) (w 0x1a5c749864703ce 0x14f429c84010c26 0x1fec3cb881508ee 0x10143a886ac808b))))) (q (q (q (q (w 0x25440a8045092e 0x14f429c84010d2e 0x3e4401b404588ee 0x9e445b84ae806f) (w 0x26844008bb30ca2 0x179c3e487cd130e 0x14c424f855d166e 0x126c4a585f50236)) (q (w 0x449f891312be 0x9e013831e811f 0x23a034ccfb00d2 0x27e00280370b26) (w 0x14fc29d83eb0185 0x17b424b80568167 0xd447d909d0166 0x250448f85250a76))) (q (q (w 0xd620085f50b06 0x3ad425e80dd0029 0x9467882ad13e2 0x1cc43b78987059a) (w 0x1ef43da82d70ef6 0x154c6b488fb03e2 0x100401a802b1c8a 0x1a3449e85830236)) (q (w 0x243c4a4830b0936 0x23c04f891f1282 0x560028013006e 0x4493895701e9) (w 0x14c41798d89000a 0x14c4034801506ba 0x4ec40a80b8804b 0x9ca01ac5390a7a)))) (q (q (q (w 0x247c4a0858b0236 0x5ea01bc025002a 0x25a02bd04f144e 0x2cfc13d806981ba) (w 0x31a047c35d0852 0x43c40a837f149a 0x1a640a98dcb15ea 0x295c0e58057011e)) (q (w 0xdc49e85830bea 0xd44a485250802 0x247c4a0800311f6 0xd740028001127e) (w 0x940098173002a 0x46c03482928007 0x108c21284970bf2 0x247c00a835d0006))) (q (q (w 0x9449f84011282 0xc1a001c0050002 0x1e743f48429209e 0x26343dc80dd1ec2) (w 0xd7408d85531ef6 0x24fc2008941123e 0xc80e80050002 0x18a201ac025002a)) (q (w 0x2f7458e86431d16 0x26843f483bf1a0a 0x1ed43dc878d0ede 0x1a6425d89750f7a) (w 0xa4a01bd01d06ba 0x17e408d8f7b01ba 0xd7401b8035092e 0xc2008941123e))))))) (q (q (q (q (q (q (w 0x540028001127e 0x3d8482e4003804a 0x9dc4fe85e71626 0xc9200ac2d70242) (w 0x15cc0fc820504de 0xdfc4a88481020a 0x27fc4c080b10c22 0x68c16089a1105a)) (q (w 0x123473187b5158a 0xcfc4988b1309ca 0x54482811b0a1a 0x964988961067e) (w 0x256c24d802b12a1 0x9457640358002 0x54482803512de 0x256c4b08931067e))) (q (q (w 0x16448c85310002 0x258449880130802 0x2514002800112b6 0x125454b40038006) (w 0x14c42b540158a1a 0x4b418f40258006 0x126c014802b10a6 0x217c122886910aa)) (q (w 0x1c4013402b8002 0x217c015803590ae 0x5cc2b580250002 0xc00284ed0026) (w 0x141425c8b56806f 0x3d441f484db09ae 0x3f42a680290b06 0xae17d84010056)))) (q (q (q (w 0x1f242a6858d1295 0x5cc000825f16ce 0x5cc24f803506ba 0x15ac00980050056) (w 0x9601b80250006 0x340878e631625 0x135402583ef02b6 0x277c48285051bd6)) (q (w 0x2c440b9853100e2 0x219407e807f06ba 0x44ad84010026 0xc2b58025000a) (w 0x45d289128007 0x20e42518e18801b 0x100448e86d90062 0x345d28915008a))) (q (q (w 0x14274855102e6 0x23dc00980030a3a 0x24447a81210622 0x960028003174a) (w 0x2e94012823f10a9 0x9600280130006 0x468b8dd512bd 0xba015c35d09d2)) (q (w 0x36406a402f9a2e 0xfa402984db185e 0xc6274848d0bda 0x211c251807900a9) (w 0x2fc3da4035906a 0x149408d85531316 0x160c2008031006a 0xac08e802f0bea))))) (q (q (q (q (w 0x4c28e802506ba 0x345c002800309d2 0xae002800309d2 0x217c31e80a710a5) (w 0x941ae802b047e 0xc00980050002 0x345c6ea896e8027 0x4c04d835d09d2)) (q (w 0x2af2001c0050006 0x14bc4ca84dd041e 0x142d480028027 0xae0408042804b) (w 0x10042978079149d 0x2ac2017c0011226 0x18441c9866506ce 0x20b47268b3b072e))) (q (q (w 0x123424a89a10f8e 0x2c4c3da8995158a 0x20e4162811b1326 0xc2bb8401005e) (w 0x448989151216 0x24742978697000a 0x9436b86e5121e 0x15dc5d38003000a)) (q (w 0x284017c0050006 0x14345bb83c88063 0x37c08a811f02da 0xed4214403586ba) (w 0x252201bcf61027e 0x1b5c37180310a62 0x10e0018005004a 0x24e402180870515)))) (q (q (q (w 0x100419f835d12d2 0x257c01786e31292 0x9436b80010062 0x73a021c0050006) (w 0x1f243a285fd0c02 0x12541e4870315a6 0xd40b680e50a1a 0xeec423403586ba)) (q (w 0x24e411b80ad00de 0x277c286805112d2 0x143401b835d0802 0x45408f803513be) (w 0xd74200833f0086 0x24e44a4895f12d2 0x9436b86e30062 0x140008577005e))) (q (q (w 0x1bfc42a40258006 0x15dc012868d0dca 0x21a2017c0050006 0xc2bb83030dfe) (w 0xbe012802f000a 0xba018d04701d5 0xbe00280030a92 0xa01ac7e90fe1)) (q (w 0x14012856b04d2 0x7e41924003805e 0x962818528800b 0x429a00bc4ab002d) (w 0x14846d5402f8a1a 0x1b7426284a70a8e 0x10e2d38eb6806f 0x10bc0b484c10461)))))) (q (q (q (q (q (w 0xc035869d062a 0x80c51f8226808b 0xe1c51f80608097 0x8ac22d8dfb0016) (w 0x161c0cd809d085e 0x10c2005c00303b6 0x92029c1ed00de 0x4844ca898d0f8e)) (q (w 0x10044b0890512c6 0x14bc23788f708ee 0x1cc484d84be804b 0x127c2ae87d30f8e) (w 0x9447f895b0242 0x96359852f0022 0xdea02ad07d121d 0xc18a803b076e))) (q (q (w 0x88c033815a8077 0xfdc130806100fa 0x3bc17b824f06f6 0x6dc1fa80c5047e) (w 0xc0ed810309d6 0x2742db859e80b3 0x19e00181db0336 0xec48d808b12d9)) (q (w 0xc240db8409049e 0x40c0ed8059061e 0xee433800300da 0x16625d850b0119) (w 0x1c12034c12d1a69 0x1ae06d842901c2 0x1562038c1090985 0x177c19040818006)))) (q (q (q (w 0x22e3708562810f 0x1bc7a082c50ba9 0x1dc004408d8006 0x263c8258cf3203a) (w 0xc18888f70a62 0x10344944077928e 0x7c40468149002a 0xc4447b8bcb03da)) (q (w 0x179c6c382dd12ca 0x1dc28884010242 0x25b4022895d0802 0xec64b89710766) (w 0xf248314015928e 0x149401887970f8e 0x23dc4ae8401063e 0xc624f89650622))) (q (q (w 0xe8c131804b126d 0x19c115845b0c1a 0x161c0cd809d085e 0x5432086f30062) (w 0x162c1d98c9712e2 0x251c01d812103b6 0xc03840158006 0x8b479f82248063)) (q (w 0xc418a82c306ea 0xdf2022c00303b6 0x6dc0a4834b0a06 0x36406d87311342) (w 0x179c52987d30f92 0x25b424f8ae31b0e 0x2044438511008a 0x23dc4a380151236))))) (q (q (q (q (w 0x4844b281db0622 0x376a00ac0030076 0x15a44228389075a 0x147446a89711ece) (w 0x3ac53b404b8242 0x4840258ca500e3 0xf9c1c4803b0802 0xc00a831503b6)) (q (w 0x257401b86bc8097 0xde00a83150096 0x1d5458f8ac70551 0xd840a4909b028a) (w 0x23dc07580710e4e 0x100409082dd0622 0x42744b283890097 0xec2008bcb03e2))) (q (q (w 0x4dc355407792ba 0x19bc33984bb149a 0x23dc4d789b70e4e 0x100409082dd0622) (w 0x5dc12e408d86c6 0x7441518a0f0bf6 0x38449187450eb2 0xd8c11789a1011a)) (q (w 0x10045e581f100ee 0x23dc2c5895d213a 0xb744b689650622 0xc01d8121006e) (w 0xa9c3088e0480ef 0x21142e1872d0946 0x1bc2e8805f0292 0x98c0f28203044e)))) (q (q (q (w 0x17cc22d860d0746 0x66c04e80670456 0x4840ed80770b0e 0xc01b896d0076) (w 0x16bc037826c806f 0x17e39387970292 0x18444b885251a29 0x2d4c04a8d5d06fe)) (q (w 0x7b402f899501d6 0x4844ae84011796 0x246c022896d0016 0xec0ed8015006e) (w 0x3f3c165400b8006 0x21a00ac39d0a82 0x1f2c4d089951526 0x81c4f587c90f8e))) (q (q (w 0xc04540378802 0xdd402e80608077 0x159a022c22d044a 0x7fc1128431050a) (w 0xc54161804480bb 0x11600181db0062 0x14d42b3803f0445 0x7fc1ac81db073e)) (q (w 0x101c433405f8006 0x19e001800b120e 0x2ac01c82850671 0x17c18a891b12da) (w 0xd2c49b840100ba 0x76c1ac803105da 0x241c066895d03b2 0x2e00180670016)))))))) (q (q (q (q (w 0x37ec2ce40398a9a 0xc22f830907e2 0x1f3c14c821080bf 0xfc10540679826) (w 0x7a01fc0e90a6a 0x76c205834b0716 0x1184000885f0a32 0xc00584e90ad6)) (q (w 0x5440338848803f 0x1524432805f093e 0x214c2b5801f10d2 0x76c20584610002) (w 0xecc01c84e90a32 0x1c200fc0030016 0x4841c581292092 0x94c158820a80cf))) (q (q (w 0x1f3a03bc00305c6 0x84414c82c5166a 0x252403b88891826 0x13a420580010a92) (w 0xc403083b30072 0x2c28c837503b6 0x1e2c58040878006 0x514609872f0422)) (q (w 0x21c02f80d902a2 0xd2c000812100ce 0x76c20584e9003e 0x2c28c83b30072) (w 0x1dc43940678006 0x9142978905014a 0x160403a408b8802 0x133c24f88730456)))) (q (w 0x21c02f890502a2 0x23fc47d84010116 0x13a4030801f00ce 0xe4018840b06ea) (w 0x447b81db0a32 0xfc0030016 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,53),(2,104465887019183),(3,596759038729728526199278665860),(4,19949194611137382822494212),(5,2031845),(6,136904297988160),(7,8560127016500154392628),(8,9372026979809328111644),(9,124826276812129276138823702),(10,69822679556104),(11,132506252427473),(12,1116993321425576033),(13,9445881516150925041857),(14,136904231297120),(15,15369420865),(16,127555161342088),(17,1144051203006005272),(18,72544035498892559488131097),(19,4169428084752600547382),(20,1121521658252230680),(21,9799082121),(22,8458044611211885939178449555259421),(23,15053020599040051101762),(24,1343635),(25,4685981958111746572348),(26,8620336076295583279408703058051138),(27,279806489213181894434184437782),(28,1876184),(29,140202833617041),(30,68916889231285581740482612),(31,8560158548844170240052),(32,120960776290437),(33,945824577910272758283002896423),(34,16175112385),(36,3468280650071422345223),(37,2150190453282502066001172081352710),(38,11806488226453558624273),(39,1144014368494379062),(40,17047003262),(41,127554354995209),(42,8855473106453068243008),(43,508966138433806415),(44,27985141789),(46,1044939029681045639),(47,8855482116400901030036),(48,9798992004),(49,11611185204),(50,136349979189344),(52,62129319977015),(53,2150158270771006118225883240243206),(54,12953264180),(56,2582836938384003751958),(57,9187491958686657019958),(58,2089330854743224908195259549458457),(59,8892375582556409798791),(61,9731907719),(62,10268778631),(63,1121528256127303704),(64,12953354397),(65,10268778629),(66,10268844169),(68,140200686117041),(73,9372026979811744030784),(76,486424497910898710),(84,103366039732276),(87,103364361756724),(98,97867541938228),(101,572019281593032729),(103,463924094241873949),(115,103366039601204),(117,1860025133172187158),(121,188022797033479),(123,10000425012),(125,106115557072948),(127,138001326964788),(129,10268876852),(132,12013690932),(133,10000310324),(137,100616522317956),(139,17181909221),(147,21103786607845172909191965181984776231),(148,4685909879624235933718),(153,8560325178182092259462),(156,104465886666804),(160,1878063173798952996),(168,10537312308),(170,4685936918814521745433),(184,69825901109273),(186,86441664509200697686990870),(192,990899681168097332),(193,38387195256960555451662360),(195,106115556941876),(198,9445881489757880590388),(199,1715962174986035298),(203,16175145191),(218,55011880726109111991148598),(219,103365100077108),(220,16712081561),(222,138003474841748),(225,876646),(230,314470321470415540720478199869),(233,11074052148),(236,12282388532),(237,15369281588),(239,140204444491929),(247,59380138205264),(250,7464679435843839591967668968980496),(251,1589832797647241252),(252,12282355879),(253,11745419399),(255,12282290311),(256,15503646887),(259,53332421091350),(261,8560127016499953066036),(264,8560325178182897877156),(266,11208532105),(272,128103373414452),(273,96768164659336),(278,127555161325704),(287,15100780697),(288,1157562001888428096),(289,1878091761906917436),(290,69826572509281),(293,12483674284),(295,12550823988),(299,484580037223544979833145699940831389499438),(300,1657386790648389669),(301,4685968444011913338905),(307,7748515290158765678644),(308,16712081633),(321,572016532612694076),(325,436900847076032534),(335,1612358493171146850),(338,1860148281226281014),(340,14648255082227222913033),(343,11879702673),(344,16174686383),(347,12953460909),(348,11879686289),(350,97866803060797),(352,12953460881),(353,16174817457),(354,16174686353),(355,572019281996062799),(356,103914923008052),(357,153935319080968),(366,35738087776278),(368,103366375276596),(370,100616321007668),(371,1153054008711503924),(373,53802659718060205822148660),(374,125906027847732),(379,972892981387534388),(380,97868145918004),(381,136896043286552),(386,7084410009700300652596),(390,97868213100596),(393,869299743725125656),(395,84672462872628),(403,4686022490508124471375),(406,16174760113),(410,100615582834820),(413,100616321081396),(415,6510305350),(416,508960090381402120),(418,123709689569425),(420,188021991923734),(422,1144014920733589556),(423,2150098845719558013830939430526982),(424,1842030526073380910),(427,106115557154868),(428,125906699345972),(438,4685909894467978453021),(439,1085495065156059188),(440,103366039642164),(441,10331293653151451889684),(442,127558717841460),(444,9187505484881386831924),(450,990907379897016372),(451,12617670708),(458,1148524020133584948),(464,140200686117036),(472,1144019321397625006),(481,81922609283096),(484,23623114829),(493,881516675298209404273119379460),(494,123709756219444),(496,8892344059556766269576),(497,137999716352052),(506,116009483796532),(508,125358017388676),(517,8560320693825529217076),(519,572019281996062812),(521,76774574895770362650345524),(522,8117490733720444018833),(523,100615582687284),(527,7047507517102942773384),(528,990910679371456564),(532,15053020595190753755202),(536,127554490237064),(544,1121528813736173784),(546,14021110830164813267021),(551,2292174755704676234238833057022001),(560,16711983257),(562,792729752691605639),(565,311994743623349217923564748808),(581,463926293466374182),(588,1878056575118319633),(589,140204444524737),(598,140204578291884),(627,1026939474309972100),(641,1787965337627672585),(652,16712016101),(655,22951976985),(661,13245041498340280549398),(666,106115557081140),(673,77380661420819881385214124),(676,17114800369),(681,188022797156377),(688,103366375186484),(690,1153045212618539165),(693,15033171992),(699,16712081641),(702,140200551833772),(708,15436906723),(712,132506654728328),(715,1603343596529418276),(727,12102181084233474818073),(730,16712081601),(732,2924887),(740,819690320177823768),(742,1026875694917255192),(744,131951194415241),(749,136349911621725),(750,106115691372716),(751,188024743313430),(753,9445818460806795747517),(755,6510206998),(757,292764215570276360),(758,3984951637365066612804),(759,69826371182689),(769,4169459612149284053069),(805,106115154288692),(819,633898146602546534286789836975),(828,1878068121400131634),(890,4685896368825488080944),(895,16712007833),(896,124824616366434476418564115),(898,1842008532686258180),(901,137454121574547),(920,3547417),(927,3547423),(935,3350823),(936,262472305979671133941301526556),(937,14499618272979467206722),(939,14942340130748496445506),(945,3350833),(957,3547447),(966,3547457),(974,3481929),(979,14610298737421724516418),(987,4169279426377646481416),(1004,193520556818509),(1007,2924897),(1011,3449191),(1012,3481959),(1016,7261414632850921361004237221888066),(1024,3481969),(1036,1116993323170717828),(1077,175930383802428),(1101,549492487161913373),(1104,572019281861468189),(1113,17114800353),(1125,9408969986661927780404),(1130,1040439),(1147,1491011),(1163,13577312604387119865903),(1173,4685981958111746375745),(1201,12618144956901021376537),(1216,210015244501054),(1219,3416421),(1226,3383639),(1227,2810185),(1228,3383607),(1232,3416445),(1236,549494686386733133),(1239,153935319080980),(1246,13023973324872827199510),(1247,12655038443398636167190),(1251,3383679),(1254,4685981958111746293808),(1258,188022998482969),(1266,67964530076134675750636250732641624093),(1269,193521630584861),(1275,3514721),(1276,4685981958111746310204),(1285,226505905651741),(1286,1720444882952658999),(1287,1711429986982141981),(1288,4685909879623900332057),(1318,3383655),(1325,436899745551015961),(1327,65287455004398081054048273),(1332,572019281996062785),(1334,3121509),(1338,2951794317512816099336),(1349,3449175),(1351,188025012019291),(1359,1441221704109449264),(1364,32039596730626465721270276),(1375,226507583488060),(1378,3514711),(1381,14130777974245820211224),(1413,1585329197751713809),(1414,77380144857964065150337196),(1415,208919893852252),(1436,4169450602750603296816),(1442,15237582613718174720022),(1443,4169256928720676110353),(1453,2398346971949840908308),(1459,23623114832),(1468,360326454774513672),(1469,53331683229718),(1486,14093884496544566927454),(1490,16711950529),(1496,10201784453),(1504,3984951637364395507720),(1505,1878060425020145700),(1509,463909248217432089),(1511,4685981958111746293798),(1547,131403921899695),(1549,1612349146651205670),(1550,12215050373),(1554,100617260679231),(1557,196819494412326),(1569,2251609936497299083896645445173292),(1570,69823350931504),(1572,819740898450972726),(1574,1035913683047817277),(1576,25636626494),(1579,124831036756731552424574998),(1580,572010485298987070),(1582,8818548026581495365654),(1594,1711437684973281340),(1595,1148550411634614491),(1599,11252991316006586122306),(1610,1878060425019949116),(1611,572010483352526873),(1616,572013784102199318),(1619,508962289740382268),(1623,1878056576125116461),(1624,1477236207812550661),(1631,631422266376505428678762954924),(1632,69825498677308),(1637,1657386792057962544),(1650,4686022494356415168604),(1656,195719848542285),(1657,3468280650071422443539),(1658,130307430326404),(1669,549498534677430301),(1670,193520556818449),(1671,227057674805313),(1675,140204444491992),(1678,140204444418241),(1690,62129319976982),(1698,436900847075950614),(1705,3984789487985929674774),(1720,227055661228087),(1723,9408965514402811355326),(1724,1477242804748099601),(1726,235304011939902),(1728,1477242804882317329),(1729,1603340847884836900),(1731,6510305302),(1745,53332488634423),(1766,572019281861550140),(1770,8523358268),(1775,1720444883153985591),(1782,1711437684973281372),(1783,8302007694811383079048),(1787,11437553318590417354774),(1798,17181909145),(1806,188023401234454),(1810,1603343596529541197),(1813,7010587004604886327390),(1814,9408924972660920205478),(1817,108209708004949294739537926),(1826,463926293264908310),(1848,1787965339640979460),(1849,188025011847193),(1859,1720444884228038718),(1862,9408965514403885097150),(1874,47153641555681391724101660),(1876,1860056472005361726),(1885,54500498012690629584539541415739326468),(1887,1711434935388610605),(1888,208914457567291),(1894,11806335077677747380245),(1899,1157565304919687264),(1900,130869245464507622292094995),(1913,188021991727111),(1952,136349105725449),(1958,8486321998865147633718),(1960,4169419078103302979652),(1965,13208377720165357772847),(1977,1612358493171146853),(1979,262470492037476332790977060868),(1985,1878091761571389541),(1992,8523751527),(2049,125358352932996),(2067,188025011920918),(2085,423374102791921684),(2089,53332488495159),(2103,1143996227424518168),(2113,255045270354460627693520470041),(2125,153933305790469),(2126,56628540022791)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722759 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x19e001851d0841 0x2c230804510a9 0x9140114087803e 0xbec23088550936) (w 0x2c043807f0016 0x282c43a4023803e 0x102c29780770026 0x244c01c891d00c2)) (q (w 0x1142a4803106ea 0x48400f800103b6 0xc00585d30046 0x246424d896e8027) (w 0x2f2c0298a7480ef 0x10040128077093e 0x8c090801f0002 0x102c02f815101b2))) (q (q (w 0x76c28c80390026 0x902029c0030016 0x54408b8053004a 0x146401c840b00be) (w 0x7c005800103b6 0x4e00180130046 0x13a4030803f121d 0xe4018840b06ea)) (q (w 0xc00581db0a32 0x23d2009c01f0026 0x8e00f8013008a 0x2414122849b1211) (w 0x23d400088ff0046 0x7e005801f0026 0x110468b804f1209 0x23fc00f88fb09d2)))) (q (q (q (w 0x4e00580010026 0xd64018805d00c1 0xc0ec82ed03b6 0x3092005c00b0a32) (w 0x2c009401f83da 0x4e00180a88017 0x39a011c0030189 0xc07d40258006)) (q (w 0xfe00181b68073 0x3da022c00302a1 0xc085404f8006 0x176001810880a7) (w 0x93a02fc00303b1 0xc16440778006 0x22e00182e0810f 0x14d2046c00305c9))) (q (q (w 0xc17b408f8006 0x25600182f88123 0x232a04bc0030609 0xc01e409b8006) (w 0x260018008807b 0x4e204ec0030619 0xc18b409f8006 0x296001833a8143)) (q (w 0xd32053c0031d49 0xc83740a98006 0x2b600183708157 0xe12058c00306f1) (w 0xc13340b38006 0x2e60018386816f 0xf0a05dc0030729 0xc17540bd8006))))) (q (q (q (q (w 0x30e00183e2817f 0x104a062c00307e9 0xc32540c78006 0x33600183dc8193) (w 0x61a068c0030205 0xc0c640d38006 0xb6001802c81ab 0x3fa036c00300d9)) (q (w 0xc0e940d78006 0x18e001806281bb 0x158206fc0030441 0xc05740e38006) (w 0x396001836e815f 0x602073c0030415 0xc17340e98006 0x3be001835681db))) (q (q (w 0x3a078c003082d 0xc2e6400f8006 0xe00185c881eb 0x92a07bc0d30049) (w 0x2241ea40f980ee 0x1b8406981a70aca 0x1b4431a84ac8113 0x22a07dc3a10da6)) (q (w 0x9207ec34b038e 0x6140af40ff8696 0x13c02980608203 0x14c06e8022809f) (w 0xef405a81488207 0x26f43c187270aba 0x88a05ac38b168a 0xfa082c2b700c6)))) (q (q (q (w 0x2f4030810781ba 0x18c10840bd8172 0x18402981068213 0x3de02280f680a7) (w 0xf22029c0b900a5 0x13a05cccf10fbe 0x254a083c32903fe 0x14441b6410b8016)) (q (w 0x2b2c6ef410d910e 0x246a088c10b1236 0x272088c11102aa 0x65c2c880e501f2) (w 0x214686884481cb 0x20b44fb810d01ca 0x14bc48d895d141a 0x3e6088886712da))) (q (q (w 0x1f64813846d18fd 0x26f44df855d0556 0x4a405a825104f2 0x246c508825b0716) (w 0xc4447b852f12ca 0x60a05ac0f90242 0x7e419580f986fe 0x284089410d8a5e)) (q (w 0x27404b833d0656 0x25419a810d0496 0x17c06880f101c6 0x2c483895310ce) (w 0x3740418430812b 0x8040cb83291032 0x241c02f809512ba 0x25605a896d10ce)))))) (q (q (q (q (q (w 0x136c67a90030ccd 0xd2c660850509e2 0x11404e80250562 0x221c005805f0206) (w 0x25b448d89071136 0x25409e86970dde 0x25629786b3016a 0x214c02f80f91c55)) (q (w 0x4297885d10be 0x2862bb86ff0016 0xc94562837f1af9 0x27408781f909ca) (w 0x23f402f80a90802 0x2c02286b31296 0xa942f98abe816b 0x1234308874f0cca))) (q (q (w 0xc9c84185ef005e 0x23dc48088ff0b06 0xbe66086970a5e 0x31c05b85f3000d) (w 0x841bf805b0506 0x2a40fc8c17064a 0xac41a58cc1005e 0x1acc081809d004a)) (q (w 0x14bc05a8045027a 0xcfc0e640078016 0xcb4200802f0bde 0x17c03b88f711fe) (w 0x405a89a9000e 0x1e29786970aee 0x2c4a580cf10f9 0x11c3f38e32805f)))) (q (q (q (w 0x2604027874d1052 0xcfc1bf80970eae 0x100471583270b06 0x226c43b887f1102) (w 0x6d402f802f1352 0x1a5c000852f000e 0x2a3c7bb40078142 0x2a2c2228cb109ca)) (q (w 0x20a440a87970f8e 0xdfc30e89811d52 0x17c2008e2b0bde 0x242c48a88f51226) (w 0x14bc05080071222 0x1e00586970002 0x205437a8ebf0555 0x10a4754876306a2))) (q (q (w 0xcfc1bf861f0942 0x17bc84180b9064e 0x383420088651c56 0x2414378858300be) (w 0x25844a8895b1232 0x14bc35980071262 0x235434b80950002 0x1b443340078016)) (q (w 0xcc41b58c42805f 0x26a462c8ce50516 0x14bc28882071a8a 0x37427340958d2e) (w 0x2c040804501ee 0x221c08d8094812f 0x25c49a896512a6 0x1c036802f09e2))))) (q (q (q (q (w 0x8e408440a18016 0x18441618577161a 0xbec00083110bde 0x2d600586e50766) (w 0xc02f83131c55 0xbec03f80f5016a 0x2c03683b30a5e 0x33c46588aa880ff)) (q (w 0xb544c3879d0cf2 0x7cc07b87b50f72 0x391444289631942 0x256c04a84010b06) (w 0x484297896112a2 0x2c34b831111ee 0x28403f80010b6a 0x18c2ee407f800e))) (q (q (w 0x17c0778e2b0116 0x16d44a8890512b6 0x1fc00580010a5e 0xfe2003c0070142) (w 0x141442280b3082a 0x37b458580af0d0a 0x26844fb834b057a 0x209c4168283110e)) (q (w 0x246c506838b1136 0x14bc433810b0bea 0x246a03fc00b0d2e 0x1fe003807f192e) (w 0x1fc0038019120d 0x4122894a8033 0x27c027407f8016 0x914706885e813f)))) (q (q (q (w 0x325c02a40a18002 0x1bc400c80010142 0x15635980070c82 0x71c2ae834b03ed) (w 0x17c052849f004a 0x44022824511fe 0x1acc03f80931136 0x1a5c00086410a5e)) (q (w 0x6600c800700aa 0x221a02ac2af0041 0x25c0858965012a 0xbc090806d09e2) (w 0x24e18888f70032 0x241c0648d0b110d 0x14bc049810b0bea 0x24e34b8019000e))) (q (q (w 0xecc065824505f5 0x40648f4c812b 0x1fc2fa8d0b0022 0x1a5c320852f0d66) (w 0x1c04980950002 0xd3c4d740078032 0x1c484e872703e2 0x48420080eb1796)) (q (w 0x3ac021831a8023 0x15ac0908999138e 0x3a00cc38b000e 0x14c012802100ee) (w 0xa641a580d900de 0x2a7c1dc81450292 0x243c1c5856b0242 0x1c9c3c18577000e))))))) (q (q (q (q (q (q (w 0x243c000893f0032 0x2a2007c697000e 0x21aa00cc05f020e 0x43c0a280d901fe) (w 0x343c3c187270032 0x449f856b0d66 0x3c47d805f000e 0x1c4a2890f128e)) (q (w 0x16d40038946801f 0x3e0038945001e 0x271c60d801f1d0d 0x449f8613149a) (w 0x23ec02f800f127a 0x2c003894711aa 0x31d407e8d82803f 0x23ec00f88150fae))) (q (q (w 0x251c000893f11aa 0x1c49e800f0bea 0xd8c6ea40078016 0x7e1348006801f) (w 0x1c11f800f110d 0x86433806d1236 0xd8c0128045110d 0x17c6ea80438696)) (q (w 0xec203fc8d5120e 0xf841e983d50522 0x540378f41035e 0xb0c37486b30622) (w 0x3b44834015800e 0x1fc48d86e9002a 0x21d200ac0070042 0x2452010c84900da)))) (q (q (q (w 0x52037c86100da 0xbc48d4015803e 0x8fc0078884803f 0x25b2007c015000e) (w 0x5c44ad402f802a 0x5400788650002 0x2e94003400f805e 0xbc00a800f1232)) (q (w 0x30200ac8a1001f 0x28c0d58345010a 0x1340cc8299107e 0xd8c2a0812d188a) (w 0x1e3411f80cd10fa 0x1c743882f0e7e 0xe2c4a980011296 0xa7a017c00b001e))) (q (q (w 0x21740908df70cea 0x20a43bd87e7005e 0xe2c4a58e87105e 0x3c4a988fd0002) (w 0x29a4007402f8016 0x373203fc02f009b 0x217c11f8093989a 0x256003800f0002)) (q (w 0x8fc44388a1120d 0x1c017800f10ce 0x28403f80948143 0x2354483407f805e) (w 0x165c5368c74812b 0xfa401281c70696 0x19c26d8685018a 0x13a4007851d008a))))) (q (q (q (q (w 0x31346a94067800e 0x17d41c58121009a 0x49c4fc40a1801e 0x23fc5e789cd1256) (w 0x19c0508c491202 0x3c03f80950002 0x3e44007402f805e 0x19c00a887e80ff)) (q (w 0x254000807f1296 0x3c00380730016 0x22a00ac095005e 0x2e741a588271f06) (w 0x17d434b80150066 0xbe0058953001e 0x31d2019c0ef00a5 0x20ac214875113ca))) (q (q (w 0x180c29c89a10ff6 0xbc3f28a4d0fd2 0xb1c2c18f73081e 0x259400385510c26) (w 0x254c2fa8697126a 0x1d42017c00b001e 0x147c0ba83fd1c4a 0x31d46f685531ce6)) (q (w 0x1cfc4c389a11516 0x150441788271052 0xcd41bf886718a2 0x80400c8325021e) (w 0x1acc081802f12ba 0x259402f80070aa2 0x540078953126a 0x3e444a540158016)))) (q (q (q (w 0x2c00a8001001e 0x19c0268092805f 0x54000800f005e 0x1c7c8800c805f) (w 0x1e0178015001e 0x2c05680af09cd 0x412c3c18ecc801b 0xe242988a5b1ae2)) (q (w 0x33cc84d8008801f 0x3c6b8904b0e4e 0x354a004c1210a62 0x414a007c96d0bea) (w 0x7c412b40158bb6 0x1c42f387d70d4e 0x414c2458d8705ba 0x160c09683891ae2))) (q (q (w 0x259408588f70802 0xbe4338065120e 0x241c096838900e1 0xbc44383630802) (w 0x4274008804a805f 0xe242008bcb03e2 0xbc4b288f70023 0x1edc235402f920e)) (q (w 0x12e003840100f2 0x136030809b0e15 0x1602f83ab0009 0x22a026c04f0099) (w 0x16c2be8063083e 0x1340ff8329064a 0x1402f8103013a 0x16240178971000b)))))) (q (q (q (q (q (w 0x2c00383b30b4a 0xfec0968b7a805f 0xc425082151c5a 0x1f40428061108a) (w 0x241c4b880e50106 0xbc4ae819710ce 0x564838015000e 0x13846658e25089d)) (q (w 0x26844ca88011d82 0x1f243e387cd130e 0x4b42988b670bce 0x13624f85f503de) (w 0x241c4a9896511ee 0x56005801512da 0x35c439380490595 0x54004c5310012))) (q (q (w 0x3200ac8f7120e 0x1b7400b86cf0bc6 0x13ac06881970c4e 0x2146f74049819a) (w 0x19452f884480cb 0x1244b6800d0696 0x8fc06884eb0136 0x25c44a983b310ce)) (q (w 0x544a3802f12ba 0x17aa024c0070016 0x19a414c82c51e82 0x189c36e8c77002e) (w 0xbc4ae8907032e 0x12400a894712e2 0x1a140214017800e 0xd2c42281a5007a)))) (q (q (q (w 0x4844a9800f168e 0x241c024801712da 0x2c00a89470a3a 0x262007c9070712) (w 0x484007888706c6 0x25b448385f50092 0x3e0058953002e 0xcd4041841f015d)) (q (w 0x18402d841e802b 0x5e02f80310026 0x15f403180151762 0x561008329064a) (w 0x3c02f897112ba 0x6e4007c007005e 0x56a017c00710d2 0x15b4378403d89da))) (q (q (w 0x31434780b10082 0x14405584ed02be 0x2c434800f0766 0x1bfa017c02f000e) (w 0x21a4017804181be 0xf2017c007001e 0x1a44a8403d81a2 0xd2021c00b11fa)) (q (w 0x38743da87b90282 0x71c2f38d870172 0x307405884b9018a 0x160c068810f11ee) (w 0xd2c021800b000e 0x256a01ac1df003a 0x252c4ab88ff009a 0x13b4006801d006a))))) (q (q (q (q (w 0x152447b800101a2 0x2c007802f03be 0x3c020800f007a 0x4034885e803b) (w 0x74432885b10a6 0x22cc007802f0a92 0x15200ec02f001e 0x374125806103f6)) (q (w 0xbe03b805d00c6 0x8b40fd82610495 0xbc01f81330862 0xbe00080bf00ee) (w 0x4c06c834b16b5 0xae412580770046 0xac1118299055e 0x12c5e5884703da))) (q (q (w 0x14401881210802 0x4484895f12aa 0x1c00e88f7001e 0x23dc00440238016) (w 0x14c40134009803a 0x400488ff120a 0x3c011854911ee 0x24fc4a080108013)) (q (w 0x400488b311f6 0x3c011801d11ee 0x25542a489508013 0x27a008c0070016) (w 0x64081808d002e 0x1c004805f00a2 0x42c483b3000a 0x260058009001e)))) (q (q (q (w 0x25a007c00712e1 0x150a00bc06d09e2 0x20433f801980c6 0x1fc200ec0f701a6) (w 0x1f1c6788557091e 0x26544c380590fd2 0x14c44ea87b50f72 0x254c2c184010047)) (q (w 0x9e00580070a22 0xe403180e700a5 0x25740cb8cbf047a 0xb0c00b8887004e) (w 0x2400f891b12da 0x2c2a888f7001e 0x200448b802c802f 0x2ce43e487cd195e))) (q (q (w 0x17d4013c9eb0a22 0x4f42788097110e 0x25944a9801f1236 0x242a88017093e) (w 0x3d0423540178016 0xec00d895d0232 0x241c4b689471dae 0x244a9801f1236)) (q (w 0x1c00b88f7001e 0x283c016401b8016 0x71c01f402b9342 0x10045bc402d8696) (w 0xc642280790946 0x3bcc1a4806b0285 0x1e5c3398731132a 0x1e46bc858f0f42)))))))) (q (q (q (q (q (q (w 0x12f438040358242 0xff43ce8ebb05be 0xdcc53a87270e5a 0x211403c895312ca) (w 0x3a201ec00b0242 0x36428281790486 0x2f0c01686b08083 0x3644d085f50082)) (q (w 0x149401c80fa805b 0x265402380f300a6 0x3aec21487970e0a 0xf6c4cb85ae8073) (w 0x36c01c853f07fa 0x16401a83ed007a 0x1e425185f512ca 0x246c090803112ba))) (q (q (w 0x261c0078009003e 0x2c42289530932 0xfac1fe8038806b 0x360428f80db01c2) (w 0x1e643da81431af2 0xc44ae80350e52 0x221c25180790242 0x1b8401d8089108a)) (q (w 0x7c48d8907128e 0x5c00d896512a6 0x2c007800911ee 0x5602f8014802f) (w 0x1400dc0bb0065 0x3c00b80150b12 0x37c080400f8016 0x13b437f800d09b6)))) (q (q (q (w 0x360a006c045001e 0x12e40e38e1d0b72 0x244c48884d901d2 0x2c004800f0002) (w 0x5e03c8340802b 0x1fec6c1825903e9 0xbc3448c570fae 0x135c00b88390ba2)) (q (w 0x2fc33f868500ba 0x3442a80150a0a 0x1d4c3d387611ce2 0x3d441f483eb07da) (w 0x114200805703de 0x244c2c189151216 0x24442fa849f0002 0x152448c890f11ea))) (q (q (w 0x1c004800f123a 0x1a1405f400d8016 0x244406884ed0122 0x152448c80011226) (w 0x1c004800f123a 0xdc42a40158016 0xfb43d38e71002a 0x7bc7a883e907d6)) (q (w 0x21d4288840100ae 0x245448585f5001a 0x244c47a89110b06 0x152448c849f0002) (w 0x24487800f123a 0x1624002800b000e 0x24007891d0002 0x2474459800b000e))))) (q (q (q (q (w 0x16003800f0012 0x3600285b5001d 0x1f1c0158a4d1eb5 0x25bc28889eb0f92) (w 0x160c4b48909001a 0x2224000895f12aa 0x3c00280510102 0x22a006c00b000e)) (q (w 0x14028800d01de 0x360038949000e 0x1b6c07b80770039 0x6200ac00f000a) (w 0x9401f80d700ee 0x5e00780050db6 0x3c6bb8c5d1d19 0x14440114019800a))) (q (q (w 0x160c2008015110a 0x44432895b128a 0x342a4806d0002 0x1c47b8005001e) (w 0x252c09080368023 0xa447e893d10fa 0x23dc0008009129a 0x2c0068015001e)) (q (w 0x1c1425e8da28017 0x8428880bd008e 0x329a00ec009002a 0xfb4214801d0696) (w 0x15c0f785ed07d6 0x17d420085830a22 0x1bc00182fb0042 0x5400788f70012)))) (q (q (q (w 0x1d40534003893e 0x100469a810f0242 0x5447b80090b06 0xe0038003093e) (w 0xc0e1802710fd 0x3c000849f0bea 0xe005800d002a 0x360453a802d0f31)) (q (w 0xf0400c400780f2 0x260028017037a 0x1ef416f84bd1db1 0x36453a82a90a06) (w 0x1c41e80d50012 0x21ec36d85ed07d2 0x1b442d8121002a 0x24fc00284010b06))) (q (q (w 0x3400785f50002 0x2f043da82a8800f 0x241a583e9192a 0x262008583002e) (w 0x7b416a852b1855 0xe8403181050026 0x1436d83cd06fe 0x21c2324013801e)) (q (w 0x13c03d8013011e 0xb0406a80090027 0x1e9c00384a3107a 0x24fc4a086db00ae) (w 0x1b442d81210002 0x142c28285f5000a 0x3c00a887b0a26 0x6f462b4007801a)))))) (q (q (q (w 0x29d43cb83e901b2 0x128c03c8d810bda 0x2c3a004c4010b06 0x26844ca80170bbe) (w 0x243cc8797099a 0x3c68e86db1b02 0x262fa8401000a 0x1a54061818f0d5d)) (q (w 0x5c1a583c10032 0x3540098583000a 0x1c004883d0582 0x216c09084010bea) (w 0x2c00188fb127e 0x3436d806d0002 0x4447b800f000a 0x400d80048003))) (w 0x3c0028ba5001a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h16 h20 h28 h36 h43 h44 h52 h58 h59 h60 h62 h64 h79 h92 h106 h122 h123
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722759 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3829,(R u1 Z3 1),(R u1 Z3 1)⟩,Z971,(R u43 (R u36 Z1773 36) 43),(R u62 Z2773 62)⟩,⟨⟨Z179,Z3955,Z179,Z179⟩,(R u21 Z1145 21),(R u101 Z1995 101),(R u121 Z2942 121)⟩,⟨⟨(R u106 Z500 106),Z4059,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1319,(R u101 Z2311 101),Z3323⟩,⟨Z708,Z1554,Z2488,Z3613⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3879,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1031,(R (R (R u36 Z1844 36) u44 44) u52 52),Z2829⟩,⟨⟨(R Z298 u69 69),Z3992,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1196,(R u36 Z2029 36),(R u121 Z3144 121)⟩,⟨⟨(R u43 Z522 43),Z4086,(R u43 Z522 43),(R u43 Z522 43)⟩,Z1379,(R u106 Z2373 106),Z3412⟩,⟨Z816,Z1583,(R Z2592 u122 122),Z3660⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3913,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1065 85),(R u37 Z1906 37),Z2859⟩,⟨⟨Z404,Z4016,Z404,Z404⟩,Z1225,(R u121 (R u106 Z2100 106) 121),Z3239⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4135,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,(R u85 Z1484 85),(R u43 (R u15 Z2401 15) 43),Z3488⟩,⟨(R u85 (R u65 Z868 65) 85),Z1635,(R Z2644 u123 123),Z3742⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3934,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1104 85),(R u101 Z1940 101),Z2906⟩,⟨⟨Z470,Z4036,Z470,Z470⟩,(R u121 Z1265 121),(R (R (R u43 Z2193 43) u44 44) u59 59),Z3300⟩,⟨⟨Z618,Z4154,Z618,Z618⟩,(R u62 Z1515 62),Z2464,Z3546⟩,⟨Z927,(R u101 (R u65 Z1692 65) 101),Z2700,Z3783⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3833,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z981,Z1810,Z2795⟩,⟨⟨Z247,Z3960,Z247,Z247⟩,(R u85 Z1159 85),(R u101 Z1999 101),Z3095⟩,⟨⟨(R u106 Z504 106),Z4064,(R u106 Z504 106),(R u106 Z504 106)⟩,(R (R Z1337 u92 92) u122 122),Z2333,Z3330⟩,⟨Z719,(R u15 Z1559 15),Z2537,Z3617⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3883,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1039 u92 92),(R u37 (R Z1888 u5 5) 37),Z2838⟩,⟨⟨(R Z323 u5 5),Z4002,(R Z323 u5 5),(R Z323 u5 5)⟩,(R Z1203 u20 20),Z2046,(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,⟨⟨(R u15 Z529 15),Z4090,(R u15 Z529 15),(R u15 Z529 15)⟩,(R (R Z1391 u92 92) u123 123),Z2385,Z3433⟩,⟨Z820,Z1592,(R (R Z2615 u52 52) u59 59),Z3668⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3918,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1073 85),(R u37 Z1910 37),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z429,(R Z4020 u20 20),Z429,Z429⟩,Z1229,(R u106 Z2152 106),Z3251⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4140,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,(R u85 Z1493 85),(R (R Z2430 u79 79) u107 107),Z3500⟩,⟨Z901,Z1648,Z2675,Z3759⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3939,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1109 85),(R u37 Z1959 37),Z2910⟩,⟨⟨(R Z481 u42 42),Z4043,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u121 Z1277 121),(R u106 Z2261 106),Z3310⟩,⟨⟨(R u15 Z631 15),Z4160,(R u15 Z631 15),(R u15 Z631 15)⟩,(R u62 Z1519 62),Z2471,Z3566⟩,⟨Z932,Z1712,(R u37 (R u21 Z2720 21) 37),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,Z988,(R u36 Z1822 36),Z2806⟩,⟨⟨Z284,Z3984,Z284,Z284⟩,(R u85 Z1169 85),(R u36 Z2017 36),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u15 Z513 15),Z4071,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1341,(R u62 Z2345 62),Z3339⟩,⟨Z723,(R u15 Z1563 15),(R (R Z2563 u52 52) u58 58),Z3635⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3899,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1048 21),(R u101 Z1892 101),Z2842⟩,⟨⟨Z345,Z4006,Z345,Z345⟩,Z1215,Z2057,(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨Z541,Z4095,Z541,Z541⟩,(R u21 Z1449 21),(R u43 (R u15 Z2389 15) 43),Z3439⟩,⟨(R Z825 u79 79),(R Z1605 u79 79),(R Z2620 u59 59),Z3680⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3923,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1078 21),(R u101 Z1932 101),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u65 Z446 65),(R Z4027 u20 20),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1233,(R u106 Z2161 106),(R Z3260 u123 123)⟩,⟨⟨Z598,Z4144,Z598,Z598⟩,(R u62 Z1504 62),Z2435,Z3517⟩,⟨(R Z907 u20 20),Z1656,Z2682,Z3763⟩⟩,⟨⟨⟨Z146,Z3944,Z146,Z146⟩,Z1129,(R u37 Z1970 37),(R u57 Z2925 57)⟩,⟨⟨(R u106 Z489 106),(R Z4047 u60 60),(R u106 Z489 106),(R u106 Z489 106)⟩,Z1296,(R (R Z2274 u100 100) u107 107),(R Z3314 u126 126)⟩,⟨⟨(R (R Z670 u69 69) u79 79),(R Z4166 u60 60),(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1532,Z2479,Z3572⟩,⟨Z954,(R u106 Z1755 106),(R u101 (R u85 Z2746 85) 101),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1022,(R (R u36 Z1840 36) u44 44),Z2814⟩,⟨⟨Z289,Z3988,Z289,Z289⟩,Z1182,(R u36 Z2024 36),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨(R u15 Z518 15),Z4075,(R u15 Z518 15),(R u15 Z518 15)⟩,(R (R Z1365 u28 28) u59 59),(R u106 Z2362 106),Z3390⟩,⟨(R (R u15 Z749 15) u16 16),(R u15 Z1570 15),Z2583,Z3653⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3903,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1060 85),(R u101 Z1898 101),Z2852⟩,⟨⟨Z400,Z4010,Z400,Z400⟩,Z1220,Z2064,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R (R Z563 u79 79) u107 107),Z4101,(R (R Z563 u79 79) u107 107),(R (R Z563 u79 79) u107 107)⟩,(R u85 Z1475 85),(R u43 Z2394 43),Z3458⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z1629 u16 16) u28 28) u64 64),Z2636,Z3721⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3927,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1083 21),(R u101 Z1936 101),Z2894⟩,⟨⟨Z459,(R (R Z4031 u20 20) u60 60),Z459,Z459⟩,(R u57 Z1242 57),(R (R u106 Z2168 106) u122 122),Z3296⟩,⟨⟨(R Z614 u92 92),Z4149,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1511,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3524⟩,⟨Z923,(R u37 (R u1 Z1666 1) 37),Z2691,Z3776⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3948,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1133 21),(R u101 Z1985 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z496,Z4052,Z496,Z496⟩,(R (R Z1311 u28 28) u58 58),(R u37 Z2287 37),Z3319⟩,⟨Z690,Z1543,Z2484,Z3578⟩,⟨Z967,(R Z1761 u100 100),(R u62 Z2767 62),Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,(R u1 Z6 1),(R u1 Z6 1)⟩,Z972,(R u43 (R u36 Z1774 36) 43),Z2776⟩,⟨⟨Z181,Z3956,Z181,Z181⟩,(R u85 Z1156 85),(R u101 Z1996 101),(R u121 Z2943 121)⟩,⟨⟨(R u106 Z501 106),Z4060,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1320,Z2325,Z3325⟩,⟨Z709,(R u15 Z1556 15),(R u57 Z2490 57),Z3614⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1036 u92 92),(R u37 Z1873 37),Z2830⟩,⟨⟨Z300,Z3999,Z300,Z300⟩,Z1197,(R u36 Z2030 36),(R u121 Z3150 121)⟩,⟨⟨(R u15 Z524 15),Z4087,(R u15 Z524 15),(R u15 Z524 15)⟩,Z1384,(R Z2379 u126 126),Z3417⟩,⟨Z817,Z1584,(R Z2593 u122 122),Z3661⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3914,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1066 85),(R u37 Z1907 37),Z2863⟩,⟨⟨Z405,(R Z4017 u20 20),Z405,Z405⟩,Z1226,(R u121 Z2109 121),Z3241⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4136,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,(R u85 Z1487 85),(R u15 Z2402 15),Z3491⟩,⟨(R u85 (R u65 Z873 65) 85),Z1641,(R Z2645 u123 123),Z3749⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3935,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1106 85),(R u101 Z1941 101),Z2907⟩,⟨⟨Z471,Z4037,Z471,Z471⟩,(R u121 Z1268 121),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3307⟩,⟨⟨(R u15 Z619 15),Z4155,(R u15 Z619 15),(R u15 Z619 15)⟩,(R u62 Z1516 62),Z2466,Z3551⟩,⟨Z928,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2710 21) 37),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3835,(R u65 Z19 65),(R u65 Z19 65)⟩,Z982,(R (R Z1812 u100 100) u107 107),Z2798⟩,⟨⟨Z258,(R Z3981 u20 20),Z258,Z258⟩,(R u85 Z1166 85),(R u101 Z2000 101),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u106 Z505 106),Z4065,(R u106 Z505 106),(R u106 Z505 106)⟩,(R (R Z1338 u92 92) u122 122),(R u62 Z2339 62),Z3331⟩,⟨Z720,Z1560,Z2541,Z3618⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3884,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1040 u92 92),(R u101 Z1889 101),Z2839⟩,⟨⟨Z332,Z4003,Z332,Z332⟩,(R Z1205 u20 20),Z2051,(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨⟨(R u43 (R u15 Z530 15) 43),Z4092,(R u43 (R u15 Z530 15) 43),(R u43 (R u15 Z530 15) 43)⟩,(R (R Z1392 u92 92) u123 123),(R u15 Z2386 15),Z3434⟩,⟨Z821,Z1597,(R (R Z2616 u52 52) u59 59),Z3670⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3920,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1911 37),(R Z2882 u52 52)⟩,⟨⟨(R u65 Z434 65),(R Z4021 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1230,(R u106 Z2154 106),Z3252⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4141,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,Z1500,(R (R Z2431 u79 79) u107 107),Z3501⟩,⟨Z903,(R Z1653 u92 92),Z2677,Z3760⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3941,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1110 85),(R u37 Z1960 37),Z2911⟩,⟨⟨(R Z484 u42 42),Z4044,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1282,(R u106 Z2262 106),(R Z3311 u126 126)⟩,⟨⟨(R Z643 u5 5),Z4161,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u62 Z1520 62),Z2475,Z3568⟩,⟨Z934,(R u36 Z1724 36),(R u101 (R u85 Z2736 85) 101),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1016,(R u36 Z1825 36),Z2811⟩,⟨⟨Z285,Z3985,Z285,Z285⟩,(R u85 Z1170 85),Z2019,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z515,Z4072,Z515,Z515⟩,Z1358,(R u62 Z2349 62),Z3341⟩,⟨(R (R u15 Z746 15) u16 16),(R u15 Z1565 15),(R (R Z2565 u52 52) u58 58),Z3639⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3900 u20 20),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1050 21),(R u101 Z1894 101),Z2849⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4007,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1216,(R Z2058 u100 100),Z3211⟩,⟨⟨Z546,Z4096,Z546,Z546⟩,(R u21 Z1458 21),Z2390,Z3445⟩,⟨(R Z827 u79 79),Z1606,Z2626,Z3716⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3924,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1079 21),(R u101 Z1933 101),Z2887⟩,⟨⟨(R u65 Z447 65),(R Z4028 u20 20),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1234,(R (R u106 Z2164 106) u122 122),(R Z3262 u123 123)⟩,⟨⟨Z600,(R Z4145 u60 60),Z600,Z600⟩,Z1506,Z2437,Z3519⟩,⟨Z920,(R Z1657 u92 92),Z2684,Z3764⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3945,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1130 21),(R u37 Z1971 37),(R u57 Z2926 57)⟩,⟨⟨Z491,Z4049,Z491,Z491⟩,Z1305,(R u37 Z2278 37),(R Z3316 u126 126)⟩,⟨Z671,Z1537,Z2480,Z3574⟩,⟨Z956,(R u106 Z1756 106),Z2753,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3876,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1025,(R (R u36 Z1841 36) u52 52),Z2815⟩,⟨⟨Z293,Z3989,Z293,Z293⟩,Z1190,Z2025,(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨(R u43 (R u15 Z519 15) 43),(R Z4076 u60 60),(R u43 (R u15 Z519 15) 43),(R u43 (R u15 Z519 15) 43)⟩,(R (R Z1366 u28 28) u59 59),(R u106 Z2366 106),Z3401⟩,⟨(R u15 Z750 15),Z1571,(R Z2588 u122 122),Z3654⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3905,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1061 85),(R u101 Z1901 101),Z2855⟩,⟨⟨Z401,(R Z4011 u60 60),Z401,Z401⟩,Z1221,(R u57 (R u43 Z2076 43) 57),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R (R Z564 u79 79) u107 107),Z4102,(R (R Z564 u79 79) u107 107),(R (R Z564 u79 79) u107 107)⟩,(R u85 Z1478 85),(R u43 (R u15 Z2395 15) 43),Z3463⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z1630 u16 16) u64 64),Z2639,Z3722⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3931,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1085 21),(R u101 Z1937 101),Z2900⟩,⟨⟨Z460,(R Z4033 u20 20),Z460,Z460⟩,(R u57 Z1245 57),(R (R u106 Z2169 106) u122 122),Z3297⟩,⟨⟨(R Z615 u92 92),Z4150,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1512,(R (R Z2459 u16 16) u64 64),Z3525⟩,⟨Z924,(R u37 (R u1 Z1672 1) 37),(R Z2694 u100 100),Z3778⟩⟩,⟨⟨⟨Z173,Z3952,Z173,Z173⟩,(R u21 Z1140 21),(R u101 Z1986 101),(R u121 Z2939 121)⟩,⟨⟨Z497,Z4056,Z497,Z497⟩,(R (R Z1312 u28 28) u58 58),Z2299,Z3320⟩,⟨(R Z692 u16 16),(R Z1550 u126 126),Z2485,Z3579⟩,⟨Z968,Z1765,(R u62 Z2768 62),Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3831,(R u1 Z9 1),(R u1 Z9 1)⟩,Z979,(R u43 Z1782 43),Z2791⟩,⟨⟨Z184,Z3957,Z184,Z184⟩,(R u85 Z1157 85),(R u101 Z1997 101),(R u121 Z2944 121)⟩,⟨⟨Z502,Z4061,Z502,Z502⟩,Z1331,Z2329,Z3327⟩,⟨Z713,Z1557,Z2511,Z3615⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1037 u92 92),(R u37 Z1875 37),Z2832⟩,⟨⟨(R u15 Z308 15),Z4000,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1198,Z2031,(R Z3155 u126 126)⟩,⟨⟨(R u43 (R u15 Z525 15) 43),Z4088,(R u43 (R u15 Z525 15) 43),(R u43 (R u15 Z525 15) 43)⟩,(R (R Z1389 u92 92) u123 123),Z2382,Z3420⟩,⟨Z818,Z1586,Z2594,Z3663⟩⟩,⟨⟨⟨Z87,(R Z3915 u60 60),Z87,Z87⟩,(R u85 Z1068 85),(R u37 Z1908 37),Z2875⟩,⟨⟨(R u1 Z408 1),(R Z4018 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1227,(R u106 Z2145 106),Z3245⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4137,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,(R u85 Z1488 85),Z2411,Z3495⟩,⟨(R u85 (R u65 Z875 65) 85),Z1642,(R Z2646 u123 123),Z3756⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3936,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1107 85),Z1957,Z2908⟩,⟨⟨Z473,Z4041,Z473,Z473⟩,(R u121 Z1271 121),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3308⟩,⟨⟨(R u15 Z621 15),(R Z4156 u60 60),(R u15 Z621 15),(R u15 Z621 15)⟩,Z1517,Z2468,Z3563⟩,⟨Z929,(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2716 21) 37),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,Z983,(R (R Z1813 u100 100) u107 107),(R Z2803 u126 126)⟩,⟨⟨Z262,(R Z3982 u20 20),Z262,Z262⟩,(R u85 Z1167 85),Z2011,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z506,Z4066,Z506,Z506⟩,(R Z1339 u122 122),(R u62 Z2343 62),Z3333⟩,⟨Z721,(R u15 Z1561 15),Z2560,Z3619⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1041 u92 92),(R u101 Z1890 101),Z2840⟩,⟨⟨Z333,Z4004,Z333,Z333⟩,Z1213,Z2052,(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩,⟨⟨(R u43 (R u15 Z531 15) 43),Z4093,(R u43 (R u15 Z531 15) 43),(R u43 (R u15 Z531 15) 43)⟩,(R Z1393 u123 123),(R u43 Z2387 43),Z3436⟩,⟨Z822,(R Z1600 u79 79),(R (R Z2618 u52 52) u59 59),Z3672⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3921,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1076,(R u37 Z1913 37),(R Z2883 u64 64)⟩,⟨⟨(R u65 Z441 65),(R Z4025 u20 20),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1231,(R u106 Z2156 106),(R Z3258 u123 123)⟩,⟨⟨Z592,Z4142,Z592,Z592⟩,Z1501,(R (R Z2433 u79 79) u107 107),Z3505⟩,⟨(R Z904 u20 20),(R Z1654 u92 92),Z2678,Z3761⟩⟩,⟨⟨⟨Z139,Z3942,Z139,Z139⟩,(R u85 Z1111 85),(R u37 Z1961 37),(R u57 Z2923 57)⟩,⟨⟨Z486,Z4045,Z486,Z486⟩,Z1288,(R u106 Z2265 106),(R Z3312 u126 126)⟩,⟨⟨Z651,(R Z4162 u60 60),Z651,Z651⟩,Z1527,Z2477,Z3569⟩,⟨Z936,(R u36 Z1728 36),(R u101 (R u85 Z2742 85) 101),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3873,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1018,(R u36 Z1831 36),Z2812⟩,⟨⟨Z287,Z3986,Z287,Z287⟩,(R u85 Z1171 85),(R u36 Z2022 36),Z3105⟩,⟨⟨(R u43 Z516 43),Z4073,(R u43 Z516 43),(R u43 Z516 43)⟩,(R (R Z1363 u28 28) u59 59),(R Z2351 u42 42),Z3378⟩,⟨(R (R u15 Z747 15) u16 16),Z1566,(R Z2566 u58 58),Z3641⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3901,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1052 21),(R u101 Z1895 101),Z2850⟩,⟨⟨Z372,Z4008,Z372,Z372⟩,Z1217,(R Z2059 u100 100),Z3231⟩,⟨⟨(R (R Z560 u79 79) u107 107),(R Z4097 u60 60),(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,(R u21 Z1461 21),(R u15 Z2391 15),Z3452⟩,⟨Z830,Z1608,Z2627,Z3718⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3925,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1080 21),(R u101 Z1934 101),Z2891⟩,⟨⟨(R u65 Z449 65),(R Z4029 u20 20),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1235,(R (R u106 Z2166 106) u122 122),(R Z3263 u123 123)⟩,⟨⟨Z609,Z4147,Z609,Z609⟩,(R u62 Z1507 62),(R (R Z2456 u44 44) u64 64),Z3521⟩,⟨Z921,(R Z1658 u92 92),Z2686,Z3769⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3946,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u21 Z1131 21),(R u37 Z1974 37),(R u57 Z2927 57)⟩,⟨⟨(R u106 Z492 106),Z4050,(R u106 Z492 106),(R u106 Z492 106)⟩,(R Z1309 u28 28),(R u37 Z2281 37),Z3317⟩,⟨Z681,Z1538,Z2482,Z3575⟩,⟨(R Z957 u20 20),Z1757,(R u62 Z2764 62),Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3877,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1027,(R (R (R u36 Z1842 36) u44 44) u52 52),Z2823⟩,⟨⟨(R Z294 u69 69),Z3990,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1191,Z2026,(R u57 Z3118 57)⟩,⟨⟨Z520,Z4078,Z520,Z520⟩,(R Z1367 u59 59),(R u106 Z2368 106),Z3408⟩,⟨Z814,(R u15 Z1572 15),(R Z2589 u122 122),Z3656⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3909,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1062 85),(R u101 (R Z1904 u69 69) 101),Z2856⟩,⟨⟨Z402,(R Z4012 u60 60),Z402,Z402⟩,Z1222,(R u57 (R u43 Z2080 43) 57),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z565,Z4133,Z565,Z565⟩,(R u85 Z1481 85),(R u43 Z2399 43),Z3465⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z2641 u123 123),Z3724⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3932,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1102,(R u101 Z1938 101),Z2902⟩,⟨⟨Z462,Z4034,Z462,Z462⟩,(R u57 Z1248 57),(R u43 Z2183 43),Z3298⟩,⟨⟨(R Z616 u92 92),(R Z4151 u60 60),(R Z616 u92 92),(R Z616 u92 92)⟩,(R u62 Z1513 62),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3528⟩,⟨Z925,(R u37 (R u1 Z1677 1) 37),(R Z2696 u100 100),Z3780⟩⟩,⟨⟨⟨Z175,Z3953,Z175,Z175⟩,(R u21 Z1142 21),(R u101 Z1987 101),(R u121 Z2940 121)⟩,⟨⟨(R u106 Z498 106),Z4057,(R u106 Z498 106),(R u106 Z498 106)⟩,(R Z1313 u58 58),(R u101 Z2304 101),Z3321⟩,⟨(R Z694 u16 16),(R Z1551 u126 126),Z2486,Z3589⟩,⟨Z969,(R u43 (R u36 Z1770 36) 43),(R u62 Z2770 62),Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3832,(R u1 Z15 1),(R u1 Z15 1)⟩,Z980,(R u43 Z1785 43),Z2792⟩,⟨⟨(R Z189 u100 100),(R Z3958 u60 60),(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1158 85),(R u101 Z1998 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u106 Z503 106),(R Z4062 u60 60),(R u106 Z503 106),(R u106 Z503 106)⟩,(R (R Z1336 u92 92) u122 122),(R u62 Z2332 62),Z3328⟩,⟨Z717,Z1558,(R u121 Z2516 121),Z3616⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1038,(R u37 Z1879 37),Z2837⟩,⟨⟨(R u15 Z309 15),Z4001,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1202,Z2045,(R u62 Z3178 62)⟩,⟨⟨(R u43 Z528 43),Z4089,(R u43 Z528 43),(R u43 Z528 43)⟩,(R (R Z1390 u92 92) u123 123),(R u43 Z2383 43),Z3432⟩,⟨Z819,Z1588,Z2613,Z3665⟩⟩,⟨⟨⟨Z88,Z3917,Z88,Z88⟩,(R u85 Z1069 85),(R u37 Z1909 37),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u1 Z411 1),(R Z4019 u20 20),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1228,(R u106 Z2148 106),Z3246⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4138 u60 60),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u85 Z1490 85),Z2416,Z3496⟩,⟨Z883,Z1646,Z2674,Z3758⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3937 u60 60),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1108 85),Z1958,Z2909⟩,⟨⟨Z476,Z4042,Z476,Z476⟩,(R u121 Z1274 121),(R (R u43 Z2196 43) u59 59),Z3309⟩,⟨⟨(R u15 Z622 15),(R Z4157 u60 60),(R u15 Z622 15),(R u15 Z622 15)⟩,(R u62 Z1518 62),Z2469,Z3564⟩,⟨Z930,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2719 21) 37),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,Z985,(R u36 Z1819 36),(R Z2804 u126 126)⟩,⟨⟨(R Z268 u5 5),Z3983,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u85 Z1168 85),(R u36 Z2016 36),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z512,Z4070,Z512,Z512⟩,(R (R Z1340 u92 92) u122 122),Z2344,Z3337⟩,⟨Z722,Z1562,(R (R Z2562 u52 52) u58 58),Z3620⟩⟩,⟨⟨⟨Z61,Z3886,Z61,Z61⟩,(R u21 Z1044 21),(R u101 Z1891 101),Z2841⟩,⟨⟨Z336,Z4005,Z336,Z336⟩,Z1214,Z2053,(R u62 (R Z3183 u58 58) 62)⟩,⟨⟨(R u43 Z532 43),Z4094,(R u43 Z532 43),(R u43 Z532 43)⟩,Z1447,(R u43 Z2388 43),Z3437⟩,⟨Z823,(R Z1603 u79 79),(R (R Z2619 u52 52) u59 59),Z3675⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3922 u20 20),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1077 21),Z1931,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u65 Z443 65),(R Z4026 u20 20),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1232,(R u106 Z2158 106),(R Z3259 u123 123)⟩,⟨⟨Z596,Z4143,Z596,Z596⟩,Z1503,(R (R Z2434 u79 79) u107 107),Z3506⟩,⟨(R Z906 u20 20),(R Z1655 u92 92),Z2680,Z3762⟩⟩,⟨⟨⟨Z141,(R Z3943 u20 20),Z141,Z141⟩,(R u85 Z1112 85),(R u37 Z1969 37),(R u57 Z2924 57)⟩,⟨⟨Z488,Z4046,Z488,Z488⟩,Z1293,Z2268,(R Z3313 u126 126)⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4164,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,Z1529,Z2478,Z3570⟩,⟨Z953,(R Z1737 u42 42),(R u101 (R u85 Z2745 85) 101),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3874,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1019,(R (R (R u36 Z1839 36) u44 44) u52 52),Z2813⟩,⟨⟨Z288,Z3987,Z288,Z288⟩,Z1180,(R u36 Z2023 36),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨(R u15 Z517 15),Z4074,(R u15 Z517 15),(R u15 Z517 15)⟩,(R (R Z1364 u28 28) u59 59),(R u106 Z2356 106),Z3388⟩,⟨(R (R u15 Z748 15) u16 16),(R u15 Z1569 15),(R (R Z2567 u52 52) u58 58),Z3652⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3902,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1896 101),Z2851⟩,⟨⟨Z393,Z4009,Z393,Z393⟩,Z1219,(R Z2060 u100 100),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R (R Z561 u79 79) u107 107),(R Z4098 u60 60),(R (R Z561 u79 79) u107 107),(R (R Z561 u79 79) u107 107)⟩,Z1470,(R u15 Z2392 15),Z3456⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1628 u28 28) u64 64),Z2630,Z3719⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3926,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1081 21),(R u101 Z1935 101),Z2892⟩,⟨⟨Z455,(R Z4030 u20 20),Z455,Z455⟩,(R u57 Z1239 57),(R (R u106 Z2167 106) u122 122),Z3295⟩,⟨⟨(R Z612 u92 92),Z4148,(R Z612 u92 92),(R Z612 u92 92)⟩,(R u62 Z1510 62),(R (R Z2457 u16 16) u44 44),Z3522⟩,⟨Z922,Z1659,Z2688,Z3775⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3947,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u21 Z1132 21),Z1983,(R u57 Z2928 57)⟩,⟨⟨(R u106 Z495 106),Z4051,(R u106 Z495 106),(R u106 Z495 106)⟩,(R (R Z1310 u28 28) u58 58),(R u37 Z2284 37),Z3318⟩,⟨Z689,Z1540,Z2483,Z3577⟩,⟨(R Z959 u20 20),(R u106 Z1758 106),Z2765,Z3824⟩⟩⟩,⟨⟨⟨⟨Z35,Z3878,Z35,Z35⟩,Z1028,(R (R (R u36 Z1843 36) u44 44) u52 52),Z2824⟩,⟨⟨(R Z297 u69 69),Z3991,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1192,(R u36 Z2028 36),(R u121 Z3143 121)⟩,⟨⟨(R u43 Z521 43),Z4085,(R u43 Z521 43),(R u43 Z521 43)⟩,Z1378,Z2370,Z3410⟩,⟨Z815,Z1580,(R Z2591 u122 122),Z3658⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3910,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1064 85),Z1905,Z2858⟩,⟨⟨Z403,Z4015,Z403,Z403⟩,Z1223,(R u121 (R u106 Z2096 106) 121),(R Z3237 u59 59)⟩,⟨⟨Z567,Z4134,Z567,Z567⟩,(R u85 Z1482 85),(R u43 (R u15 Z2400 15) 43),Z3467⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z2642 u123 123),Z3735⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3933,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1103 85),(R u101 Z1939 101),Z2903⟩,⟨⟨Z465,Z4035,Z465,Z465⟩,(R u57 Z1251 57),(R (R (R u43 Z2191 43) u44 44) u59 59),Z3299⟩,⟨⟨(R Z617 u92 92),Z4153,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1514,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3545⟩,⟨Z926,(R u37 (R u1 Z1678 1) 37),(R Z2699 u100 100),Z3782⟩⟩,⟨⟨⟨Z178,Z3954,Z178,Z178⟩,(R u21 Z1144 21),(R u101 Z1988 101),(R u121 Z2941 121)⟩,⟨⟨Z499,Z4058,Z499,Z499⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z2310 101),Z3322⟩,⟨(R Z697 u16 16),Z1553,Z2487,Z3591⟩,⟨Z970,(R u36 Z1771 36),(R u62 Z2771 62),Z3828⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
