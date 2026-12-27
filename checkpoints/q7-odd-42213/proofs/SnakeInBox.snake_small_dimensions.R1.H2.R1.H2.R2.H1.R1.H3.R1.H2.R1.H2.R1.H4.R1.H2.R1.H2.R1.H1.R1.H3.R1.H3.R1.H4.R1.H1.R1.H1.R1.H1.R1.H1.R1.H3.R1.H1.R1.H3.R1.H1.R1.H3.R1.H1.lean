import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2735175 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15771861020) (lf 57349) (lf 57349)) (lf 125905692565637) (lf 127007486173319) (lf 909361)) (node (node (lf 92919001391241) (lf 12080144436) (lf 92919001391241) (lf 92919001391241)) (lf 15906218149) (lf 53331750395977) (lf 1153061709118554302)) (node (node (lf 1237015) (lf 136354475212896) (lf 1237015) (lf 1237015)) (lf 1499191) (lf 53332690034775) (lf 3391797)) (node (lf 51131384569883) (lf 4228341815) (lf 127008828350631) (lf 3539321))) (node (node (node (lf 2483101701) (lf 10604077086) (lf 2483101701) (lf 2483101701)) (lf 127005875314855) (lf 647245) (lf 137454121795762)) (node (node (lf 9961593105864873598982) (lf 123157516910646) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 16040468655) (lf 1728595) (lf 3252619)) (node (node (lf 118207768879251) (lf 16912449643) (lf 118207768879251) (lf 118207768879251)) (lf 101717107974297) (lf 140202833862875) (lf 3506497)) (node (lf 10551960982613777399830) (lf 140200551866527) (lf 6912811049) (lf 83572547584016))) (node (node (node (lf 9597689991) (lf 14362001443) (lf 9597689991) (lf 9597689991)) (lf 828759099802173604) (lf 5436448781) (lf 16980599003)) (node (node (lf 6493974569610265067656) (lf 15435874371) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318524493969) (lf 1540282755446259734) (lf 3211543)) (node (lf 7896026205551489900690) (lf 8254873627) (lf 9371954918371161129118) (lf 3359063)) (node (lf 123705863954585) (lf 680003) (lf 1958123) (lf 85772107743256))) (node (node (node (lf 40133852209157) (lf 17046986878) (lf 40133852209157) (lf 40133852209157)) (lf 1925307) (lf 5436465167) (lf 140754468946108)) (node (node (lf 14161207443) (lf 15772221512) (lf 14161207443) (lf 14161207443)) (lf 12550856883) (lf 14967070875) (lf 3490079)) (node (lf 1269787) (lf 4094074925) (lf 140752589553824) (lf 3391845)) (node (lf 1466531) (lf 15369543813) (lf 1957999) (lf 136349643374616)))) (node (node (node (node (lf 1106053) (lf 10603487262) (lf 1106053) (lf 1106053)) (lf 8412526040113556504708) (lf 8486466157489704943750) (lf 663601)) (node (node (lf 7379382255801213173892) (lf 123157382692916) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8707709976289488437388) (lf 53331750363153) (lf 141304359002361)) (node (node (lf 17044108140551) (lf 15301697636) (lf 17044108140551) (lf 17044108140551)) (lf 1396149973036613654) (lf 53332690001951) (lf 3522869)) (node (lf 10478164998020038606860) (lf 4228309023) (lf 127008761233574) (lf 3375485))) (node (node (node (lf 11074084997) (lf 11274616867) (lf 11074084997) (lf 11074084997)) (lf 127005875298439) (lf 12175328519692063703106) (lf 17181909176)) (node (node (lf 96217938911367) (lf 15772074038) (lf 96217938911367) (lf 96217938911367)) (lf 12819226767) (lf 1794259) (lf 3350935)) (node (node (lf 100615582834823) (lf 138555109113976) (lf 100615582834823) (lf 100615582834823)) (lf 136901614297241) (lf 123710025162911) (lf 3260743)) (node (lf 122608365592731) (lf 140200551768223) (lf 8121000009) (lf 98965710602256))) (node (node (node (lf 11208351879) (lf 15301640227) (lf 11208351879) (lf 11208351879)) (lf 828759099802157192) (lf 100344827939109294114897932) (lf 16846119099)) (node (node (lf 7674638256168252850312) (lf 1597547) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318457376912) (lf 122060220809366) (lf 3473689)) (node (lf 153933305790472) (lf 12819325107) (lf 193520556818524) (lf 3359067)) (node (lf 123705863938193) (lf 1728707) (lf 8389501029) (lf 92369177608216))) (node (node (node (lf 79791760605864921497911300) (lf 13087604776) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4094042157) (lf 14966989007) (lf 1720444884832075870)) (node (node (lf 1253523) (lf 123159664394326) (lf 1253523) (lf 1253523)) (lf 1482805) (lf 68725987057755) (lf 3211559)) (node (lf 10404369013426366930962) (lf 8389107757) (lf 1876069) (lf 3457393)) (node (lf 29139809902597) (lf 56630687899719) (lf 69826438291535) (lf 10940022812)))) (node (node (node (node (lf 1204359) (lf 100066161770526) (lf 1204359) (lf 1204359)) (lf 56628540153895) (lf 114912455614661) (lf 679987)) (node (node (lf 86321394720901) (lf 15772057652) (lf 86321394720901) (lf 86321394720901)) (lf 7449485359) (lf 123709085573265) (lf 141304291885304)) (node (node (lf 47830433718279) (lf 139653278580836) (lf 47830433718279) (lf 47830433718279)) (lf 101717107859607) (lf 69825364451415) (lf 3506487)) (node (lf 12684861595) (lf 8523341855) (lf 8121016421) (lf 3506557))) (node (node (node (lf 1613957) (lf 12214255651) (lf 1613957) (lf 1613957)) (lf 1384489) (lf 1695939) (lf 2056315)) (node (node (lf 927837191354310790) (lf 13422362691) (lf 927837191354310790) (lf 927837191354310790)) (lf 3288719401) (lf 14698569875) (lf 3547567)) (node (lf 118208171532435) (lf 136901614182553) (lf 140202699612375) (lf 3457353)) (node (lf 8191210140627843104918) (lf 175926021685296) (lf 991273) (lf 109960827043856))) (node (node (node (lf 13356032135) (lf 1925155) (lf 13356032135) (lf 13356032135)) (lf 10994736881380318609442) (lf 15906480325) (lf 1711436586065690684)) (node (node (lf 3422773267) (lf 16913031292) (lf 3422773267) (lf 3422773267)) (lf 3959857203) (lf 1794139) (lf 3277083)) (node (lf 18790686728) (lf 9224227824150620029082) (lf 141302345490641) (lf 3342685)) (node (lf 1008894837687255184) (lf 125907840344261) (lf 8389500973) (lf 13087473688))) (node (node (node (lf 92919001325703) (lf 125355600674856) (lf 92919001325703) (lf 92919001325703)) (lf 7315365933) (lf 16040714439) (lf 141304358985967)) (node (node (lf 1286297) (lf 15772336214) (lf 1286297) (lf 1286297)) (lf 1387141674136125476) (lf 53332555702301) (lf 3195179)) (node (lf 120407194837147) (lf 68723570810909) (lf 130307497435301) (lf 3391859)) (node (lf 88255274378863047984037892) (lf 98531217785703672605851654) (lf 140203773452463) (lf 10469531676)))) (node (node (node (node (lf 1597587) (lf 117658348077086) (lf 1597587) (lf 1597587)) (lf 100617059377319) (lf 936859236700815496) (lf 2056371)) (node (node (lf 918820095555379332) (lf 12214362166) (lf 918820095555379332) (lf 918820095555379332)) (lf 4228243471) (lf 123709085524113) (lf 3162371)) (node (node (lf 47832446984199) (lf 138553901154406) (lf 47832446984199) (lf 47832446984199)) (lf 828762948696850582) (lf 52232641437727) (lf 3350935)) (node (lf 1302559) (lf 69823216672799) (lf 843849) (lf 3408255))) (node (node (node (lf 2617319431) (lf 1335363) (lf 2617319431) (lf 2617319431)) (lf 101716168335497) (lf 1053962173398220994) (lf 8523833435)) (node (node (lf 10035389090457605734408) (lf 15033172035) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 401453) (lf 52232641372183) (lf 3293453)) (node (lf 118209782210711) (lf 1116994424494424216) (lf 122609976598687) (lf 3260747)) (node (lf 88521357631641) (lf 21475328048) (lf 909419) (lf 126453501706256))) (node (node (node (lf 22541666164743) (lf 16644333688) (lf 22541666164743) (lf 22541666164743)) (lf 1925293) (lf 1695823) (lf 141304224768189)) (node (node (lf 1466515) (lf 123158724870216) (lf 1466515) (lf 1466515)) (lf 92484965266054652776169490) (lf 6376087579) (lf 3440925)) (node (lf 10805780617) (lf 8389107771) (lf 123709957996704) (lf 3440993)) (node (lf 417827) (lf 125907571875973) (lf 139104127393965) (lf 125354526933016))) (node (node (node (lf 110510650499205) (lf 136350717116456) (lf 110510650499205) (lf 110510650499205)) (lf 11879686285) (lf 1712209) (lf 141304358756543)) (node (node (lf 1286277) (lf 125359358771296) (lf 1286277) (lf 1286277)) (lf 12148170917) (lf 12839492374438441861148) (lf 3326251)) (node (lf 120407194820755) (lf 139100905971885) (lf 129757741613220) (lf 3408249)) (node (lf 99517145063557) (lf 127008023060679) (lf 1076488969238724782) (lf 123155772080156))))) (node (node (node (node (node (lf 155653) (lf 136349911810076) (lf 155653) (lf 155653)) (lf 125906229436549) (lf 127008023044231) (lf 7449747505)) (node (node (lf 110511187435657) (lf 13087703092) (lf 110511187435657) (lf 110511187435657)) (lf 12684992653) (lf 6510223437) (lf 1153061709118423230)) (node (node (lf 17044108140563) (lf 138553498501216) (lf 17044108140563) (lf 17044108140563)) (lf 1396149973036711974) (lf 69825498701915) (lf 3424565)) (node (lf 51131384569869) (lf 4228341791) (lf 131407143297191) (lf 3187075))) (node (node (node (lf 4630585349) (lf 136350046027806) (lf 4630585349) (lf 4630585349)) (lf 127004935774343) (lf 745549) (lf 2039929)) (node (node (lf 87420906365063) (lf 125356540198966) (lf 87420906365063) (lf 87420906365063)) (lf 12819226791) (lf 6107619411) (lf 3260675)) (node (node (lf 87421443301511) (lf 16913358972) (lf 87421443301511) (lf 87421443301511)) (lf 136901614297269) (lf 123710025195679) (lf 3522881)) (node (lf 10551960982613777367054) (lf 105015642808479) (lf 991333) (lf 85771570872336))) (node (node (node (lf 10134560903) (lf 14362632278) (lf 10134560903) (lf 10134560903)) (lf 792726454291169416) (lf 6241755205) (lf 16980598971)) (node (node (lf 7674566190327676371080) (lf 15436636262) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318390276241) (lf 12617996332616565440534) (lf 3375385)) (node (lf 7896026202252887867526) (lf 94905178124558541550665754) (lf 1843297) (lf 3424599)) (node (lf 123705863954577) (lf 811075) (lf 1925347) (lf 86871619387416))) (node (node (node (lf 22541666230281) (lf 98967321215016) (lf 22541666230281) (lf 22541666230281)) (lf 1053944579064430754) (lf 7449731143) (lf 139105000063164)) (node (node (lf 12013756563) (lf 136352864600136) (lf 12013756563) (lf 12013756563)) (lf 12282388627) (lf 14698569883) (lf 3522847)) (node (lf 32437673631771) (lf 4094074909) (lf 1859683) (lf 3457381)) (node (lf 1859747) (lf 8412634141899923931268) (lf 8523735143) (lf 138548666662936)))) (node (node (node (node (lf 1204357) (lf 10940039198) (lf 1204357) (lf 1204357)) (lf 1368103) (lf 1646665) (lf 1657385143260282928)) (node (node (lf 1155085) (lf 125356405981236) (lf 1155085) (lf 1155085)) (lf 1433647) (lf 6510223377) (lf 141304359002337)) (node (node (lf 30238650343447) (lf 15772450916) (lf 30238650343447) (lf 30238650343447)) (lf 105015777091763) (lf 69825498701903) (lf 3359031)) (node (lf 1279072875734867980) (lf 8523341879) (lf 130857387475110) (lf 3391869))) (node (node (node (lf 13221568645) (lf 11275624488) (lf 13221568645) (lf 13221568645)) (lf 6715398561535624495238) (lf 1695949) (lf 17181909176)) (node (node (lf 113810124955783) (lf 136351656640566) (lf 113810124955783) (lf 113810124955783)) (lf 16040583343) (lf 1728659) (lf 3416479)) (node (node (lf 118207768879239) (lf 139654620758136) (lf 118207768879239) (lf 118207768879239)) (lf 101716973658265) (lf 140202833862863) (lf 3293511)) (node (lf 122608365592719) (lf 860289795624386718) (lf 8120999977) (lf 100065222246416))) (node (node (node (lf 13355835527) (lf 15302156388) (lf 13355835527) (lf 13355835527)) (lf 385069) (lf 14027432133) (lf 9372081034554964132026)) (node (node (lf 7674638256168252833928) (lf 16643981379) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318323159184) (lf 118211594469526) (lf 3490073)) (node (lf 18790686742) (lf 12819325083) (lf 1585320401457348688) (lf 3178845)) (node (lf 123705863905425) (lf 1859779) (lf 7315693645) (lf 98966247473176))) (node (node (node (lf 84122371432583) (lf 109962437656616) (lf 84122371432583) (lf 84122371432583)) (lf 3288702989) (lf 16040730831) (lf 1720444884832075838)) (node (node (lf 12147990675) (lf 125358687682646) (lf 12147990675) (lf 12147990675)) (lf 1387141674136125476) (lf 53332555816989) (lf 3227943)) (node (lf 10404369013426501148690) (lf 8389107741) (lf 7315693605) (lf 3482023)) (node (lf 55528894308389) (lf 47833655336967) (lf 69826438291503) (lf 92369446043676)))) (node (node (node (node (lf 1335431) (lf 10603749406) (lf 1335431) (lf 1335431)) (lf 56628540203047) (lf 110514274869385) (lf 1666398938913718322)) (node (node (lf 95118293082253) (lf 136351522422836) (lf 95118293082253) (lf 95118293082253)) (lf 4228243495) (lf 123709085556937) (lf 141304291885280)) (node (node (lf 47832447000599) (lf 15435915366) (lf 47832447000599) (lf 47832447000599)) (lf 105015642742935) (lf 52232909938719) (lf 3522871)) (node (lf 10805813389) (lf 69823216705591) (lf 6913040457) (lf 3539325))) (node (node (node (lf 13221798021) (lf 12215148598) (lf 13221798021) (lf 13221798021)) (lf 2751766537) (lf 1794255) (lf 8523849851)) (node (node (lf 1187857) (lf 13423370312) (lf 1187857) (lf 1187857)) (lf 3288719377) (lf 1728709) (lf 3383707)) (node (lf 118209782145171) (lf 833265998702641304) (lf 122610245099679) (lf 3490121)) (node (lf 8191210140627843104910) (lf 21475344444) (lf 598057) (lf 117657408552976))) (node (node (node (lf 7305658333200028598407) (lf 1335403) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433773) (lf 13758931085) (lf 1711436586065559612)) (node (node (lf 10109185075051814371347) (lf 17046683715) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 3557187603) (lf 6376104027) (lf 3293467)) (node (lf 10805780631) (lf 1548349) (lf 141302345490593) (lf 3318163)) (node (lf 1335331) (lf 112713432342661) (lf 139104127590605) (lf 109961363914776))) (node (node (node (lf 110511187370119) (lf 126455112319016) (lf 110511187370119) (lf 110511187370119)) (lf 90673421238059478307602444) (lf 13893165199) (lf 141304358985951)) (node (node (lf 12147957893) (lf 136353804124246) (lf 12147957893) (lf 12147957893)) (lf 169328817643556) (lf 68725987057693) (lf 3244331)) (node (lf 120407060603027) (lf 68723570745373) (lf 129757741859012) (lf 3506547)) (node (lf 99517413531813) (lf 118211393167559) (lf 131407143362735) (lf 13087506460)))) (node (node (node (node (lf 873787397950718084) (lf 123155906297886) (lf 873787397950718084) (lf 873787397950718084)) (lf 96218610196615) (lf 110514207752328) (lf 1859795)) (node (node (lf 918828892453707908) (lf 13087719478) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702695) (lf 1008921229322191048) (lf 3187075)) (node (node (lf 84023517546408279781031942) (lf 139653412798566) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 855785096552431766) (lf 69825364418591) (lf 3375425)) (node (lf 34636696870935) (lf 96114251522628260181950494) (lf 843817) (lf 3441023))) (node (node (node (lf 4764803079) (lf 1597603) (lf 4764803079) (lf 4764803079)) (lf 101716705222821) (lf 1679437) (lf 8523833403)) (node (node (lf 114908697059469) (lf 15033983072) (lf 114908697059469) (lf 114908697059469)) (lf 3288670225) (lf 1540282755446358086) (lf 3293455)) (node (lf 118209782145159) (lf 1531963) (lf 140202699579551) (lf 3293515)) (node (lf 88521357631633) (lf 1597507) (lf 876643) (lf 136349106503696))) (node (node (node (lf 40133852209159) (lf 16912449571) (lf 40133852209159) (lf 40133852209159)) (lf 1433763) (lf 5436465223) (lf 141304224653501)) (node (node (lf 1728659) (lf 125357748158536) (lf 1728659) (lf 1728659)) (lf 12282405043) (lf 8255135771) (lf 3490077)) (node (lf 12416458905) (lf 33539064504349) (lf 140752589668512) (lf 3490145)) (node (lf 811043) (lf 15369609413) (lf 1135037413930598604) (lf 126454038577176))) (node (node (node (lf 92919001325701) (lf 138549740404776) (lf 92919001325701) (lf 92919001325701)) (lf 15906250925) (lf 53331750412361) (lf 140204578824383)) (node (node (lf 1482909) (lf 126458870415456) (lf 1482909) (lf 1482909)) (lf 12685090997) (lf 12839492372788972978204) (lf 3440941)) (node (lf 837756402579759250) (lf 139100905906333) (lf 1892455) (lf 3424633)) (node (lf 125906229469349) (lf 118210990497927) (lf 1144045712696787118) (lf 125354795368476))))) (node (node (node (node (node (lf 548883) (lf 138548935098396) (lf 548883) (lf 548883)) (lf 6641602578041397330052) (lf 7896134315035445444742) (lf 893009)) (node (node (lf 110512261177481) (lf 109963242962996) (lf 110512261177481) (lf 110512261177481)) (lf 15906349229) (lf 53331750395921) (lf 1153061708313116862)) (node (node (lf 30238247673875) (lf 139653010145376) (lf 30238247673875) (lf 30238247673875)) (lf 1396149973036711958) (lf 53332690001999) (lf 3473717)) (node (lf 1279055281468424204) (lf 8523341883) (lf 130857387704518) (lf 3219847))) (node (node (node (lf 2483134469) (lf 138549069316126) (lf 2483134469) (lf 2483134469)) (lf 127005875364007) (lf 745551) (lf 3080313)) (node (node (lf 96217938927759) (lf 126456051843126) (lf 96217938927759) (lf 96217938927759)) (lf 11745419407) (lf 5839151123) (lf 3293443)) (node (node (lf 100615985504407) (lf 17046683755) (lf 100615985504407) (lf 100615985504407)) (lf 101717107875993) (lf 123710025162959) (lf 3547567)) (node (lf 105014166282395) (lf 140200551833775) (lf 827465) (lf 10939924496))) (node (node (node (lf 11208302727) (lf 15033172003) (lf 11208302727) (lf 11208302727)) (lf 828755251310133384) (lf 7315628109) (lf 17114816731)) (node (node (lf 7674638247921714299016) (lf 876611) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318457409704) (lf 122609976631495) (lf 3408153)) (node (lf 7896026205551489900678) (lf 12819341499) (lf 53332690051153) (lf 3490135)) (node (lf 88521223381137) (lf 1614019) (lf 2056427) (lf 10200834072))) (node (node (node (lf 40133852274697) (lf 100066832859176) (lf 40133852274697) (lf 40133852274697)) (lf 1417261) (lf 7449862223) (lf 140754468831420)) (node (node (lf 10537345171) (lf 138551887888456) (lf 10537345171) (lf 10537345171)) (lf 12550824083) (lf 16846119067) (lf 3178789)) (node (lf 50029859676187) (lf 8389107765) (lf 15504023779) (lf 3285391)) (node (lf 1351717) (lf 1630279) (lf 8523735119) (lf 139648178307096)))) (node (node (node (node (lf 1335429) (lf 92369580261406) (lf 1335429) (lf 1335429)) (lf 30239724216359) (lf 44535120453641) (lf 1007699)) (node (node (lf 24740957888517) (lf 126455917625396) (lf 24740957888517) (lf 24740957888517)) (lf 3288719399) (lf 123709085573321) (lf 141304358969569)) (node (node (lf 47830836387863) (lf 136354743648356) (lf 47830836387863) (lf 47830836387863)) (lf 101717107957927) (lf 53332689936415) (lf 3408183)) (node (lf 10805813403) (lf 4228243487) (lf 1071983720075411622) (lf 3416479))) (node (node (node (lf 13221601413) (lf 12080021539) (lf 13221601413) (lf 13221601413)) (lf 8486285992611741450374) (lf 1679555) (lf 2039992)) (node (node (lf 113811198828687) (lf 138550679928886) (lf 113811198828687) (lf 113811198828687)) (lf 16040452239) (lf 14698602707) (lf 3449251)) (node (node (lf 118209782161559) (lf 139654889193596) (lf 118209782161559) (lf 118209782161559)) (lf 136901614280873) (lf 123710025097375) (lf 3375433)) (node (lf 7010483411371519295630) (lf 1144019321196298414) (lf 6778593321) (lf 9664225296))) (node (node (node (lf 11208417415) (lf 15435874339) (lf 11208417415) (lf 11208417415)) (lf 483373) (lf 15906513101) (lf 2072701)) (node (node (lf 1204243) (lf 16644595832) (lf 1204243) (lf 1204243)) (lf 1466419) (lf 122060220711062) (lf 3522841)) (node (lf 153933305790472) (lf 12550824091) (lf 193520556818512) (lf 3277149)) (node (lf 1008894837821505688) (lf 1613893) (lf 7315693613) (lf 100065759117336))) (node (node (node (lf 92918464454791) (lf 117659019165736) (lf 92918464454791) (lf 92918464454791)) (lf 7315267629) (lf 14027448463) (lf 1720444884831944766)) (node (node (lf 1286291) (lf 126458199326806) (lf 1286291) (lf 1286291)) (lf 169328817643570) (lf 68725718605853) (lf 3309863)) (node (lf 87421711769747) (lf 33538661785629) (lf 13134568224772871192612) (lf 3539313)) (node (lf 55528894341157) (lf 56630687948871) (lf 110621361574202983892762670) (lf 98966515908636)))) (node (node (node (node (lf 1597575) (lf 13087522846) (lf 1597575) (lf 1597575)) (lf 56628540137479) (lf 114362699792580) (lf 2056419)) (node (node (lf 112710479126669) (lf 138550545711156) (lf 112710479126669) (lf 112710479126669)) (lf 3154436111) (lf 114912724066449) (lf 141304291852512)) (node (node (lf 47832446984211) (lf 15772467302) (lf 47832446984211) (lf 47832446984211)) (lf 855785096552530086) (lf 69825364451359) (lf 3440955)) (node (lf 12684894365) (lf 69823216705567) (lf 6913040425) (lf 3359103))) (node (node (node (lf 1105927) (lf 548899) (lf 1105927) (lf 1105927)) (lf 101716168335525) (lf 1925327) (lf 8389615707)) (node (node (lf 44533509398537) (lf 14362001475) (lf 44533509398537) (lf 44533509398537)) (lf 401455) (lf 1720516) (lf 3178761)) (node (lf 100615985488007) (lf 1116994424628740264) (lf 140202699612319) (lf 3162443)) (node (lf 8191210140627843072142) (lf 175926021685296) (lf 8120770601) (lf 123154966773776))) (node (node (node (lf 1122313) (lf 1925283) (lf 1122313) (lf 1122313)) (lf 1417379) (lf 15906480269) (lf 1711436585126035516)) (node (node (lf 1237139) (lf 17047249022) (lf 1237139) (lf 1237139)) (lf 3959873587) (lf 6241869907) (lf 3326235)) (node (lf 12416393367) (lf 4094124085) (lf 141302345375905) (lf 3375457)) (node (lf 303139) (lf 15369576645) (lf 139104127590573) (lf 117657945423896))) (node (node (node (lf 110512261111943) (lf 11275165736) (lf 110512261111943) (lf 110512261111943)) (lf 11879686309) (lf 16040845519) (lf 141304358887647)) (node (node (lf 1253509) (lf 138552827412566) (lf 1253509) (lf 1253509)) (lf 101716973740197) (lf 68725718491165) (lf 3260715)) (node (lf 120409073885339) (lf 139100906021045) (lf 129757741858980) (lf 3252619)) (node (lf 95119098552453) (lf 127007486189767) (lf 140203773255855) (lf 109961632350236)))) (node (node (node (node (lf 1089541) (lf 125354929586206) (lf 1089541) (lf 1089541)) (lf 127005338443943) (lf 114362699792520) (lf 1859763)) (node (node (lf 1171471) (lf 109963377180726) (lf 1171471) (lf 1171471)) (lf 12819243183) (lf 941365585509941392) (lf 3219847)) (node (node (lf 87421443301523) (lf 16643981419) (lf 87421443301523) (lf 87421443301523)) (lf 855784546461073558) (lf 69825364353055) (lf 3408193)) (node (lf 52231030431771) (lf 105015911309471) (lf 8121016393) (lf 3506559))) (node (node (node (lf 2617434119) (lf 13422362659) (lf 2617434119) (lf 2617434119)) (lf 101716168319113) (lf 6241787981) (lf 114248139091603012690067514)) (node (node (lf 114910844559503) (lf 15301640259) (lf 114910844559503) (lf 114910844559503)) (lf 401449) (lf 1540282755446358038) (lf 3457297)) (node (lf 6715326495144419672198) (lf 4228358203) (lf 140202699514015) (lf 3342667)) (node (lf 123705863954589) (lf 565315) (lf 1007723) (lf 138548129792016))) (node (node (node (lf 13745036271621) (lf 16912769148) (lf 13745036271621) (lf 13745036271621)) (lf 1532079) (lf 6376005711) (lf 140754468946156)) (node (node (lf 10403111059) (lf 126457259802696) (lf 10403111059) (lf 10403111059)) (lf 12550840499) (lf 104576584825608357357961242) (lf 3522845)) (node (lf 12416393353) (lf 68723570860085) (lf 1153045214564843680) (lf 3514795)) (node (lf 1351843) (lf 13758931077) (lf 1067481769849749676) (lf 10201423896))) (node (node (node (lf 110511187370117) (lf 139649252048936) (lf 110511187370117) (lf 110511187370117)) (lf 12684992677) (lf 6510223439) (lf 140203773386943)) (node (node (lf 1482885) (lf 15033262176) (lf 1482885) (lf 1482885)) (lf 12416622757) (lf 12839492374438441746460) (lf 3309875)) (node (lf 981886983818403986) (lf 851282596235411612) (lf 61029808136231) (lf 3449251)) (node (lf 125905424130181) (lf 127007083520135) (lf 909421) (lf 126454307012636))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139648446742556) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8412526037914533249156) (lf 8486430125394151096454) (lf 892977)) (node (node (lf 110512261243017) (lf 117659824472116) (lf 110512261243017) (lf 110512261243017)) (lf 15906218125) (lf 6510223433) (lf 1148555359906676926)) (node (node (lf 47830433718291) (lf 126459138850916) (lf 47830433718291) (lf 47830433718291)) (lf 1396146124410372118) (lf 69825498701911) (lf 3506485)) (node (lf 1279072875734867994) (lf 4228309039) (lf 130857387704486) (lf 3277179))) (node (node (node (lf 1122437) (lf 139648580960286) (lf 1122437) (lf 1122437)) (lf 127005338427527) (lf 745539) (lf 2097401)) (node (node (lf 113810124972175) (lf 12214689846) (lf 113810124972175) (lf 113810124972175)) (lf 16040452263) (lf 1761491) (lf 3326211)) (node (node (lf 118208171548823) (lf 17047576702) (lf 118208171548823) (lf 118208171548823)) (lf 136901614297257) (lf 140202833862871) (lf 3227975)) (node (lf 122608365609119) (lf 140200551833759) (lf 827433) (lf 92368640737296))) (node (node (node (lf 13355786375) (lf 15033720928) (lf 13355786375) (lf 13355786375)) (lf 828759099802173576) (lf 6241755149) (lf 17114816699)) (node (node (lf 7674638256168252850316) (lf 1925187) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318457409680) (lf 122060220809414) (lf 3424537)) (node (lf 1253401) (lf 12685107355) (lf 1585320401457348688) (lf 3539287)) (node (lf 123705863938201) (lf 1630403) (lf 1941613) (lf 10939990040))) (node (node (node (lf 40134926082057) (lf 11274838056) (lf 40134926082057) (lf 40134926082057)) (lf 3288703013) (lf 14027448519) (lf 2089087)) (node (node (lf 12147957907) (lf 139651399532616) (lf 12147957907) (lf 12147957907)) (lf 6863008549520194945170) (lf 1126021967331868826) (lf 3227941)) (node (lf 10404369013426501156891) (lf 4094009373) (lf 8634112179769926238370) (lf 3342703)) (node (lf 29140078370853) (lf 47834058006599) (lf 8523735087) (lf 86871887822876)))) (node (node (node (node (lf 1597573) (lf 98966650126366) (lf 1597573) (lf 1597573)) (lf 30239321546759) (lf 12101424440460528091144) (lf 1007667)) (node (node (lf 9887797121270329483268) (lf 12080472116) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4228259887) (lf 114912858284177) (lf 141304224751841)) (node (node (lf 30238247673863) (lf 138553766936676) (lf 30238247673863) (lf 30238247673863)) (lf 105015777091751) (lf 69825498701855) (lf 3424567)) (node (lf 10537361549) (lf 8523341871) (lf 843877) (lf 3441021))) (node (node (node (lf 1351813) (lf 12080930868) (lf 1351813) (lf 1351813)) (lf 8486322024707295297670) (lf 1794253) (lf 17181909176)) (node (node (lf 927837190414786694) (lf 139650191573046) (lf 927837190414786694) (lf 927837190414786694)) (lf 1450033) (lf 14430134419) (lf 3514795)) (node (lf 100615985488019) (lf 136901614280857) (lf 140202833862815) (lf 3424585)) (node (lf 8191075032088930599054) (lf 4228358193) (lf 991305) (lf 13087408144))) (node (node (node (lf 13355901063) (lf 15436374118) (lf 13355901063) (lf 13355901063)) (lf 876603) (lf 14027432077) (lf 1711436586065690716)) (node (node (lf 1812127763) (lf 16912449603) (lf 1812127763) (lf 1812127763)) (lf 3691421747) (lf 999917328870719638) (lf 3162395)) (node (lf 153933305790472) (lf 16845856923) (lf 193520556802128) (lf 3293533)) (node (lf 1008894837821505680) (lf 13758963909) (lf 8389501005) (lf 10201096216))) (node (node (node (lf 110510650499207) (lf 123156577386536) (lf 110510650499207) (lf 110510650499207)) (lf 4094009381) (lf 14966972615) (lf 1720444884026638398)) (node (node (lf 1482899) (lf 14362173526) (lf 1482899) (lf 1482899)) (lf 169328347856932) (lf 68725987057741) (lf 3162411)) (node (lf 102815008792731) (lf 68723570810925) (lf 130307497681061) (lf 3359091)) (node (lf 55528894275589) (lf 56630687883271) (lf 140203773452495) (lf 100066027552796)))) (node (node (node (node (lf 1335443) (lf 109961766567966) (lf 1335443) (lf 1335443)) (lf 88859811084653856798556166) (lf 936859236700815496) (lf 2056403)) (node (node (lf 112711552868493) (lf 139650057355316) (lf 112711552868493) (lf 112711552868493)) (lf 7449468967) (lf 123709085556881) (lf 141304157634784)) (node (node (lf 47832447049751) (lf 136354877866086) (lf 47832447049751) (lf 47832447049751)) (lf 855785096552530070) (lf 69825364418639) (lf 3277119)) (node (lf 846764701413228684) (lf 69823216672815) (lf 991335) (lf 3383707))) (node (node (node (lf 1543577607) (lf 1597475) (lf 1543577607) (lf 1543577607)) (lf 101716705222823) (lf 1794243) (lf 8389615675)) (node (node (lf 10035389090457605750796) (lf 14362894422) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 3288703017) (lf 1761367) (lf 3178765)) (node (lf 118208171532423) (lf 1116994424628740248) (lf 140202699579599) (lf 3244363)) (node (lf 8191210140077751713934) (lf 21475344432) (lf 893035) (lf 125353990062096))) (node (node (node (lf 13745036271623) (lf 16643981347) (lf 13745036271623) (lf 13745036271623)) (lf 1532077) (lf 1062963875027648652) (lf 141304224768237)) (node (node (lf 1269907) (lf 117661166649416) (lf 1269907) (lf 1269907)) (lf 3691405331) (lf 6241869851) (lf 3391773)) (node (lf 101715094462601) (lf 4094124061) (lf 140752589668560) (lf 3408225)) (node (lf 319523) (lf 13490495621) (lf 130307497500845) (lf 123155503644696))) (node (node (node (lf 92918464454789) (lf 15771959336) (lf 92918464454789) (lf 92918464454789)) (lf 12685025453) (lf 16040714383) (lf 141304358887615)) (node (node (lf 1482905) (lf 139652339056726) (lf 1482905) (lf 1482905)) (lf 12416622771) (lf 12839366271999406604316) (lf 3309867)) (node (lf 102815008776339) (lf 139100906021021) (lf 125909249589412) (lf 3375481)) (node (lf 125905692598437) (lf 113812943986823) (lf 1144045712696983758) (lf 117658213859356)))) (node (node (node (node (lf 872488965) (lf 126454441230366) (lf 872488965) (lf 872488965)) (lf 100616656707719) (lf 114362699776136) (lf 1728691)) (node (node (lf 9961593105863934074886) (lf 117659958689846) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11879702671) (lf 1008921229322190992) (lf 3227907)) (node (node (lf 100615582834835) (lf 16644923512) (lf 100615582834835) (lf 100615582834835)) (lf 101717107974313) (lf 123710025195735) (lf 3440961)) (node (lf 52231030431767) (lf 140200551866551) (lf 8121016361) (lf 3539327))) (node (node (node (lf 4765048839) (lf 13423108168) (lf 4765048839) (lf 4765048839)) (lf 6789194545579406164104) (lf 7315529805) (lf 17114833147)) (node (node (lf 114910844559501) (lf 15302418532) (lf 114910844559501) (lf 114910844559501)) (lf 401425) (lf 1540278906820018198) (lf 3391763)) (node (lf 7895918115861830975622) (lf 4228341787) (lf 9371954918371161194702) (lf 3490125)) (node (lf 88521357598865) (lf 581699) (lf 1941739) (lf 139647641436176))) (node (node (node (lf 22541666164741) (lf 17046683683) (lf 22541666164741) (lf 22541666164741)) (lf 1925295) (lf 7449747535) (lf 1153060609606910140)) (node (node (lf 12013723795) (lf 13422649416) (lf 12013723795) (lf 12013723795)) (lf 12148170899) (lf 16846151899) (lf 3359007)) (node (lf 828750302635278472) (lf 68723570860061) (lf 1153045214564843680) (lf 3539297)) (node (lf 1368227) (lf 125907840311429) (lf 1135037413930401964) (lf 15771828248))) (node (node (node (lf 110512261111941) (lf 100067638165556) (lf 110512261111941) (lf 110512261111941)) (lf 11611185293) (lf 5436465169) (lf 1153061709118554334)) (node (node (lf 810733705035399300) (lf 15772418144) (lf 810733705035399300) (lf 810733705035399300)) (lf 846777897163571364) (lf 1826911) (lf 3375413)) (node (lf 1286173) (lf 1564735) (lf 131407143526599) (lf 3506553)) (node (lf 125906229502117) (lf 127008023109831) (lf 7449976881) (lf 10469859356))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeca31ec5bd0c79 0xfa425d492f8712 0xfb428284ba9263 0x24d62cb88a49267) (w 0x1d6249bc3530cc5 0x152449cc6c70efa 0x24f616d83169277 0xe6449fc6330cd9)) (q (w 0x250e306866c9283 0x13023b0c78d0ec1 0x251636186b30e82 0x25262848947829e) (w 0x131a4a5c5090981 0x1e5c3a0494d8a6e 0x1c2a396c72d129f 0x254e36189518f2e))) (q (q (w 0xb3c4aac14b060a 0x2566287894092af 0x1d5c4adc78d0f15 0x257e2a4864f12bb) (w 0x258602c805f000d 0x2ba4b1c20d0605 0x18742c34965855a 0x25a62f1866a92cf)) (q (w 0x25ae0c680d702f5 0x12f44b6c94f0d85 0x19b4307830492df 0x1abc3cd871112e3) (w 0x25ce3a187450d5a 0x25d629685230871 0x6a4bbc6110979 0x25e625a803101da)))) (q (q (q (w 0x45c4bdc2cf0609 0x25fe31f865c92fb 0x1e524c0c1270991 0x26163c489838f2e) (w 0x18cc28d86530cda 0x14941f984cc930f 0x262e1b182ec9313 0xb840be498d8c22)) (q (w 0x4344a5498f85c6 0x2646344897e9297 0x1b5a4c9c1c102bd 0x265e3ab89958f1a) (w 0x18943ca87970eed 0x1c0c3be86d89333 0x266e3c6871c8db3 0x1d524cec63f0cc1))) (q (q (w 0x26863ca899f8f2e 0x1dbc30949a38a9a 0xcbc43c476f8d66 0x1a2431349a58656) (w 0x26a63be8702934f 0x129c4d5c53b0991 0x26b6443880f112e 0xc6a4d7c9510dfd)) (q (w 0xe9c18b49b1874e 0x26d61ea841a9367 0x12ec4cfc99f0e81 0x26e635986fe936f) (w 0xfe44ddc2210b11 0x26fe1fc8588937b 0x1c844e0c75d0eb5 0x1c024e2c54d1387))))) (q (q (q (q (w 0x27042a549c79336 0x136c1a0816a9393 0x1aac38082ee8683 0x272e1fc84ca89b7) (w 0x1d5a4e6c60d0cd1 0xf3c25a49cf8f1a 0x218c198889293a3 0x18fc32f49a5934a)) (q (w 0x274e16d89b28cbf 0x14ec4eac3fb0999 0x27661c5866c93af 0x14a4edc32d0c5d) (w 0x1e5c38d49dd8446 0x2786345899c93bf 0x1c6a4f1c59111f1 0xcc43f549e592a2))) (q (q (w 0xb3c17749e79006 0x27ae07b886293d3 0xeda4f6c0f71125 0x1abc36d49ef93ca) (w 0x27ce1ea888a93e3 0x1d6c31286af0efd 0x27de3aa854c93eb 0x10a437b87530e75)) (q (w 0x36400d49f984a2 0x27f610f831893f7 0x6a4ffc0ef0035 0x1aa437c4a0187f6) (w 0x1e343bc46f984a2 0x28163128a038e02 0x250c25d4a0793d2 0x282e10f831a9413)))) (q (q (q (w 0x2602506c64304c5 0xc9443f49818a76 0xc844324a0f90c6 0x1072507ca0f0656) (w 0x98a508c41b0896 0x1e343804a1384ea 0x2164466801a942b 0x285e3ae8706919b)) (q (w 0x1f6250cc3fb0995 0xb8c00d4a1b8b46 0x287e10c831a943b 0x1e52510c39f04c5) (w 0x28961db8a2393be 0x18a2513c9c70771 0xf1c5004a298d12 0x71c0dc881a9403))) (q (q (w 0x7740ef82448373 0x28b63be877a9457 0x18e43364a2f8e3e 0x28ce30f83189463) (w 0x61251ac64109cd 0x28de179870713e2 0x157a37bc6f704a1 0x240251cc1c10a5e)) (q (w 0x91a51dc86f0662 0x287418c4a3d8446 0x139a50ec22107fa 0x12f20b9c4b102e6) (w 0x205400d4a3f9286 0x13cc0c548159016 0x78418c88329483 0x47c00d4a4383be)))))) (q (q (q (q (q (w 0x291646a88af0252 0x12d2523c9e50765 0x35400d8a498062 0x129c0ef8a4b8992) (w 0x293e4d4878e949b 0xdc43298a5185da 0xe241814a5389e6 0x1acc29d870b102e)) (q (w 0xbb431986ff11ce 0x29561b882cf14a6 0x194a52bc77d0f1d 0x18c41798a59949e) (w 0xc34435862103d6 0xdc452a889d064e 0x3f44ff4a558416 0x29562798a5493ff))) (q (q (w 0x7ac15e8a2705e5 0x8d4144826294b7 0x296c435821d046e 0x2394321865906c6) (w 0x114422988db14aa 0x188426f843907b6 0x6c07780d9110a 0x25e43fa84b50062)) (q (w 0x129c3168627149a 0x77c1e388e1080a 0x195232cc58100a2 0x23d42798a4d8b92) (w 0xecc1c588f70d12 0x1aac356871d0f1e 0xb3c17687010e06 0x194a52ac221113e)))) (q (q (q (w 0x296c4364a5d89e6 0xbc1024a5594aa 0x15cc2bb82350502 0xd8c52a88eb07aa) (w 0x189c31681df110e 0x297e0ef89ff14ab 0x25e425580f90035 0x298e52f87f714c3)) (q (w 0xf1c07a80e90035 0x299e4e382ec94cb 0x107a534c2bd0771 0x1322535c47900aa) (w 0x19cc3254a6d894e 0x29be12f825d09be 0x1a1a538c9510f11 0x29ce29d89810c2e))) (q (q (w 0x29d63e583230f99 0x29d4194832f10fd 0x296c1ed87d894eb 0xe2c1814a77896a) (w 0x29ee523830294f3 0x15d43ec4a7d8716 0x195253fc5c70b92 0x1f8c2798a7f14a2)) (q (w 0xb3c53e87e50d12 0x1f043e687cb06c6 0x25e4110832d046a 0x129c10581df0f92) (w 0x266c3c54a518c5a 0x14fa540c3b31337 0x6d40d6846f09c2 0x1440ef8a649507))))) (q (q (q (q (w 0x2a1653383b894cb 0xf542bb4a87857e 0x2a2e25484389513 0xbc5448a5b0fb1) (w 0x125454387a0951b 0xcca547c3cf083e 0x2a3a548c3010462 0xdc454887c90472)) (q (w 0x29f2547c7cb059e 0x1f8c34487e506c6 0x1f2c10582cf151e 0x2a462d387d8951f) (w 0x2a4e28386870fc9 0xc9c3e483631519 0x18b43e58a8f0f9a 0x77c4ff4a8d8c4e))) (q (q (w 0x2a5625584b4951f 0xf1c1e78a8d0036 0xbb2546c05103be 0x2a6625d8a978c22) (w 0x1acc35687410e06 0x141c32987890f1e 0x1f9454dc37109e6 0x18c432086450fc6)) (q (w 0x6c1eb84b4953b 0x12a454e862101b2 0x2a3c3e58a8d0872 0xfd43ea8a610f82) (w 0x77c1f283c707f2 0x2a363ef858100a2 0x2a3e3448a7d0fc9 0x188425a803113f5)))) (q (q (q (w 0xdfc54949fb83be 0x1c2c3a083030976 0x19540f28a7e9527 0x1acc37f878905d6) (w 0x2a3c3f184f31526 0x1c6c5344a7f8c4e 0x141c25d87410d66 0xc3c3e486870fca)) (q (w 0xb3c53f4a8f864e 0x27ec2508a8f0f9a 0x14410583e5078e 0x1c0417949fb8c5a) (w 0x15d453fc6ab03ca 0xc42a683e30eae 0x1f9425a8507090e 0xd8c3e986890cae))) (q (q (w 0x1f0a547c6170c4e 0x1f34284830f036e 0xbb430882cf0976 0x35406b87410e06) (w 0x1e3c00d86b30d5a 0x12d432980310f12 0x18c454787e309e6 0x11cc23789fb0c2e)) (q (w 0xf941e384b7080a 0xd8c316805103be 0x129c26f8a4a93f7 0x18841868332951f) (w 0x294421c8231151e 0x27ec3ea83ff094e 0x160c02881df078e 0x18b454687df0b02))))))) (q (q (q (q (q (q (w 0x29da4fdc7cb0c4e 0x101452884a706c6 0x1441e389fb0856 0x1f2c3138a8d0b02) (w 0xf1c30b897893f7 0x27ec3e0805103be 0x1014253897894a3 0x29de02881df078e)) (q (w 0x2a34549c5b30fa5 0x1e6c3a28a08953b 0x1c3c38886ad0d5e 0x28261c585070606) (w 0x1f8c1bf836514f5 0x28243f286890d0e 0x1f2411087cd059e 0xffc23787d5153a))) (q (q (w 0x27ec3e08a5114ee 0x160c10583e50f96 0x1f224fdc627151a 0x2946316832d1526) (w 0x1e6c3a1c77d0e85 0x18444ec84bb14f7 0x28262838a090c1e 0x27ee5468a5113f5)) (q (w 0x19fa397c77d0e5d 0x1df43874a518c7e 0x19b4181870f8f36 0x2a763ba869e951b) (w 0x177a54fc0070de6 0x2a862b985770502 0x177c13d82810491 0xdd41bc82629547)))) (q (q (q (w 0x2a7654e873686eb 0x194a552c9c10a99 0x194a553c6ab0f16 0x2aae2a78aa992ba) (w 0xbaa556c3e11541 0x2a742144aaf859e 0x2ac62d287d8953b 0x139a559c5070975)) (q (w 0x174c2b94ab582e2 0x2ae61c583b6956f 0xc0a55dc5d30ae9 0x6ec0da4abd859e) (w 0xddc1bd8262957f 0x2b064d0866c86ef 0x6d40d7834b0759 0x1a9e35486a69587))) (q (q (w 0x1924354c2e10c41 0x1d5c2a44649895a 0x1d163ae8744958b 0xb841314ac78e22) (w 0x2b2e1c58abc9593 0x194a566c6410c41 0x273c3804acf8c66 0x2b460f282ee939f)) (q (w 0x153a569c4870a99 0x270c1d94ad592ba 0x152256cc54915af 0x273c17649b7936e) (w 0x2b6e2e488a2939f 0xeca56eca810ca5 0x2b861768adf938e 0x1522571c4870a9d))))) (q (q (q (q (w 0x267c2a44aa99552 0x2b9e15e83b695cb 0x8de14d82370455 0x1942574c64704c5) (w 0xd941dc8aeb9336 0x2b1e563830695db 0x2bbe08982cf0982 0x218a578c5b311cd)) (q (w 0x17443284af38b66 0x2526086894895eb 0x1942399c75d0e65 0x1ac43664af78bfe) (w 0x2bee080814e95f3 0x1a57ec48b0a99 0x54257fc6a10d3e 0x16cc438493b9276))) (q (q (w 0x2c0e0b781b09603 0x812582c063029d 0x2b2418b4b078066 0xbfa584c1df044a) (w 0x1ac43894b0b85b6 0x2c3610e82628e27 0x942358c6b10e11 0x1bcc1284709953e)) (q (w 0x2a7e1bf86868de7 0x1952587c7370851 0xaf44354b119336 0x1dac3b44b13890e) (w 0x2c5627f86868ed3 0x2c5e48786891221 0x2c6632285351569 0x1b1258dc05502a1)))) (q (q (q (w 0x236a58ec7010f1a 0x2c864358b1f8b4e 0x27be1c589ef14f1 0x6da398c76b0e61) (w 0x190c310834d0692 0x38e07182e68693 0x1e5453c860f13b1 0x1d543598b238e16)) (q (w 0x16cc4324b258a9a 0x2ca61918b0a964f 0x153a595c71f076d 0x24f2596c1511272) (w 0x17542ba493d8646 0x2cc6307866c965f 0x1a4a9c953029d 0x1bfa34cc69b0d32))) (q (q (w 0x15dc4874b33929e 0x12fa59ac1e503d6 0x2b1e08982cf158e 0x2ba259bc1010981) (w 0x18c458a4ae98b8a 0x1e2c3ad86530a92 0x1c7439086ab0d5e 0x13fc5624b158772)) (q (w 0x5c421c4ac58d56 0x1df63be86c69673 0x2cf60a58b3b8e3e 0x28244034b3f876e) (w 0x15457d4b418fde 0x2d0e1c4830895f7 0x2b962838ae51565 0x8da5a2c63f0d01)))))) (q (q (q (q (q (w 0x434408423783be 0x205c55f87f4968f 0xedc1dc839106c6 0x11bc43587b1057a) (w 0xbba55fc47307ea 0x5425a4c151163a 0x277c3a04b4b80c2 0x16cc46b49df8772)) (q (w 0x2bec0644b4d90da 0x1ecc36181bb1586 0xabc15f86b30fee 0x27bc10e870b06c6) (w 0xb3c5a68abd14fa 0x206423984670716 0xf1c2028887113e 0x141c27f80510416))) (q (q (w 0x1b0c0a54afb8a1e 0xf1c2538a4a969f 0x1fda525c05103be 0x298c57d4a5f94be) (w 0x1440ef83c71496 0x141c27f86890b02 0x16cc53188d695f7 0x1440ef83c710da)) (q (w 0xc445368a638b02 0x2bec5a8c2210c5a 0x2afa57dc4ff0a0e 0xedc2a6837f0916) (w 0x5f255fc71b0eaa 0x6dc1a4818d01ae 0x2acc40b84a1036a 0x2afc35987411296)))) (q (q (q (w 0xf942d982bd110a 0xd2623784730866 0x263425089790fd5 0x1aac3a087011566) (w 0x15343aa87570d66 0xd24431886b090e 0xf1c25b840507ca 0x2afe2d28b008693)) (q (w 0x190421c84b507b6 0x131432c86210b8a 0xd245a88b4d08de 0x160402881df078e) (w 0x8844fd862715f6 0x18b4186830f0622 0x19044e884388693 0x11e420f4b018c42))) (q (q (w 0x1acc3aa80270a9a 0x10e400d8741079e 0x128425484ab1566 0xf941e388771602) (w 0x544535854c96a3 0x2c02535c7550d86 0x169c4854a8b9516 0x29ac1e783d51516)) (q (w 0x18842e28b0094d7 0x1acc3a08ab30942 0xfd45318b5114d6 0x18b4186834907f2) (w 0x77c1f283c70442 0x189c57d858100a2 0x2824478434993f6 0x180c2a64a639152))))) (q (q (q (q (w 0x1c743ab83b914d7 0x263433487010d56 0x1d043ca8ab30c1a 0xf3c20f4b5186c6) (w 0x153416684791516 0x1acc37f875505da 0x282443f836316a2 0x297c1f283c71682)) (q (w 0xfe41fa8a6314c2 0x82c0ef83e5078e 0x2bec344858100a2 0x298e2438b2494bf) (w 0x2212545c7ef0fea 0x1c6c1d98363090e 0xe2c5918b250d66 0x46c06781849647))) (q (q (w 0x10ec35b86c1011e 0x1bc421c869b0d3a 0x204412885330dde 0xe441c2838f0572) (w 0xee4010803700ca 0xbcc0a581510766 0x1b5c38086c70e42 0x1d6c35586ad0d5e)) (q (w 0x121c2a687570eb2 0x22741ff8a4b06c6 0x20c445388a910fe 0x2a2c1e38b23113e) (w 0x227a08dc20b15f6 0x25e425388d714c6 0x82c0ef83c70236 0x8e452f8afb00a2)))) (q (q (q (w 0x12844bc411b8c5a 0x1d045a88ab30fde 0x121c2a687550d66 0x46c504887f113a) (w 0x18b4199823914be 0x82c0ef83e5078e 0x189c1a48afb00a2 0x1c04176411b93f6)) (q (w 0x273c2a643498d56 0x1a6e1b182cf090e 0xffc4738a77100e 0xf9457788f707f2) (w 0x25e4403469d8416 0x1c2c35986ff131a 0x44c56383070942 0x1a7427f8a4b11ee))) (q (q (w 0xf941e388af059e 0x225c028820b03be 0x27ec313811b0d12 0x2c5c0178a888d3b) (w 0xd8c2558a5b0036 0x298418688071602 0x16cc47383f50c5a 0x249c34e822110fa)) (q (w 0x77c1e3811b112e 0x1a24326858100a2 0x1444ff411b8c4e 0x46c34ec3c703be) (w 0x1b06191862c8237 0xc1a36bc32d0c59 0x205a4e7c4bf0c22 0xf842bb4a4b8b66)))))))) (q (q (q (q (q (q (q (w 0x298e349862694bf 0x12fa53bc5b311c9 0x1d044e74a8b8c22 0x2cec0a749cf8e16) (w 0xe2c56e4aef8772 0xaf45764afb8c66 0x2c8e1d386869603 0x13225a0c5b30fd5)) (q (w 0x15245a8c10109fe 0x77c1e38a6096a7 0x169444e4a6180a2 0x199c2a1869296ab) (w 0x6ec3d54b578236 0xee41bf82bf036a 0x40435787210766 0x2d662a684c10eb6))) (q (q (w 0x2ab415f8adb15d9 0x5b40dd801b0f56 0x1a1c0db81b50c62 0x1a556c8a9115a) (w 0x1cdc350869f1696 0x1d6c2a784ef0852 0x1c8435686af0d8e 0x2ab41bf83b30e3e)) (q (w 0x226408081070222 0x22b41b288a71062 0xb0c065469f890e 0x1943d581bb0126) (w 0x1ab4363814f00aa 0xe841d982630e3e 0x2bba350c8a906fe 0x6ec3d58065057e)))) (q (q (q (w 0x2ab40a180dd0366 0x2d64280869f0d42 0xf941e3894b1022 0x121c44f88ad06ca) (w 0x6ec04980c681bb 0x1a1c3d5881115d2 0xdfc15782bf0a12 0x1d541d983b90a9a)) (q (w 0x3743a086b30e36 0x121c44f88ad06ca 0xbb4307865281bb 0x1aac380878b0287) (w 0x1a862a787570d3f 0x87406e87ef09e6 0x11bc44e8487164e 0x11cc23383ff07ea))) (q (q (w 0x1440ef842b08b2 0x22b41b285810b06 0xb341bf8ae081bb 0x191431086870d8f) (w 0x1c741d947378952 0x1c0434386ab06fe 0xd9452982ed0c62 0x22c06287aa8e83)) (q (w 0x15405a82af08f2 0x5441dc854f1482 0x1b1438e87570db6 0x1e2c3c886ab0d5e) (w 0x2b143804aad89e6 0x13cc1b282ed0e82 0x1adc3c186ce8e83 0x120c26c808f02d6))))) (q (q (q (q (w 0x29040c380210572 0xee42a7854905e6 0x1b6c059819902a2 0x1b1438e87570e06) (w 0x1abc15280af0162 0x1e4455686ab0d5a 0xb44329878b0f1e 0x13cc3a0860f05a6)) (q (w 0x29843f740af86ca 0x22b445780dd015e 0x46c4fd858300a2 0x1c2c55e40af96ae) (w 0x2d3a058c71b0d66 0x37608989cf0d66 0x82c1f283ff0fee 0xf9406e46ad93f6))) (q (q (w 0x2d3c5a8854c8d5f 0x1f9a35bc4a70eaa 0x40408584c90a76 0x10e41ee84b48d9f) (w 0x1a1c09886450036 0xe243f3853b0992 0x1c2c367830906fe 0x1fd424386b70d66)) (q (w 0x1abc3fb83f9094e 0xf1c40088070d5a 0x160c028820b03be 0x29844fd80af16ae) (w 0x129c5a9830687bb 0x1aac47b870b0eae 0x1bfc3808ac70d66 0x1d0452982ed0c1a)))) (q (q (q (w 0xf941b283dd09e6 0xb3c5ab85830416 0xbb21eec9fb015e 0xc1a356c6cb142e) (w 0x13fc38584c90202 0x201435b869b0d66 0x129c4728a61090e 0x27ec167820b07f2)) (q (w 0x37447a469b8236 0x82c1f283dd0d36 0x2be057811b13f6 0x376260899f0a99) (w 0x205a1eec5b310f9 0x18cc54d469b821a 0x1ace16683168d5f 0x88443d83f514ed))) (q (q (w 0x2a2235bc11b015e 0xee4487871d14fe 0x20141b182bd14b6 0xf1c35b8a61080a) (w 0x88443d858100a2 0x243a35bc11b015e 0xbcc2d68b3507b6 0x1b1421c86ab0e02)) (q (w 0xd8c3108151151e 0x18b40338805061a 0xffc25388e514c2 0x248c43d86b707f2) (w 0x160402881df078e 0x27ec05782210236 0xf6c2d687fa8d57 0x2aa427984b50fd6)))))) (q (q (q (q (q (w 0x18c45478a610872 0x132431084ff0b8a 0x19643168311061a 0xf1c1fc83ff094e) (w 0x8842c0805103be 0x16b63558365015e 0x11bc33984df0a7d 0x1b3e30b89d08d6f)) (q (w 0x1b3c21c86450d25 0x1442a183c7080a 0x6dc3f346cf8b8a 0x19c00d894901ae) (w 0x1fdc3fa87eb0062 0x77c1f283c712f2 0xc4418784b500a2 0x150c35b86170c5a))) (q (q (w 0x16b436783f508e6 0x27ec08d80af0442 0x1b3e55f8b208d6f 0x1a1c381c30f0c59) (w 0x2c4a385c5430d26 0x141c43e474187ea 0x1d042a7494990da 0xd9438e87570772)) (q (w 0x18c438547418d56 0x1d043c6878b0ca6 0x2bc237811b0b06 0x18823a0c6ab06ca) (w 0x1c2a3c5c4ab05c6 0x1aac3a084f30d6e 0x11bc08d8583015e 0x1c2c57988848e17)))) (q (q (q (w 0x1a1a385c3f50d3a 0x24c57482630742 0x203c3f681bb0186 0x3742a7850909e6) (w 0x15403287a9090e 0x1d54504814f112e 0x44c4e787970d86 0x221c44a888510fe)) (q (w 0x1c2c110821d015e 0x160c1f281df0416 0x10d434e811b13f6 0xffc239846708de) (w 0x24ea385c62707ea 0x218c264806709fe 0x101425383270622 0x52a3a0c051078e))) (q (q (w 0x24bc4d689798202 0x1d7439287210d9a 0x121c2a7875b0ebe 0x13cc25b836b15f6) (w 0x13cc3a0887f112a 0x16b444a8a610fda 0xf1c202862d0cb2 0x189c34e811b13f6)) (q (w 0x19522d6c0510e16 0xf5444585c906d6 0x153c02a8479083e 0x1e243618755029e) (w 0x273c3f6879709e6 0x221c44a811314c2 0xf9410580af10fe 0x189c34e811b13f6))))) (q (q (q (q (w 0x2c52057c5ad07f2 0x141c44b8659857a 0x1d743908a688d9b 0x1b343a0c5490eb6) (w 0x29843f684f306d6 0x1a742c1888710c6 0x2bc187832707f2 0x50a366c5ad0c5a)) (q (w 0x25820a1c7910e0e 0x249442f88d3153a 0xf3c21c87371292 0x11e427f8505083e) (w 0x15408384d90882 0x61c0c5854f0a92 0x1b6c3ad81510296 0x1abc0a1875d0d96))) (q (q (w 0xf1c1f284f314aa 0xfe434e85830b02 0xd944fd80af064e 0x1b342d6862d0e16) (w 0x2a2452d87fa89b3 0x1fac3c5801b005e 0x77c53084d90d6e 0x2bc1938581078e)) (q (w 0x18b4028862706ca 0x249a26cc6cd0b5a 0x200232ccae50cb2 0x128432c84f301f2) (w 0x21dc3c586210036 0xd9426c85c511e2 0xf1c1f281df0d9a 0xfe402885830b02)))) (q (q (q (w 0x2bc187830d064e 0x2252057c5ad0c5a 0x1a7431380af0d56 0x18b2057ca650236) (w 0x12b421c411b8652 0x16b6198862c89b3 0x239a32cc5b31139 0xcc431746ab87ba)) (q (w 0x1ade06b81ae8d5f 0xbaa366c3891579 0x172432746db95be 0xd3c1a686208e17) (w 0x17441b78650869f 0x1d6e4cf85468e6f 0x191c115839f0d0d 0xee21cfc1df04ba))) (q (q (w 0xcbc31642bb8576 0x25862d988849003 0x171c2e4857511f1 0x273c3cb87890ca2) (w 0x23a4444811306ca 0xbb24d6c7d71142 0x279418449af935e 0xc8c31449fb876e)) (q (w 0x6c42398b389413 0x11ce1e38975036a 0x81250bc5290ab1 0x15cc2bb80290bae) (w 0x295624983d1083e 0x1aac52a83d51541 0x77c43e85a71222 0x1a3c17489270b02))))))) (q (q (q (q (q (q (w 0x295631380af120a 0x23dc08989af060d 0x24b41b2820b07f2 0x189c05789050d1e) (w 0x295411088af059e 0x29961b282ec94c3 0x2bc482868f125a 0x88445782cf0c4e)) (q (w 0x13642644a7f94aa 0x209c47b897507fe 0xc1c36681010226 0x29fc380878d0e1a) (w 0x241449383c70416 0x88445782cf015e 0x14a453644d994aa 0xc1c3668101104e))) (q (q (w 0x1c04202878d0e1a 0x298426c8a7f0856 0x295411088af059e 0x241402883c70416) (w 0x11442ba44d9815e 0x7944bac5770d9b 0x1c743c6870105d6 0x1a3c49683650772)) (q (w 0xaf419488af059e 0x2956316833110fa 0x177c5508b070ae9 0x169c4888a5514c3) (w 0xcc4115887d04a6 0x1440ef862d0652 0x1f94174868f124e 0x2bc482858109b2)))) (q (q (q (w 0x1a7444b44d98c4e 0x1f420f44d989b2 0x15cc102844d14ab 0xec253fc3d10aee) (w 0x29cc40d83890162 0x29842158a7f080a 0x22241b285a711f2 0x1441e381df0416)) (q (w 0xaf4118890311fe 0x8ac12982a31002 0x1440ef811b1142 0x8c434485830b02) (w 0x189c26c868d015e 0x29862d988d88163 0x189c26c868d07ea 0xf442024a73815e))) (q (q (w 0x10e42eb84c90ae6 0x1a1c13186170c8a 0x1441e381df073e 0x1a3447f85830b02) (w 0x8c4057862709b2 0x107a1cfc22514e6 0x11342eb82050052 0x10e41e885770ae6)) (q (w 0x1014086881b0a6a 0x1441e381df11d2 0x1f5c11888ff0b02 0x23e41cf8a730162) (w 0x189c26c868d0b4e 0x18822c1c101015e 0x160c262862d061a 0x4042c0839f0ce6))))) (q (q (q (q (w 0x136434685a711f2 0x1b0438180af0c4e 0x131659e83b8873f 0xaf4344890306ca) (w 0x136434680b10fae 0xe7e1cf80af0c4e 0x1a341cf86c11111 0xe7e057862709b2)) (q (w 0x18b22c1c5a711f1 0x2c417486738666 0x2222058c231073e 0x136434680b10d3a) (w 0xee2058c0af0c4e 0x28ec316439f86d6 0x1a3405886230d3b 0x1c0e057862709b2))) (q (q (w 0xbac30681e51359 0x22241b282cf158e 0x44c4e787970dfe 0x1b5c45088e90fae) (w 0x16041f2820b0e06 0x21bc11086891206 0x189c26c868d0162 0x1b5c4374581815e)) (q (w 0x189c26c868d0162 0x4044d54703815e 0x129c497814b1036 0x1c74362868d1142) (w 0xb3c17687010f1a 0x240c381888906ca 0x21bc11088a10d12 0x136434685810162)))) (q (q (q (w 0x1f5a2c0c0af0c4e 0x2bc31185810d3a 0x2c431384d90d1a 0x146c1c8866c8163) (w 0x160605280c889b3 0x27e234ec5e30cd1 0x16220b1c16302ca 0x2409f41658aca)) (q (w 0x17c4131400b8016 0x1c0e29284c68e03 0x131a4d5c02f1651 0x132a4d6c4ad0a3e) (w 0x28ee09989cf895e 0x2332539c4a70995 0x18cc4954a7f8266 0x13c02883189537))) (q (q (w 0x2ab623885fa953b 0x17a62f485eb13f1 0x161a4ffc3c713fd 0xa8c1164abf8aca) (w 0x2b16022815e845b 0xc6418b8a9d0459 0x2502116c12d0996 0x124c2b049418a36)) (q (w 0x1e564dc8794953b 0x8b6116812d1485 0x19424dcc51f0ab5 0xf942c64adb8b92) (w 0x1d8a572c5e115bf 0x295c3bd47638ed6 0x1dda52bc6530ef7 0x2c4e25e8b07929e)))))) (q (q (q (q (q (w 0x2b120b7c16f06a1 0xa745094351809a 0x2b1602385889427 0x26a58ac61d05fd) (w 0x1a9c0034b2188aa 0x2ca628f84cc8d4f 0x6d259ac5270999 0x28c0644b39814a)) (q (w 0x261e1c8898696a3 0x19ba1d2c3a51441 0x178c1da8a219446 0x2d5e1fe841c96a7) (w 0x1c8a5a9c2bd16a5 0x1e7c1da87238e4a 0x11402480c0876b 0x514008814096b3))) (q (q (w 0x51602683148283 0x16125adc59b122d 0x9ec2ba4b5d8aca 0x18cc1da84d896bf) (w 0x1c943714b618722 0x2d8e31984d88dc7 0x2d963128a2f076d 0x2d9e472836b0fe9)) (q (w 0x2da65b183911449 0x2dae16d81251365 0x2ba413183a10d05 0x259623b896496db) (w 0x192a173c1e105cd 0x17042fb464b8b8a 0x10261e384088bef 0x101a2fcc5c10bf1)))) (q (q (q (w 0xf2c2b34407878e 0x10161e384048acf 0x8aa1f1c3c507c5 0x77c117422b83be) (w 0x17ee2e085fa845f 0x17722edc5bf0bb5 0x16fc2ef45dd8b7e 0x8160ee82048bbf)) (q (w 0x822103c1dd040d 0xd34071420983ba 0xd361908b6a81c7 0x2ab2509c1dd1425) (w 0x75c10b4aad8b82 0xb660ec82d8842f 0x17b21f8c3bf07e1 0x7540f845ed8b72))) (q (q (w 0x275e09b89d683e3 0x291251ec0751479 0xc9c3164a4590c2 0x2a8e2df8aa296d7) (w 0x2872239c1bd08e5 0x10dc5474a1d878e 0x17a62dc85e8951f 0x1a116c3010459)) (q (w 0x1a8c00346a58d4a 0x34e35f80d2800f 0x942351c6ef04a1 0x1bd412846bf8de2) (w 0x9ce37d827284a3 0xd0a16cc6fd05b1 0x1cd421443438e2a 0x1bc639c84288ddf))))) (q (q (q (q (w 0x10a237ac73b0851 0x1cfc22444298e7a 0x13763a484dc8893 0x184a37dc7710c25) (w 0x1e1c31e46138ee6 0x1b7e3cb86de8c7b 0x34a26ec79709b9 0x1e3437d40d38f1a)) (q (w 0x1af63b586bc8df7 0x1b82365c75d0d95 0x1d7422446e18eba 0x1b7639286dc8893) (w 0x1bba351c7830d45 0x1e1435f46ef8f06 0x1b9e3ba86e68d7f 0x1c9a375c7750dd5))) (q (q (w 0x1d9439446fd8eea 0x1e3b280068e2b 0x1bc2128c76504a1 0x1d4c35c46f18eca) (w 0x1aee3a986ba8d73 0x1caa369c7530da5 0x1d4c3a747258ea6 0x1a963a986a48e4f)) (q (w 0x1b5237ac7530de9 0x10c400d46d58e32 0xf261e4801a8863 0x6a1e2c3c50035) (w 0x232400d4719906e 0xeee1dd801a8e53 0x6a1e3c3c70035 0x10b400d43cb8796)))) (q (q (q (w 0x10de21b801a885b 0x6a395c8690035 0x22cc00d4735917e 0x1cee468801a8e73) (w 0x6a39ec8d50035 0x226c00d473f916e 0x1d3e461801a8e93 0x6a3a9c7d10035)) (q (w 0x220c00d475d9176 0x1dae3d7801a8ecb 0x10e200dc7f30035 0x20ec21c40198032) (w 0x3e00784388ee3 0x1dc200ac0150871 0x78c2b3443990aa 0x38e0f080e28acf))) (q (q (w 0x1ca20e9c1d30e31 0x20e41dd471990a6 0xf2e0f183ca8777 0x1cd2394c82b0e55) (w 0x20fc39c472b9096 0x1ce642e873a8e6b 0x1cfa39dc8610e79 0x20cc3a4473d9086)) (q (w 0x1d26427874e8e7f 0x1d723a7c7c70ea5 0x20bc3b24753908e 0x1d963d2876a8ebb) (w 0xc6a00dc7e90035 0xd94402476b9612 0xb44384477186c6 0xbb40f4870985a6))))))))) (q (q (q (q (q (q (q (q (w 0xf5420f41e985e6 0x5400c88cc8ee7 0xf123bac91f001e 0x23323c1c129023e) (w 0xc123c2c129023e 0xc123c3c389022e 0x25043c6c79f0e26 0x1e5e08b82cf0732)) (q (w 0x17743d2c2850cc1 0x1f4614e82c68f5f 0x28f412282750411 0xe9418b47e98446) (w 0x189451783b28fe7 0x3d439448378722 0xd8c41b483b81d2 0x22141f4888c906f))) (q (q (w 0x1a0c15583aa87d3 0x2bfa429c63f14a2 0x12f426084a507d6 0x21a62f1888c90ab) (w 0x220e1c88389115d 0x4a43c183c70835 0x168c445489b823e 0x22de2d189109167)) (q (w 0x236a45dc5a31145 0x243a45fc5a30b5e 0xdac3f648c38b46 0x1ebc32e48c986ca) (w 0x205c1c4889c8f5f 0x12d422887ae91a3 0x25064bf863f11ab 0x2c2644285a91115)))) (q (q (q (w 0xe2416789af12f9 0x28be5178624935f 0x2dbe094811f0eb9 0x24da5b8c2210b0d) (w 0xbc17f4b738b8e 0x198413d8a0c96eb 0x18fc3414a0d8cca 0x2de60828afe96ef)) (q (w 0x10a2518c5031461 0x132a5bdc47d0906 0x12b455a4b7d8c2e 0xc125bfc6410a66) (w 0x2e0608282d785ae 0x16c45c1c5a71219 0x2e1e2818548970b 0xc125c4c5310ee9))) (q (q (w 0x190c3304b8b8c22 0x2e3e05183c4971b 0x26a5c3c4eb170d 0x14ec2634b9188a6) (w 0xe64287866e9727 0x3bc07e83ba972b 0x2e661fb8416972f 0x1dd24a6c3f31299)) (q (w 0xc0a5cdc5390a66 0x5439d4b9d8c1e 0x32a5cfc927001e 0x2d425d0c09100f2) (w 0x24c0604b5180de 0xe543364ba38146 0x2de60878b78872b 0x2e963fa83f90ff9))))) (q (q (q (q (w 0x27525d3c10b0609 0x260c36149d5826e 0x25c64c189709753 0x2eae3af87550e26) (w 0x193a5d6c63315b5 0x4dc50c4baf8b7a 0x2ece29c84cc9763 0xd7c5dac6370ca5)) (q (w 0x2e845a888cc86bf 0x4c409b88cc976f 0x29fe09d8a7e9773 0x2eee14782910cd5) (w 0xa4614782910cdd 0xa3c1468b9d1775 0x2ef61fc84c6973b 0x29b25dfc3a716ed))) (q (q (w 0x16dc5d74bc18272 0x2f0e1348654975f 0x1e025dac3591769 0x14ec4124bc595f2) (w 0x11ec5874bc7925a 0x27e04f81a29793 0x2f2e2de85b90cd1 0x19a25e6c3f90b09)) (q (w 0x2f3e285854d08be 0xf125e8c3850765 0xe0c1d94bd38066 0x89418e4bd586b2) (w 0x6400a872a97af 0x9b45e14bd9801e 0x2f6e25389ca9787 0x2f4a5eec37f0cd9)))) (q (q (q (w 0x18ec3354bd383ba 0x2f8600c83c697bf 0x1cf25e8c35917a1 0x23c400c800f002a) (w 0x2f964c1866c97c7 0x6ec5db4be78e36 0xe6e38b839a976f 0x132a38bca7f0991)) (q (w 0xeca5f4c3fb0276 0x2f9c1d94beb8e46 0x1c7c1d94be786ae 0x2cec0a84bed8efa) (w 0x2fc64c1866e97df 0x198a5f9ca21076d 0x25444b84bf58c86 0x2fde30b84b492e3))) (q (q (w 0x245a4a9c9530611 0x129c5de4bf98b2a 0x2ff61fc841c97f7 0x2aa2540ca81159d) (w 0x545e94bff8c66 0x13cc1b58adc9803 0x2bae57583b295bb 0x300e28585030de9)) (q (w 0x140e2858503161d 0x142e4938019173d 0x205a5cfcbf10ea9 0x19ba5f8c8e70a76) (w 0x270c2a44c058f3e 0x3026344865e980f 0x1a1a58fc5b3163d 0x12142a74c0b88e2)))))) (q (q (q (q (q (w 0x30362798548890b 0x544607c9390a99 0x133c30d85889823 0x3ec07e801a9827) (w 0xfcc1fd8be0982b 0x305e2d3881c97c3 0x3066319838b15b9 0x306e38d89510609)) (q (w 0x307e1d98c1d8c1e 0x162a610c5a71145 0x308e1fc8bfb0cea 0x308c612c5a7120d) (w 0x2544184820b0422 0xe2415e83b70e36 0x309e1918c210216 0x30a61c4850f12e1))) (q (q (w 0x30a4615c5a71221 0xe2415e83b70e36 0xc8c6138c210216 0x305e5c28b1f182e) (w 0x12541e9c3d3083d 0x4c42d3872a984f 0xee2614ca6d01fa 0x2c461b485d11622)) (q (w 0x2c7c29d89d71851 0x14e426349d7982e 0x2ec439f4c2987e6 0x30b625380fd01de) (w 0x2c7a617c06f0839 0x305c5c28323185a 0x30560778c14985b 0xe2c4b8871b15cd)))) (q (q (q (w 0x13fc08081310e76 0x1ce2618c4c70996 0x3f4077873b1832 0x30ce2538bb1182a) (w 0xf1c0f08acd0871 0x30cc4e880ef0796 0x3f46148bb11862 0xe2c4b84c31894e)) (q (w 0x1614153822a92e3 0x1df45954c338b12 0x309e03c8c269657 0x305c4eb8c311859) (w 0x284424f49d7963e 0x165440f449f883a 0x11a420e4c17903a 0x170c2b34c2d893e))) (q (q (w 0x107401584149863 0x25c438d83b6986b 0x275c3164c378716 0xaac2fc49d7970a) (w 0x2e144eb86269873 0x30f625783c89877 0x26862a489a10cd1 0x30261fc6330cd1)) (q (w 0xe445f94c418146 0x23aa622c50f1887 0x312661d8c478b4e 0x17ea625c10b1031) (w 0xda41dc4c4d88d6 0x42c1c48304989f 0x314e22883e298a3 0xe244978c1d15b9))))) (q (q (q (q (w 0xe240d14c1d8216 0x15412141a38216 0xe1c109830298ab 0x85610a83068427) (w 0x153262bc2af048d 0x14c42634c598a1a 0x2d0e0858b4298b7 0x1614058c0b10b0d)) (q (w 0x194262fc66718bb 0x27043bf4c6186ca 0x14b4246855e98c7 0x319e347862a98cb) (w 0x2b12634c68d0c55 0x13cc43d4ac5808a 0x31b630684bc98d7 0x267e2a4899f0979))) (q (q (w 0x1ca2637c5a310e1 0x1cc1e44c71808e 0x1324237840698e7 0x48c0af4c758996) (w 0x19ba63bc06b037e 0x4ac0af4c798bc6 0x2aa4306899e98f7 0x2b5656a865498fb)) (q (w 0x31fe2c280af0b0d 0x15d2640c5090a99 0x15942b94c838aca 0x4bc09a8728990b) (w 0x3f40778728990f 0x322e11481649913 0x51616d81451279 0x2032646c4750bf1)))) (q (q (q (w 0x159463f4c8f8a76 0x324e2f286689923 0x215408381110d4d 0x2c3a64acb0f0852) (w 0x129c25a4c978dce 0x326e1ea84b49933 0x29ca0c0c1810341 0x128c4cf4c9d8276)) (q (w 0x327e2748501133f 0xda45e1cbc30771 0x328e08984be9943 0x5a637b86d302d1) (w 0x328c583cb070c49 0x22f2652c3c1077e 0x25443bb4ca78b46 0xb3c654c3050c4a))) (q (q (w 0x32b62b286209957 0xcb40a7806710cd 0x146c4b984c2995f 0x292406b83ba9963) (w 0xe2c4b94cb389c6 0x1a244698cb58a0e 0xefc1e08ca30226 0xec457b866a996f)) (q (w 0x1dbc38e87990f12 0xf0416783650df6 0x1bee1c586330786 0x189257bc2ad0369) (w 0x32ee3b78cb98eee 0x22f465ec3d51161 0xbb41b187f0997f 0x220407c8cc1859e))))))) (q (q (q (q (q (q (w 0x330e06b8b970776 0xe0413382510c79 0xbac1dc83870716 0x231441a83630766) (w 0xb3c3588723084e 0x33162d488bc8c7b 0x330a516ca2d0c49 0x330e31287810d62)) (q (w 0x12fa663c5af1161 0xf041df8101160e 0x17bc1fa85849993 0x333658384ba9997) (w 0x2602532c2cf14c9 0xefc6584981894e 0xeda658c1170782 0x16d44334ccf857e))) (q (q (w 0x6400783ba99a3 0x335623681b499a7 0x189266bc5ab10cd 0xa041024cd98efe) (w 0x33761fc841a99b7 0x189266fc3470cc1 0x1b9c0f84ce18ef2 0x33962cb88c099c7)) (q (w 0x339e06b80f90775 0x7ec674c5651511 0x33b61ea857899d7 0x2262677c6b105d9) (w 0x337c0be4cc39986 0x337e673863f0d12 0x44c559850712e5 0x2922678c3c1077e)))) (q (q (q (w 0x33c445a8cf3894e 0x337c469838b0776 0xd1c673817c99bf 0x1a3c52486170cc2) (w 0x3d43e74cf18776 0xeec67888b919be 0x2dd61978b7499bf 0x232c6598cdf1131)) (q (w 0x12442af4cb39986 0x337e2d988b08abf 0x328c4b6c96d0295 0x11bc2654cf18226) (w 0x1b640c34cf58992 0xcb443346d985da 0x2e9e1678ba699ef 0x32ca67cc68916ed))) (q (q (w 0xdc436c4cb381ae 0x2e5c44046d9859e 0x1fc445c84f30db2 0x293236cc161119e) (w 0x2936571875712b6 0xabc1214cfb86ca 0x82c67fc1e519fb 0xd9456382eb0772)) (q (w 0x32bc4408ac7859e 0x1c8c033862d10ce 0x2be40a780550d62 0xefc1e08ca30e8e) (w 0x1c8c5634caf8226 0x2be40a780550d62 0xefc1e08ca30e8e 0x34064408ac78226))))) (q (q (q (q (w 0x1b62681c5370991 0x1b66659889919ce 0x2842673cc1b0765 0xcc44334d0587f2) (w 0x342631989d89a0f 0x22f4685c5a710cd 0x44c2614d0d8662 0x2e9a687c3c1077e)) (q (w 0xb3c3094ba78732 0x184e31983c30782 0x22645cb86fb1101 0x189a659ccb3119e) (w 0x32cc4698d118d1a 0x1b6666188cb0db2 0x1322659c4a7098d 0x1772661c4c7009e))) (q (q (w 0xe241db4d1388a2 0x345e2538cc29a2b 0x219a68cc6d71101 0x1d420d4d1b8b36) (w 0x22c445e83fb07aa 0x18b419985990b1e 0xcb468d4d1d828e 0x347668e8d1f8c5a)) (q (w 0x1f3c31683311a35 0x347636c8d1d1a43 0x89c691c4750bf5 0x52692c5890b0a) (w 0x1d420e8a1108d2 0x169c2d288671162 0x13846928565117a 0x330a270c403118e)))) (q (q (q (w 0x19d43134d278c36 0x162c69384e11a53 0x3132270c4030b12 0x161431384cd0cea) (w 0x22f44588565083a 0x88c43385a70b66 0x13840268227008a 0x12b400a44e18806)) (q (w 0x284426584cd08d2 0x349e022804d083a 0x1332695c137099d 0x16240268b351a4a) (w 0x13844604b358806 0x132a270c6d91a3a 0xcc46854d1d809a 0x219c1968d009a17))) (q (q (w 0x22f468587cf0b4e 0xff44da4d01919e 0x15945628caf1162 0x34962eb8204936b) (w 0x541ed85730aee 0x2004071862109c6 0x19c44da87cf0662 0x34042b28c910bde)) (q (w 0x2444c88c70c5a 0x22e427088b50db2 0x189c34488cf1a22 0x26d62d9886689c7) (w 0x3432309c6131101 0x44c2f087cf1922 0x1e741c589730cde 0x2acc283862d0e8a)))))) (q (q (q (q (q (w 0x34b61e083bf1a1b 0x1072697c5a71179 0x16141138d31989a 0x34bc2b28165158a) (w 0xff4316832d10ce 0x26d619689b49a67 0x220469988b10c5a 0x22e434788cf0df6)) (q (w 0x156a696c8d31a5a 0x34b43134d35837a 0x22d436c889909c6 0x185462f44e389c2) (w 0x34b62d288bc8db3 0x19fe33f8c390d05 0x233c37d8d1f1101 0x189c346868f11a6))) (q (q (w 0x226427188c11172 0x34e61ea85729a6f 0x2b1e4408ac70f9d 0x19ba69dc5071a11) (w 0x34f628385e30716 0x18b42d6832d158d 0x34fe34488cf158f 0x234c5598a7b1a79)) (q (w 0x29ee1e083bf1a7e 0x346a69ec2cf05d9 0x230469b862714f6 0x226427088b509c6) (w 0x138e167898a89c3 0x3dc0788cc11101 0x1e043588ca50f9e 0x226427088cb0c4a)))) (q (q (q (w 0x34de25389d094f7 0x329c69fc4a71935 0x35064658cc71196 0x22d2654c60f1951) (w 0x13862708a7b1a82 0x139632184e502f9 0xf0c1e082cf1975 0x329464c88b48787)) (q (w 0x88c2c44a7b87aa 0x32ee1fe8ca58aca 0x330a6a0cd171169 0x1a442ad4d438c2e) (w 0x24bc4f287869a8b 0xeca6a3c1c11026 0x14a44ea4d4986d6 0x32962018ca49a97))) (q (q (w 0x33626a6c0f71101 0x353e0a78cd98d96 0xee2669c01519a5 0x231c6694a2f945e) (w 0x354614385de99a7 0x1f3a6a9c5650aed 0x355644c80f714f6 0x329a6abc52d0ab1)) (q (w 0x334a663ccc71aaa 0xec26aac51f0a4a 0x3b41dd4d598716 0x129c2948a491a82) (w 0x328c62888b51026 0xf041df80f10f9e 0x253c3c08713059e 0x220444c86250eee))))) (q (q (q (q (w 0x19142734c51998e 0x11ac3424d418a42 0x31446604d5b88d2 0x220431287810d62) (w 0x1072628c899198e 0x185c32e4cc1810e 0x331e225844d096a 0x233c37d88011101)) (q (w 0x3576346868f11a6 0x1a3c46986fb119d 0x56c31546fb8d1a 0x200444086fb0ac2) (w 0x232c37d86269abf 0x25b26b0c89918a2 0x357c3e78d0f0226 0x5245d48d0892db))) (q (q (w 0x22c43328067119e 0xbec25a83cf08a2 0x42c1968867094e 0x149c315881311a6) (w 0x1f3c4b688b50a52 0x5a24b6c4ff1abe 0x6841b58369052a 0x24bc5ea8b430346)) (q (w 0x22d429488130216 0x1c4c37187431a1e 0x34243cf879b0e46 0x1a3c46988cf0716) (w 0x20d427f896d0d1a 0x1f3c2138005118a 0x2540cb40059abe 0xafc3f887ad0392)))) (q (q (q (w 0x24bc1db835306d6 0xe2c34788cf09c2 0x232c44c868d11a6 0xda457a416998a2) (w 0x20d63be814a884f 0x22640858b3d02d1 0x25b60de855882d3 0x22d257acd17172d)) (q (w 0x82c1848af50226 0x178445e85650b0e 0x25a43358adb1182 0x1c744c1895112b6) (w 0x1fc41b583b30e36 0x18cc0b4881312da 0x1a3c46988cf0716 0x146af87cf0d1a))) (q (q (w 0x31444658d611102 0x220400285571132 0x314446588991ac2 0x5a61c58304800b) (w 0x2ea60898af5859e 0x232a687c58f1179 0x32f26afcc510c4e 0x231c2b28aa1136a)) (q (w 0x18b419688671a5e 0x1bec4408d1f1182 0x357c3478899000a 0x234a002cc511196) (w 0x12a46a08b970c26 0xef41df840f0e66 0x11e403384e11132 0x12b46614613800a)))))))) (q (q (q (q (q (q (q (w 0x328c396840e8e67 0x19c3098733116a 0x22641de83c1077e 0x156a309c00508f2) (w 0xb3c37d83651a8e 0x1ccc45a80f71102 0x1cb662888cb1132 0x12a452480e90775)) (q (w 0x22c430987cf0e5a 0x1cb66ae86268c27 0x2a8469984111865 0xccc2cd8d2f1182) (w 0x1cb4313862d0d1a 0x232c44c88c70c26 0x1934118800518a2 0x334c2468cde8823))) (q (q (w 0x104600284110c27 0x104430a861b09cd 0x1046002861309c2 0x233c270c68f0c4d) (w 0x104662888cb0822 0x234c40983991961 0x22d466985210a46 0x22642088d5508d2)) (q (w 0x1bec68c4411800a 0x314446588991abe 0x34b2208c41110ce 0x22c42cc88c1190a) (w 0x1044249844b089a 0x34344604005800a 0x18b419888670b36 0x32dc3e783c1077e)))) (q (q (q (w 0x1445c86670d26 0xeea208c8990c4e 0x107c01780db158a 0x3214550844d096a) (w 0x159446383d51512 0x234c344862d1a02 0x36e44c86270822 0x341a309c36505d5)) (q (w 0x22c465787cf0b66 0x1a24467889901b6 0x1044469862d0c4e 0x22645638d1a8df7) (w 0x10444698689119e 0x166445844118c4e 0x104406d88c08e5b 0x166437d88c081b7))) (q (q (w 0xeea06dc0db1162 0x13246618a4901aa 0x1046253854d09fe 0xee417580af19fd) (w 0x19d41678365098e 0x22f41968c911102 0x169402a88671182 0x1cbc20785b30b32)) (q (w 0x1d7c3ac87230d62 0xefc253862d0822 0x19343498899077a 0x36c45a88b10c4e) (w 0x22d21dec0051172 0x10461de80db1a7e 0x334c1dd85310e65 0x29243f883cf01da))))) (q (q (q (q (w 0x253456a84f3096a 0x19343498365094e 0x189c20888bd0b92 0x36c45a80051172) (w 0x275c67b43bd877a 0x342c3e783bd1102 0x22e43168411117a 0x36c45a8627000a)) (q (w 0x1f3c69f8c3a877b 0x18b4196880110ce 0x121c45880db116a 0x104600288b9077a) (w 0x14c431080df14d9 0x334c2b383bb151e 0xf3c1ea83d707f6 0x129c20f841d129a))) (q (q (w 0x20e40a38333010a 0x122c3d68479118e 0x36c45a862d0d26 0x22e41de84871162) (w 0x104431380050c9a 0x30ea208c8c11a42 0x1f3c1998c330aca 0x214041806f10ce)) (q (w 0x18b420883f9083a 0x122c24387ad1162 0x1445c83bd08f2 0x30ca1dec0db116a) (w 0x30ec2b281651a4e 0x22e4463832d10ce 0x104645a83f9000a 0x153430187131809)))) (q (q (q (w 0x4045d58c37060a 0x129c5fd89cb09fe 0x22e42088881059e 0x1a24469838b000a) (w 0x22d431688990c4e 0x10461de88cf01b6 0x16222b3c4af1395 0x1bee1fc8c331a4e)) (q (w 0x219c37d85651a5d 0x231c20887cf0b5a 0x343a208c0db116a 0x230425384b507aa) (w 0x104606d88b50822 0x1cbe38886cb0295 0x19ba3d6c38b12a9 0x132427f89559346))) (q (q (w 0xcc43e787ad0202 0x220416784a70c5a 0x22f464885e10dae 0x23042d985a510ce) (w 0x104445884870e5a 0x233c34488d30716 0x1445c8899077a 0x1606d88b50c4e)) (q (w 0x22c206dc5650df5 0x232c44c85af14f6 0x144658ca7000a 0x10462d188ca877b) (w 0x10723d6c3d50829 0x299444c49a387ea 0x1c403d83ba936b 0x29ee284854893af)))))) (q (q (q (q (q (w 0x912547c407098d 0x3dc3e74ac78446 0x1ac44da4b97877a 0x2e5c44086250f02) (w 0x233e00288cb119e 0xef61de80f10f9d 0x1e041de863d0fe1 0x193444c83c30c4a)) (q (w 0x1600288cb119e 0x160028b971101 0x272c043815d0459 0xfe4672422d825a) (w 0x1408d88cb0836 0xb8c257822c877b 0x141de80730776 0xeee25684c8845b))) (q (q (w 0x284a116c0f50459 0x91c18c831b05c2 0x219c1108325048a 0x231c2ce85b51182) (w 0x232c09683bd800a 0x8b445880050236 0x141928cd08787 0x275c17183188c7b)) (q (w 0x16d446088670442 0x4b431e88998b3a 0x2264002463d800a 0x22c431e83c29133) (w 0x1408d88cb045a 0x15dc66d8572845b 0x230231ec61b0787 0x7942bb85650b3e)))) (q (q (q (w 0xd8c3c086b105e6 0x3c43f88625118f 0xca4465832510ce 0xc8600283211102) (w 0x15da467c0f50c79 0x26cc166861d15a2 0x40428488d31026 0x253c25f84bb1566)) (q (w 0x18943c087770d62 0xc8400283c1077e 0x204a4dac22d116a 0x141c28488d3069a) (w 0x26d44408ccd000a 0x8b445a83c1077e 0xd8c1d9434d9172 0x1c8c07b8881136b))) (q (q (w 0x12ec0cf86250f02 0x1fc465c894f097e 0x57c4c981c71026 0xc841e083bf1992) (w 0x67e1a6822d116a 0x275c3f888c710cd 0x35340cf80e901e2 0x884122419f8c4a)) (q (w 0xd3631688ca845b 0xee20cfc321033e 0xef2190c2bd0e46 0x18b420843bd9132) (w 0x232a208c19f117a 0x2266194832519ae 0x67c45e80050822 0x23041108866833f))))) (q (q (q (q (w 0x104600285910b56 0x25fa463c087083d 0x88418c49d78d16 0x2e5e217854095a3) (w 0x1622602c2cd05d9 0x2304433861d143a 0x10442c885ab0632 0x22c41ea83d7117a)) (q (w 0x20e431688cb077a 0x32fa1dec19f000a 0x232c43385ab0b6a 0x141de8329064a) (w 0x226445e43bd833e 0x141de878307c2 0x3312208c19f1072 0x1e0c1eb88b107c2))) (q (q (w 0x67c41c8005077a 0xc720cfc411069a 0x1fc122434d874e 0x10461b283b2877b) (w 0x30f22c8c977060d 0x1e0e26684c90806 0x20e620180a313b9 0xbfa44cc2a10bf5)) (q (w 0x8124eec1fb05ba 0x15944dd40338066 0x98c1bb8bf4943b 0x5400c874e97eb) (w 0x1ada61dc7df001e 0xd2c0be46b781aa 0x123424980148697 0x31461d28b44987b)))) (q (q (q (w 0x254408989770609 0xd141314ca7929e 0x32be330865d050a 0x32c606c82f705cd) (w 0x316a384c70905d9 0xd2c0d74c5b895a 0x18cc1b88a5c8697 0x7d4161824294bb)) (q (w 0x186c4e84cb780ee 0xab423b85f8997b 0x331622d83f0997f 0xe2c664c507147d) (w 0xcb42d38828999b 0x7540ec861299a3 0x12f44cc89428c27 0x2c1e28d8391160e))) (q (q (w 0x334e279836b1551 0x74a66bc3e50981 0x1a245044cdb81aa 0x2fb65f6814a9413) (w 0x64e06481930189 0x5424fec13b13f9 0xa741204cdf978a 0x2c1e0868b0699cb)) (q (w 0x12f267bc9831285 0x89455f4d0189fe 0x341e1fc8164957f 0x5424e6c9cd0979) (w 0x640e9406380c6 0x2fea685c00f002a 0x33ac4244d0d89fe 0x165c2d1883d109a))))))) (q (q (q (q (q (q (w 0x215c2d888290b5e 0x343e089830699d7 0x2a2268cc1ff165d 0x189442b4d1b8c36) (w 0x20e603688389a3f 0x15fe310857f099d 0x20a2690c5651799 0x1c3c3354d278dae)) (q (w 0x171c6414d2d8716 0x14cc29c8d0a9a67 0x141c3344d0b90a2 0xbf45444d478c66) (w 0x166c4268d4d8aca 0xcb466888291092 0x16cc6934cd18c5a 0x349c668883c9a4f))) (q (q (w 0x184c4164cd199d6 0x1012309ca1519a2 0x349e2c38ceb88e2 0xff42c44d559376) (w 0x1c745344d5d8446 0x3344416861306ca 0x189442b83271052 0x20c26afc6130ef2)) (q (w 0x7640eb8d5f1a1e 0x20a2687c6130e1a 0x20b41b2833114d2 0x1de438e8d1f19a2) (w 0x343e3098d0f0f8a 0x107a309c61319c1 0x11342b94d1f889a 0x215c687862c9abf)))) (q (q (q (w 0x280c17746138c26 0xa1c2ee4d0f8c4a 0x7646874d6188aa 0x343e668882d03aa) (w 0x358e30984e110b5 0x2aca6b2c3530cc1 0x1ac41774d6787ca 0x20b40ea81d90ebe)) (q (w 0x9c31e4d6999a2 0x20c425a841f16d6 0x182441e89ef07aa 0x35a42a68479090e) (w 0x141c66881d903ae 0x216c313868910be 0x35a66b188450c26 0x20c44f786091649))) (q (q (w 0x21242d3882916d6 0x141c0ec81d71ad2 0x216c313868910be 0x184e6b188450c26) (w 0x75c53c84db0e19 0x334441681d503b2 0x136e50282ea83b3 0x215a2c0c2c10b01)) (q (w 0x184e30988459a1e 0xeca42bc4690ac1 0x10f427d485b8722 0x343e2838548964b) (w 0x2aca6b1c1350369 0x116e5e7845b0c1a 0x15320b7c2e102dd 0x2b944e64d6988f2))))) (q (q (q (q (w 0x9ec2ee4ae58982 0x35b618881649ad7 0x21345ed83f901b6 0x166c3168849107a) (w 0x214411885a70b66 0x336a6b7c6131082 0x106c26580270086 0x210266dc6131082)) (q (w 0x35c641e86131a7e 0x184c42084a719b5 0x15b430383b699b7 0x1c344a887610e36) (w 0x342c40483891686 0x2fec66d83cd079e 0x21242c7884d07f2 0x7540eb883d1ae2))) (q (q (w 0x21045b5883103b6 0x7566b788290c26 0x161410e86751a45 0x189c2538165098e) (w 0x19d462f41db8aca 0x76631381d910be 0x188406f8a4903a5 0x100c3138c5f0ce2)) (q (w 0x15940ed81d90992 0x166442685a51092 0x20a45b5883103aa 0x184c42084a71ade) (w 0x217c3978aca83a7 0x764264810103a6 0x1664424884d0aca 0x2dac41881d50b4a)))) (q (q (q (w 0x129c668882d03ae 0x35bc41486131082 0x20f406d884c83a7 0x169c2d9859b1092) (w 0x18b419883291052 0x210442881d30f8a 0x15944de41d38c26 0x75e090856683ab)) (q (w 0x1f3a0e9c1d31089 0x11546a8419f833e 0x516191814483b3 0x20e20edc4a71a05) (w 0x243f44567826e 0x1d8634589408c27 0xb2a3e2c2b91621 0x2672164c2c904a6))) (q (q (w 0x1d430942cb8d12 0x21e404287ba8c27 0x21e403a88cc8f9f 0x202606a89ce8fd3) (w 0xbba414c0191801 0x1a2c528482d83de 0x20e619386289063 0x164241ec4510cc9)) (q (w 0x5322c8c951129e 0xa8462648418226 0x21264858bd8908b 0x912426c1070979) (w 0x153a428c071043e 0xa5c2f6485f98c6 0x143c28488f69283 0x20642838826937b)))))) (q (q (q (q (q (w 0x16bc47249bd937a 0x2c463388620939f 0x28fa5ecc5f10d0d 0x300608b851b0732) (w 0x1c062c685c10e01 0x294242bc8570ab5 0x18346494c638d12 0x295e52b86249927)) (q (w 0xe2c1678c1b0761 0x10c02384cc9837 0x26b61fc89ac99a3 0x336e31c85110cd1) (w 0x12f2681c1c3035d 0x19aa685c10d0a26 0x145c4fc4d239952 0x2efa6a8c1d30a22))) (q (q (w 0x10f42a44d6f8d16 0x74c0b14d718a9a 0x17a60e985e882c7 0x1a620f4c1d303d1) (w 0x74c003469983a6 0x1a9e0e986a6800f 0x1a9257fc1d315fd 0x74c37b46a583a6)) (q (w 0x1be60e986f88def 0x1a8a379c1d30de5 0x74c35f46a383a6 0x9460e982508d7f) (w 0x27e242ac1d310a9 0x74c5bc49f983a6 0x32560e98c9496f3 0x1ca20e9c1d30e11)))) (q (q (q (w 0xf5c20d470981da 0x143c5988ae09ae7 0x1bb410b4d758722 0x1bc43a646ed8d4a) (w 0x23b2592cb250de3 0x35de46b88eb19d2 0x162a6bcc56516e1 0x18b45ed83f90622)) (q (w 0x2fae5f5879e9af7 0x1ad26bac3911aea 0x19ba6bec0690d32 0x543a94d7f8a0e) (w 0x360647f8019001e 0x1f6a6c1c6a70851 0x4cc2644d858b2a 0x7ac1774d87895e))) (q (q (w 0x362e30c865c9b13 0x13da586c1df1619 0x15e2377c6ef0e96 0xbb444b42018402) (w 0x3636329860f0c66 0x363e129825d06f9 0x16226c8c31f1615 0x36561118d938806)) (q (w 0x365e2828501161d 0xc5c564c2191591 0x1fca6ccc3270636 0x1a1a564c31b1592) (w 0x27944974d9b874a 0xc124f2c389060a 0x34e26cec2cf0226 0x24fa6cfc5c30b7e))))) (q (q (q (q (w 0x11c2024da1937a 0x36961f2858a9b47 0x369e2c380510b09 0xfc26d4c5c30b82) (w 0x34aa37ecb0f0dfa 0x3540af4d2b8806 0x36b631989689b57 0x2a3a6d7cd9f11c1)) (q (w 0x27e2547cd17094e 0x166c43b4db18ba2 0x36be6d7890a9b67 0x44c2604db58b32) (w 0x193e319864e9b6f 0x2cde18e83e5166d 0x328a6dcc6631245 0x15ca6ddc3070c22))) (q (q (w 0x964019c5750066 0x12f212cc5c30b7e 0x35c1e34dbd822a 0x44c61b40318062) (w 0x32d42604c378a0e 0x17045b84dbf8a0e 0x2cc41814b718b86 0x1e043bb87131306)) (q (w 0x2e2e5c58ca29b83 0x253c3c087130226 0xd946dc4dc38eee 0x36e61a985bf0b8a) (w 0xc526e2c1250635 0xd8437c4dc785b6 0x271c1d84dc986aa 0x1ec0fc82449b97)))) (q (w 0x3736041841c83f3 0x373e12c85951215 0x37461bf81010639 0x34726e9c2af16c9) (w 0x16fc2ba4d1d80a2 0x166c48a45bf8b86 0x161c6d4822a9bab 0x97e2e1825f0b82))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(3,1805979735667294212),(5,963857191877664901),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(24,896324638614970502),(25,8707894651362471149736),(49,153934379556881),(79,47525377332660032134062992879561867270),(87,1121523314164293729),(88,9187550532427432124542),(105,15384953880132746133523),(109,70730683874660386191360168),(110,3579091736498750930966),(113,100067639189659),(141,16711606425),(160,963870386419859607),(161,1927609366165815349),(162,1121500773102297223),(177,2150128559605231334346751075393563),(178,127008962560166),(180,1396185707164614678),(183,75564874335441879613825181),(185,1126021967331434643),(192,708130115659372115451963482134),(201,7674638254518985408648),(207,548888),(209,10551960978765486694414),(220,725165861937872926),(233,6247244621162532862840330510188548),(234,8523427204579471057065),(235,1040449724912705683),(236,16913375373),(237,140202162643094),(244,6247244621162532862840330510475270),(248,10773348923201055662084),(252,6789217063577542926469),(256,1062975419295572101),(258,810742502202318980),(259,1026919682362613892),(260,1026919682631049348),(265,1396172513025081391),(266,11437445226701466550279),(267,10847144907794660253702),(277,819750800968704134),(278,8523224525001905701000),(279,1035927981531652230),(283,833265998501306502),(296,1806001728584532012),(300,129207985668264),(303,129208119902376),(313,126941195826498353548787724),(328,1720444882952527919),(349,175925887311889),(356,11879645328),(357,140204713124028),(363,1396149973036482579),(364,14905230450026009223186),(371,837769598330101906),(400,29058629673),(416,1270082716897075218),(417,126941712344346214680379418),(420,229252201357362),(421,4503234731599910820776388678795406),(422,9408663734191356371094),(423,124258908332187),(424,828754151395762311),(431,1711436584052023325),(442,9335106447525834768546),(443,9335106447525364908189),(458,14093884496543291498527),(461,120897230824728158263427102),(463,175930249445405),(466,9408893424920318804130),(474,210560637960240),(477,122060489285782),(478,7416419872882549883013),(481,8449626707038980866180),(482,887298196832829572),(483,896305396087570564),(484,950348591616016516),(485,124804368744580),(489,936861435924906117),(494,139649252048969),(497,1026932878649892996),(500,8486403092793753395252),(504,12027736546106405347334),(514,963883583378350214),(515,1035941177416278150),(516,1035945575865442438),(520,175930249560117),(531,208915598884909),(532,15053020595190753755202),(534,923326993851793540),(536,932334193106534532),(539,986377388634980484),(540,119860593524899),(548,129661279064764051601522700),(557,945892588104301574292467490895),(569,579423947990079194407487381654),(578,1585320401323008017),(591,8265069197059324772488),(610,32988570263574),(620,1720444884831887391),(621,544968543817842724),(622,124826092304153396034289690),(624,16980582625),(625,169328482099229),(626,1139548704904274066),(641,119688342092277903713206338),(645,1144034165945630846),(687,9445746397715132317841),(691,8523364128893101547655),(703,619042261483807790925434208406),(704,62870599741582824055120008),(705,125359358738473),(712,15237433991081509568534),(726,16711491737),(735,15772459172),(749,138554371768524),(750,130307430383788),(751,138554371571884),(756,314470321470415540720478142508),(758,13503584176538181550126),(763,139654017630414),(764,131407076245678),(765,139654017433774),(777,69823878703367138647023751),(798,8449559153044570308740),(804,1017933926738911415),(805,1144052860663316666),(807,1711437685778645084),(812,109963377033257),(815,1153061709319864508),(825,1121496374854353048),(831,9445881521098660233422),(844,1751936540138848260),(845,7379409246058533036055),(846,1720444884832018526),(847,1878069770264739893),(848,4612122918174146920501),(849,1751958533056086060),(850,1823994134176776196),(851,1842008532686258180),(852,1126024165750956215),(853,139651399876734),(854,154485410668594),(855,140754199847065),(856,3547445),(857,855785096552300595),(859,999887088877985934),(860,3318029),(861,3318031),(862,3481873),(863,1769972931565568044),(864,16711606453),(867,105015373430837),(869,3514649),(870,1031448573240713380),(871,15302459560),(873,3318043),(874,3350811),(875,16711590057),(876,1148555910400819431),(877,279256165802983460),(878,3547421),(879,3383583),(880,3514655),(881,3547423),(883,3252517),(885,3252519),(886,252559716987521837668862312452),(887,262472305979671133941301526556),(888,12876304794493026664514),(889,1783483730447679532),(890,14942340130748496445506),(891,1819512527466643500),(892,1842030525603495980),(893,70730683861149587309248680),(894,2150187984958800258232302042628102),(896,631419243840446821342454792354),(897,1013428127752904902),(900,756691058054692904),(901,1711436586065633372),(903,3137847),(905,3547447),(906,3285319),(907,74961592138865116760277112),(908,80273342496875),(913,3547457),(914,3318087),(915,3318109),(916,756685010740740136),(917,1026900988382969956),(918,13422616643),(919,20871061526),(920,3481929),(921,122060489285767),(922,900800198816596040),(923,1711436586065240109),(924,1134987379439861884),(925,1143994578694602878),(926,963850593599782998),(927,819735405523927094),(928,436900847075950633),(929,3449175),(930,3514711),(932,1035908187637710950),(935,684627416702812184),(937,1008886589873487968),(941,1544788004811014224),(942,810728206269186100),(944,1148557008503054546),(945,3481957),(946,657604719426961424),(948,3481969),(949,70730683699002957085638806),(951,1860053722890649650),(952,138548934582325),(953,125908041670792),(954,1117012568181407864),(957,3121529),(958,3449113),(961,8523395679379461947524),(962,9150409303414520447096),(963,1396163716932059167),(965,137454121574547),(966,1724912745834758166),(970,3137845),(971,4686035992508094652447),(978,1153060609606918317),(982,125908041670854),(983,1153060609606844620),(994,8389361709),(999,9150490359409638965264),(1000,105015240130704),(1012,74960817064825511073480744),(1017,631420148985217471730276384918),(1024,16711590041),(1028,14430027923),(1034,711649014467035166),(1044,8634058124478226407589),(1046,1387164214124494853),(1048,1148557009174143198),(1050,28253036566),(1051,572023676686557213),(1052,140754199961769),(1053,92369245487144),(1054,1153060606586691772),(1056,1261055728110739464),(1058,139654017458353),(1060,1026940575633997924),(1062,12617996332616565071891),(1064,6789226070776663449735),(1065,77380661434346623051677854),(1066,983027757818548728225922727940),(1067,140752589545632),(1069,175930383761439),(1071,207264452149328),(1076,1035926878865449012),(1089,139650191056927),(1100,139654017433777),(1101,60755274673633356132974724),(1113,125356406153268),(1115,139653278580857),(1117,125356540370998),(1119,15302459513),(1121,138553766936697),(1123,936859236566376601),(1124,98966516506685),(1126,1116972980930379896),(1127,8449559153044570308761),(1128,900819991636017215),(1130,9445872513899875303634),(1175,175925887426591),(1176,12618036868861838114889),(1177,12618036870511105556559),(1178,126456051998774),(1179,139105000063037),(1180,2892057),(1181,436900847075663880),(1182,1121500773102297238),(1183,1720444885033271358),(1184,13503584176538181550119),(1185,1720444882952806462),(1186,1265563178176659478),(1187,3468379737509561810952),(1188,9371909852130196578344),(1189,12618009843414641926169),(1190,1148536116574019785),(1191,3383639),(1192,3383607),(1193,2287643984011888607240),(1194,4685968444013859700798),(1195,279253417023709206),(1196,14093884498192760234015),(1197,3416445),(1198,3121505),(1199,4612235516962065334364),(1200,109963242799145),(1201,11437260579116744564777),(1202,131401304367238),(1203,130857387319462),(1204,1720444884832018494),(1205,102265387204763),(1206,1013431975908991133),(1207,1265563178176757782),(1208,1860056471401062422),(1209,12655038443398636167190),(1210,125909249663140),(1211,1540282755446104086),(1212,18791718937),(1213,1396149973036736534),(1214,11437373172956055117855),(1215,140754603188460),(1216,140202162249881),(1217,3383679),(1218,3137917),(1219,4686035995259021262879),(1220,1013428127551529110),(1221,169328347856925),(1222,169330361147421),(1223,981885336094474395),(1224,140204713124076),(1225,8301863582922177691784),(1226,3416349),(1227,2892061),(1228,3137657),(1229,3121473),(1230,140754603188412),(1231,3579091739248268337174),(1232,4686022494356415168604),(1233,1040445877025054856),(1234,833250051756556328),(1235,17114833145),(1236,3449141),(1237,1121499673590669445),(1238,1040455223679312073),(1239,391846156621488159),(1240,9408668240539762811030),(1241,9408668240540568117398),(1242,175926021627933),(1243,3579091739247999860806),(1244,1153045214363574432),(1245,1040455772025577641),(1246,1144031963700273247),(1247,1040455773166575782),(1248,3514721),(1249,2892097),(1250,176478126587984),(1251,2629941),(1252,1932097572764876880),(1253,1040449725517078678),(1254,115465033918161135642271766),(1255,138551887888505),(1256,14094541001),(1257,9408668240540769443990),(1258,999917328266420359),(1259,140204713017569),(1260,1720444884831944759),(1261,140754199945385),(1262,8449455565305607004329),(1263,23018831920),(1264,140204712927420),(1265,1026943868463800416),(1266,270246217567690774),(1267,6825997952935096811548),(1268,169328482099236),(1269,92369244815400),(1270,136349710483508),(1271,571987392601653286),(1272,3514653),(1273,905331839077220404),(1274,2891897),(1275,226505905651792),(1276,262470492037476332793191841836),(1277,279253416688271382),(1278,7932928714643804070023),(1279,109413554995334),(1280,7933005284632488460420),(1281,3088693),(1282,2531449),(1283,66524144902180),(1284,1148557009911996597),(1285,7010591510957722353799),(1286,77380587561783242991714466),(1287,833250047327371304),(1288,112713432350856),(1289,1053947328648847525),(1290,3416373),(1291,1013428127618302111),(1292,968389382095683719),(1293,125354527105048),(1294,1040457421293019305),(1295,7010591510958125162646),(1296,1445725306757038142),(1297,3137857),(1298,25703202864),(1299,20737130544),(1300,140204713124024),(1301,101166412488840),(1302,3448953),(1303,8120664112),(1304,1720444883154198590),(1305,950360688727212182),(1306,1139532766213980314),(1307,2213847999418552500236),(1308,9445881507353287975065),(1309,118210789040275),(1310,8523301086745796616327),(1311,115465033918152339079282710),(1312,10478313637150787346444),(1313,101166009729078),(1314,9371635123209427206198),(1315,20871364668),(1316,1720453),(1317,109961766314014),(1318,4612140935322240884796),(1319,3121461),(1320,1153061709319880926),(1321,4612235510911798231069),(1322,936859236566245509),(1323,563017031751532604),(1324,1391681012522254396),(1325,55529364168745),(1326,14020097521897922011165),(1327,125909249327237),(1328,123158724870185),(1329,139654890201312),(1330,169333179736117),(1331,176475643224114),(1332,21475328041),(1333,1585328098240086065),(1334,14899929238),(1335,1157563659545469103),(1336,3121463),(1337,14430027926),(1338,1121498015665127448),(1339,138551887888425),(1340,1396185707164614694),(1341,1585320401323089951),(1342,571990141716283430),(1343,9150553435095270719608),(1344,572025878327312444),(1345,5152286701149998147341654684778638),(1346,32988906012720),(1347,32988906012689),(1348,125909249630372),(1349,1540278906014556182),(1350,38387896201690914952200230),(1351,1035949974515990728),(1352,125354526449688),(1353,109961363660824),(1354,1605779),(1355,169330361204789),(1356,103374521194786397947920437),(1357,1144050653183565944),(1358,1153045213423935648),(1359,1148555359906676799),(1360,9298212981371668365508),(1361,9298226478423836270728),(1362,235851754487888),(1363,1878069772278267964),(1364,4612235510914550038588),(1365,4612235510914415722556),(1366,139654017376430),(1367,1387141674270367780),(1368,125354526711832),(1369,12618144956902162448454),(1370,9224371956382669463709),(1371,1139536614974398660),(1372,175930383720496),(1373,1139536614974398628),(1374,1396149973036736550),(1375,1071983720276615343),(1376,1589840495638200382),(1377,628940642055360348704992313486),(1378,127008760733831),(1379,8523224517304988532871),(1380,5172593862300327173842513933123734),(1381,1396185707164639270),(1382,1139534965237235890),(1383,1711437685778513980),(1384,8523224525002509721750),(1385,193520556818505),(1386,4612172460519632535612),(1387,23689936956),(1388,436900847075967036),(1389,1711436586065633340),(1390,563017030140674077),(1391,1071983720075149383),(1392,34088887427122),(1393,193520556802121),(1394,7748727289405614060789395989651478),(1395,21475344425),(1396,1148555905367113890),(1397,563017030878871612),(1398,563017030878797872),(1399,270242367599198216),(1400,139651399532585),(1401,98967321387060),(1402,1396185707164639254),(1403,72241508932122967436157078),(1404,3547417),(1405,572025878327296055),(1406,193520556818449),(1407,1787965337157812228),(1408,563017030878797865),(1409,67102393593621030745907350),(1410,1261030437330010129),(1411,572023678968258585),(1412,1026930678283837492),(1413,846777897297813668),(1414,8634116660276118233255),(1415,14610298737421724516418),(1416,9482775003198496850098),(1417,1697908742404325398),(1418,1022420481855627428),(1419,9482747975546707083364),(1420,1148538315596882077),(1421,18791604249),(1422,2531609),(1423,15302459433),(1424,1067447680156934276),(1425,9408965508355497320607),(1426,2515281262251981717995589676318748),(1427,100066833014838),(1428,1013430327111630998),(1429,18858098736),(1430,436899746758729736),(1431,1139536614974136484),(1432,1720444882952634419),(1433,2810165),(1434,1040455773837779079),(1435,846811137941312940441556729943),(1436,67102393539577835217404049),(1437,2629913),(1438,21542150166),(1439,34088081891350),(1440,92369446314012),(1441,1396146123605008409),(1442,1153061709319880894),(1443,6715326459403781218327),(1444,238718270457454600),(1445,153936527040517),(1446,117661167321174),(1447,27649056790),(1448,62871559003799854343397511),(1449,4685936917165053018153),(1450,109963377418294),(1451,1040445876621869191),(1452,6494006103054195196039),(1453,136354877866025),(1454,130857387729094),(1455,1031448571361468580),(1456,4686035992508430155807),(1457,1720444885033213983),(1458,8120680496),(1459,1135017067729715261),(1460,572025877991653407),(1461,16711606441),(1462,633902377769191254640641196191),(1463,6752319063033396625460),(1464,129208119910569),(1465,139104999022653),(1466,9187325324955051303045),(1467,1153061709319749822),(1468,14647012062339038109700),(1469,15053020599039849799746),(1470,138003139313814),(1471,1139531116677685405),(1472,1396149973036507155),(1473,136354743648297),(1474,16644866089),(1475,1585336894333083677),(1476,77078171589914098054824056),(1477,846844681832268996679970267158),(1478,140754468438203),(1479,59545574077252983581696132),(1480,887303695062114436),(1481,1148536116573946015),(1482,14093884489946423025695),(1483,9371954918370355814558),(1484,7674777890300112208007),(1485,9150589481488032718968),(1486,14094708658021262041135),(1487,1589840494832894014),(1488,62871559003799854209179781),(1489,435807185773826451725500874887),(1490,7932996253789706584092),(1491,11437553313092724842521),(1492,11437553330685045284889),(1493,13023973324872827199510),(1494,1711437685778587708),(1495,208915598762076),(1496,968389382095757447),(1497,968387732626989206),(1498,208915598639163),(1499,5030552625516973389041000359534712),(1500,9150553421901131186296),(1501,1720444884831576111),(1502,1040453574143393993),(1503,9445881522747390484639),(1504,122060220588191),(1505,14020966716625669029933),(1506,3088665),(1507,9298163434072474353694),(1508,980480551227314684194674253890),(1509,210015244607582),(1510,1071983720075550921),(1511,14094897809210108289103),(1512,175930384293947),(1513,108312969494662),(1514,175930249535519),(1515,8523251546600273993878),(1516,9408965504507206680751),(1517,127008023060630),(1518,1720480069539807326),(1519,1720444884026376251),(1520,579421832775745762476176982148),(1521,981902380337037398),(1522,1860056473280430142),(1523,4686022485557973049373),(1524,968389382095954055),(1525,25703202876),(1526,34088887197718),(1527,21542150152),(1528,8228216240753963761694),(1529,572017632124321840),(1530,76473266007766068068892829),(1531,2056388),(1532,1117019159478968361),(1533,127008492937417),(1534,1040449725382860936),(1535,4686035998008270356540),(1536,14094852773211485429791),(1537,122408425186410819356295234),(1538,169336803655733),(1539,176478126587996),(1540,1148557009912430780),(1541,9408965499558397796542),(1542,1585335794821480477),(1543,154487894032464),(1544,436900846270357512),(1545,8523395679381877997718),(1546,12147802140),(1547,1035953269224316958),(1548,572025878662799389),(1549,4685743240939995267094),(1550,37782510801553677655187481),(1551,553976843054014486),(1552,125356539822121),(1553,9482774998799712067750),(1554,126459138850857),(1555,112713431916677),(1556,968389382498754719),(1557,139653278580777),(1558,8265145758252990070920),(1559,936859236700397703),(1560,15436906723),(1561,8523413684433464918150),(1562,114362699792517),(1563,4685909891718528237593),(1564,131407076245695),(1565,981897982155882520),(1566,8634089656273023344775),(1567,1720444885033402462),(1568,53198639737299335484866695),(1569,572017632124207135),(1570,572017632325533727),(1571,125358687567913),(1572,8412530502476195242009),(1573,7895918079571503816727),(1574,139654017458350),(1575,175930249445421),(1576,633902378470239620021729198242),(1577,1067478469435760772),(1578,792726454291169289),(1579,828755251309903921),(1580,1585320400517718047),(1581,140202431144134),(1582,1121527164602957950),(1583,1148554810150936802),(1584,1711436586065690677),(1585,1148557009912447198),(1586,9445746389468392456351),(1587,139104932864184),(1588,140204444491960),(1589,9297915671219567656989),(1590,1540298698834763798),(1591,125355600846888),(1592,7342560826347343609896),(1593,63778253305456582278062212),(1594,8486470663288422318214),(1595,828749752879423623),(1596,1720444883556876350),(1597,7932928701997742358663),(1598,37782510954696409709248534),(1599,1121527164602957921),(1600,1585320400987488287),(1601,129757876101284),(1602,129757876101316),(1603,6752265023136403062824),(1604,99517077700648),(1605,1040457421293019271),(1606,131407076384942),(1607,9408843898517549547550),(1608,1121527164602982497),(1609,1720444882952806479),(1610,465523892125557326400555437718122614956036),(1611,10810269458237556883522),(1612,1761476),(1613,15369650377),(1614,118210789040263),(1615,563003285842878486),(1616,1711543788650594349),(1617,12617964804669589348377),(1618,1040457422433755271),(1619,15237433991081979469849),(1620,554009278781251606),(1621,544969643463712790),(1622,1126026915805282482),(1623,77380587633866126736605346),(1624,102266998014131),(1625,14899929286),(1626,12655038445049581330454),(1627,779215655408902277),(1628,3375225),(1629,1040457421494231175),(1630,15235391689),(1631,16040902799),(1632,936859236700594329),(1633,122060220809351),(1634,12027736547755672788998),(1635,140754468610253),(1636,115465033918153988346724374),(1637,1148544913740783817),(1638,115465033918153988346667030),(1639,21475344401),(1640,122060220211335),(1641,563017030140936221),(1642,67103094659984316997820566),(1643,1540340480276619286),(1644,2302073),(1645,1720444884026613847),(1646,1040449724913057928),(1647,25300246536),(1648,3407993),(1649,14647165178680061501444),(1650,7047484994707095077028),(1651,279256165937201174),(1652,127008962584740),(1653,1076477972109123718),(1654,129757741654180),(1655,238048294379570),(1656,391858252256043033),(1657,1761413),(1658,118211594543254),(1659,1860056471401291838),(1660,1148557009912316094),(1661,4612140935322240884789),(1662,761199607497687089),(1663,761199605617926181),(1664,1540353673946349590),(1665,68010268423848631332905102),(1666,1040449725181534344),(1667,1040457422434017446),(1668,1720444885033271351),(1669,12617982821817683009561),(1670,127008023060575),(1671,1585336894333091927),(1672,17114800353),(1673,130307430326444),(1674,175925551824927),(1675,14899929223),(1676,1139536614974202029),(1677,125908242997412),(1678,118211594215559),(1679,1067465825119142024),(1680,1071983720276877513),(1681,115457101791187840623108118),(1682,71637304344289428509073540),(1683,69823804974946436332699782),(1684,140204444606687),(1685,8523395679382683246727),(1686,1400689311288770615),(1687,15301369897),(1688,9372022460269601341576),(1689,127008962281581),(1690,1153045214564442269),(1691,14430085321),(1692,129757741859017),(1693,14093884498192760496183),(1694,169328817659957),(1695,15369691337),(1696,1148541614736162970),(1697,138003609215111),(1698,9372081032905092743328),(1699,14093884498193632993367),(1700,175930249560093),(1701,1013428127148531847),(1702,1040457421494362293),(1703,66522131382280),(1704,2576128491667288936085707345477676),(1705,127008962543780),(1706,571996610354761197641585180806),(1707,1013424279260496031),(1708,1441221703773904944),(1709,1153061706366836926),(1710,1040455772226789511),(1711,1031448573509214404),(1712,15906668685),(1713,67102393575606632236302471),(1714,140754468945981),(1715,12618469232568678670418),(1716,193528073035870),(1717,130307430383793),(1718,8523427195232548479127),(1719,9408979012007553851551),(1720,193520556818509),(1721,110514207260805),(1722,572010483016966175),(1723,7895945109968381460552),(1724,1071983720276615337),(1725,9187550532426693943479),(1726,178283314408939000453610389508),(1727,14093884489946423287870),(1728,1008926177124515936),(1729,262470492037476332790507159556),(1730,1035911483957256216),(1731,122060220588179),(1732,1387164214124494889),(1733,140754468831411),(1734,114859317201752446468849724),(1735,103915929854108),(1736,846777347407683748),(1737,1040455773166289031),(1738,1040455773166313607),(1739,119687567288493311217205314),(1740,616564868735153834017265303702),(1741,631424986680973997978596769954),(1742,11437373172956055117849),(1743,15772459209),(1744,945862964699494161091715145790),(1745,963883583378350217),(1746,130857387212871),(1747,130857387704455),(1749,828750302635253896),(1750,1720444885033345086),(1751,15771402312),(1752,2535571103424878000936832075251758),(1753,15771959399),(1754,15771426916),(1755,12617996332615760011289),(1756,15771082805),(1757,846844681832268992830538719254),(1758,12617996332616565317651),(1759,4685909891719534927894),(1760,13909417040410885677094),(1761,13909236883231651323929),(1762,7010591510957521100953),(1763,855785096552554662),(1764,1842030525804879918),(1765,169878707732528),(1766,936859236700463249),(1767,1058444879753699369),(1768,824256599484260375),(1769,11879260222),(1770,15772467241)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2735175,get4 s2735175 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2735175 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3752523ca471b39 0x19426d4c87704be 0x373c43b4dd58c66 0x24543168331065e) (w 0x189c34788ff18fe 0x19ba6e7c5c30b82 0xe2c65a89770f1a 0x36ca6ebc5070226)) (q (w 0x178c6eb88a9064e 0x170c2e08c7f122a 0x373c3ef8689124e 0x18b4313868f11fe) (w 0x21dc2df8c489b67 0x1a3c47f832d05ea 0x129c3108dcf0fbe 0x170c2e28db311e2))) (q (q (w 0x32c217ac6270c5a 0x296c43b426184c2 0x367c4858261064e 0x36cc47884a70c42) (w 0x36e431685c30b8a 0x21da3efc2f51122 0x9841dc8327057a 0x18842a6875f0e46)) (q (w 0x22446dc85c5094e 0x13fc470848705ea 0x36cc47887df151e 0x1a3c47f8c7f0c5a) (w 0x10d42e185c10c4e 0xbd63588a6484c3 0xe2c6d684358f3e 0x22a41058aca8b8b)))) (q (q (q (w 0x170c2e08b710b0e 0x23862c789148fbf 0x23c62e185c118be 0x36fc4bb857d1519) (w 0xe2c6eb8507196a 0x121c4fb457d8226 0x24544788db491ff 0x23c62e185c118be)) (q (w 0x23822f4c4e90bd1 0x18b4191832d04be 0x23862e2891484bf 0xc9c38988a90fbe) (w 0x169c56d88770f26 0x18b412f889106ca 0x248c47889270c66 0xcb46d4425f84c2))) (q (q (w 0x23823efc62d0646 0xc9c11a88a90b0e 0x16fc3ef889104b2 0x23c4493825f1216) (w 0x170413089230c5a 0x79417942598b86 0x98660383b884bf 0x27e22dfc37f1b89)) (q (w 0xee22e0c5cd0b96 0x25dc3c645c397de 0x44c68489730b97 0xbaa3c6c38b0b9b) (w 0xed46d647df83d6 0x21de5bc86f2876b 0xbb2448c02f0409 0x141c6db48a986a6))))) (q (q (q (q (w 0x23c624c855891c3 0x2dea485c2bd0761 0x24562a4854d09d2 0x248e08381110d4d) (w 0x249e31b835d0ca1 0x1a72546c47d13f1 0xae41d84b718c66 0x2dec2a64c0786d2)) (q (w 0x168c2d78dae9b3f 0xec01c8dba9b53 0x1afc37440398226 0xe1437b4daf842e) (w 0x36a448f4db3871e 0x104c2bc425984b2 0x36a61058308923f 0x1e1a22fc45f13f1))) (q (q (w 0x36d6284811712ee 0x2bfa242c4ef0909 0x121c2a34db78232 0x36ee10482429b73) (w 0x30fa6b7c52f1add 0x36fe28b84bb08c6 0x19426e2c1c30ac1 0x35bc44b4dcf8c6e)) (q (w 0x21fc40788951112 0xb6635282d89bb3 0x376e1b081ed05e5 0x16226e7c3591b9d) (w 0x2f7418b4ddd8452 0x16ec3b74bdd8c62 0xd8417945bb8b7a 0x18ec1ca476f83ce)))) (q (q (q (w 0x118c31c8428872b 0x14a31cc66f0cda 0xe343794ddf8146 0xa640504de18706) (w 0xa660e087e68143 0x378e0f3836d05e5 0x20c2047c08f0309 0x45416b48318be2)) (q (w 0x37962ea820485af 0x1daa131c25904c5 0x9641bb476b84b2 0x2a8612c8aa086ef) (w 0x284a239c25908e5 0x9641d24a1384b2 0xdd612c8374874b 0x1fca5b6c25916d9))) (q (q (w 0x96400747f384b2 0x283612c8a0c801f 0x6200ac2590029 0x9645f0401984b2) (w 0x32be12c8cae97c3 0x314237dc2590df5 0x96406d4c5184b2 0x30f612c8c3c81b7)) (q (w 0x20a25fac25917e9 0x9646cc482984b2 0x366e12c8d9a9b33 0x2b22586c2591619) (w 0x3c3ae425984b2 0x379e09a831a9593 0x1cfa6f4c3870ded 0x1ce26f5c00f0032)))))) (q (q (q (q (q (w 0x12342854ded8032 0x543a44def8926 0x2b226f8c00f0032 0x1ca2564c019002a) (w 0x98a6f9c00f0032 0xd2c0da4df58752 0x19521a5c1230156 0x183c1754df786ca)) (q (w 0x3c00a8dec9bf3 0xd541b086f69bdb 0x37f61b587ea9bf7 0x2f626ffcdf90ca5) (w 0x17843424bd98752 0x6e414c87f89c03 0xa660fd8d528373 0x52a505c1291415))) (q (q (w 0x35bc4064e03821a 0x3642702c87b10ca 0xe741314e0783f6 0xe9412c4e098746) (w 0x86c054805284b3 0x382e13e86648437 0x1062706c3750cc1 0xb8c5684e0f889a)) (q (w 0x25041c38abc9c23 0x546f945ed8bda 0x37ae00a8dea9283 0x2d926f9c2db15a1) (w 0x26ea709c387056a 0x85a70acad10c3a 0x88418a4e178526 0x386e06a875c9c33)))) (q (q (q (w 0x19aa6f3c21f1bcd 0x2ab46bc4e1d8bce 0x14b45644e1f943a 0x17fc1d84e218a46) (w 0x1cdc6d98e238cd6 0x389631983650ca2 0x2c0e7048b0304c5 0x2bda5ddcbbb0761)) (q (w 0x26ec2c38aad0746 0x389e038873495ef 0x38a609a812f1199 0x161a693cd270b11) (w 0xaac5564e2b955a 0x385456889670636 0x7dc5974e158442 0x47409188cc9c5b))) (q (q (w 0xa9415181b49c5f 0x124424b8774854b 0x38ce089814a9c63 0x1dd271ac52d0ee9) (w 0x1b45d14e378a6a 0x38e62ea82629747 0x277458a8b2f04c5 0x914124829b06ea)) (q (w 0x2c560fd808713bb 0x1cfa71dcac5158d 0x11442ef4e3d823a 0x39062bb8e3f8aea) (w 0x161a721c7230ed9 0x391e3358e458bc2 0x27760fd8a2b13b9 0x2e8a563c075158d))))) (q (q (q (q (w 0xfb406e4ba38586 0x36c2724c50508fa 0x5c43ba4db18b9e 0xafc595814e9c97) (w 0xad41db4b2b80ca 0x14f42fa86869c9b 0x17d630f8b190eea 0x1dd2727c4930f5d)) (q (w 0x14ac3ba4e518bde 0x14f471b4e538a42 0x2eee1c78bba9c6f 0x12ea0a6c05b0299) (w 0x17842c54e5587ca 0x39662f784049caf 0x396e0da8cbf0d0d 0x39760fe83d90af1))) (q (q (w 0x2d7e0fb8b5f0485 0x366272fc4930ee9 0x82c67e4d999c12 0x38f60918e3c99fb) (w 0x2b4418d867712cd 0x270c1dc4e618442 0x2c740a549c38a9e 0x91414d822e9cc7)) (q (w 0x1d6c498422f8492 0x122c2a7429b890e 0x24c66718de08eb7 0x170a6f0caff1bc1) (w 0xc72732c065057e 0x88470f8e678746 0x39ae29087749cd3 0x90269ac52f1a69)))) (q (q (q (w 0x360a736c1dd03be 0x26ea6c1c3ef07da 0xf9472b4e6f955a 0xbbc1b081f09ce3) (w 0x27146674e7385da 0x1a946d94e758916 0x39e615c83b89cef 0x238a159c2b317e5)) (q (w 0x37a273dc901153a 0xea45a24de98702 0xe4463c4e7d8be2 0x197e2ea865e9cff) (w 0x24aa740c02105e5 0x208c27f8507177e 0x14f46f54e838a12 0xddc3304e858a6a))) (q (q (w 0x3a2602584049d0f 0x17cc23a84771585 0xab454181649d17 0x3a362fd82a70556) (w 0x18fc340847516ed 0x3a367458e8c9d1f 0x592675cceb1865 0xd4c1794e91854e)) (q (w 0x378e6f181e89d27 0x2db274ac6b105e5 0x2ddc1d483750cbe 0x3a5e1568a828cbf) (w 0x37962b98de50aed 0x15da74cc5a51219 0x162274dc3d90406 0x16c46374e9d809a))))))) (q (q (q (q (q (q (w 0x3a7e2d8886a98df 0x23e2750c5b10fd5 0x21c5154ea38b46 0x3a962f885869457) (w 0x218a753c5b10f91 0x16c44394ea98b62 0xf640fe8d529d57 0x3abe1508abe9d5b)) (q (w 0x162a715ce2b0b11 0x29c0614eb187ea 0x6b4291898e9d67 0x3a5c2c4498f836a) (w 0xb84186896704c6 0x1dd42478bb69d2f 0x3c00a87349d6b 0x2c741794eb78032))) (q (q (w 0x3aee2cb89069d73 0x2c361318b0d1d49 0xbba55bc3d1156d 0x5bc1314ea59662) (w 0x3af65118b3082df 0x3afe1c58a7d0766 0x3b06019827d0ae9 0x15d2761c0090409)) (q (w 0x198a13ac03304ea 0x82c7384ec58c82 0x37d61d08df49d8f 0xdda764ce090369) (w 0x2d12628cc510be2 0x14b42ab45f98bf2 0xa7c1624b45891a 0x3aca14fc0cb0186)))) (q (q (q (w 0x313413185fb0126 0x38243b542c58376 0x382430e8e968ed7 0x190c71c4e978ed6) (w 0x1754704816e9c73 0x174c32e416f8cc6 0x14d429e8eb69d67 0xeb612b83ac9d97)) (q (w 0x17842f18c910fb5 0x7a61c781e89d9b 0x367a767c70f18f1 0x35941dc4ed18df2) (w 0x1640a74ed38c7e 0x3b5e0338c109dab 0x1eba76cc2d113f1 0x38e43324edb889a))) (q (q (w 0x17e271cc3770cc2 0xd141be45f99d1e 0x3b6e76d865c9dbb 0x399a76fc4871dad) (w 0x382c5974e67844a 0xad46fd4e0b8baa 0x3b8e65386c29dc3 0x115a772c5f1157d)) (q (w 0x174c1e88495012a 0x39ae735855a88af 0x2fd2773c9c50771 0x2b825ebce0917ae) (w 0x3ba61d88ebd9d7a 0xb3c1c58dcb05d9 0x2e460168b909b97 0x37ca505c3251415))))) (q (q (q (q (w 0x49471e4df3863e 0x214619288509c7b 0x285a0fcc32b03f1 0x72c4784eeb837a) (w 0x342e2518d0a9ddb 0x2c52730c3271cc1 0xefc37e4b158656 0xd2e008834a8dfb)) (q (w 0x36c2745c5ef1d15 0x16dc2e04db18b6e 0x360e1df8d828b83 0x18e25eec61917b9) (w 0x18642fa4639877e 0x2e8e0dd8ba28beb 0x18e21a5c4330695 0xea42fa46399796))) (q (q (w 0x5be1bb816e8753 0x17d65bb8831195d 0x214a5bbc0671081 0x126420e465f8cbe) (w 0x31960e08c6490a7 0x18543218e2d04c5 0xc9c3e64eef82de 0x1940a84ef18662)) (q (w 0x3bd668887e49de7 0x161a73fc51b1cfd 0x2b2c080820b1d1a 0x3a362b2866715ea) (w 0xe2c4be870f1cfd 0x2bde1108af69def 0x38d277cc6190639 0x2b47254e358a46)))) (q (q (q (w 0x174c71a81b50362 0x8641d18ef90cc6 0xd8c40181bd1dde 0x17ea056c85906a6) (w 0x86c20e858b08da 0x392e1fe822300a6 0x2c0e7048b391605 0x2ce6249848d001d)) (q (w 0x1c744c18a151d49 0x215c7354ea58e36 0x39ae480868b1cf6 0x59273dcebd0765) (w 0x106275ec3fd044e 0x197a777c14f00aa 0x17bc62f465f8d12 0xd141d54efb8aca))) (q (q (w 0x2fca1d5cd8f0bf2 0x38d42ae45f98bce 0xe40a74efd837a 0x1c7c4a8894f0efa) (w 0x28a44734eff8e36 0xae415a86f89e03 0x3c162d8886e9e07 0x167e43e859f1235)) (q (w 0x20aa74fc5af1d3d 0x3b1c3374f078b62 0x253c2838ab31b82 0x21d26e0c7771306) (w 0x148c2ad4f098b62 0x355e2468d569e17 0x3c3643285ab1145 0xf1a787c61d062d)))))) (q (q (q (q (q (w 0xc9412c4f1187fa 0x278e4f188fa9e27 0x178418e837f0cdd 0x4042c4858b0c3a) (w 0x260c55984bd07ca 0x1cea78ac507129e 0x2f140a54f17826a 0x2e341314bc58c4a)) (q (w 0x3c1e54b8d86ea 0x3aea78cc0150032 0x18543304ebb8b46 0x3c762d187fa9e37) (w 0x2c32727ce4f083d 0xc5478fc61d05c2 0x212a790c221074a 0xaac70f4f238b46))) (q (q (w 0x3c962cb888c9c3f 0xc526e9c37f1ba5 0x196c5c6821919ca 0x7ec2bb857903c6) (w 0x381c1bc831f05b6 0x3c9e2cb88dc99cb 0x3ca6701810d12dd 0x2d22795c62711c5)) (q (w 0x21e25a4c06703d6 0x3cbe3138f2d970a 0x4044b7c96f0295 0x2a965bd8aa49e63) (w 0xbba752cea5076d 0xb4c0838f339cc6 0x37ec513876e9e6b 0x3a94352838f1b66)))) (q (q (q (w 0x17c02c85071e6a 0x36cc2fc86f6944f 0x1294083896e8bf3 0x17e41aa8ee892df) (w 0x289c0f386a51b66 0x25bc15e805900be 0x8a439540598a0e 0x135407680f91e2a)) (q (w 0x11f43fd86f90852 0x15341aa8363071e 0xee41db85491ae2 0x2854390875f0ede) (w 0x1b1436186cb15f2 0xaf448488bd0a0e 0xd541b085f883cf 0x79c02c8150944f))) (q (q (w 0x30ac2d388bd1212 0xc74114870883cf 0x2ab42c44f35990e 0x3a5c1868c7f04a6) (w 0x6ec6438f350c3a 0x1e9c1bf8391101a 0x74010805d1d4a 0x3a5e4a4887d0a86)) (q (w 0xec4a2c9450295 0x3a5c352403b8222 0x21f443a8867144e 0x3a5e1b187eb1292) (w 0x1d0c1628d670b15 0x3cd43cd839d061e 0x21f41668b311cce 0x18e2162c4b71292))))) (q (q (q (q (w 0x260c4e08ab31ae2 0x20b437f8707129e 0x21f425b8949058a 0x1e5441642c5803a) (w 0xb12187c6111286 0xc3c794880d190e 0x1be43d386a5003a 0xad415f83af1bf6)) (q (w 0xd841b187eb1d2e 0x25bc43a886706aa 0x252401d805510fa 0x7bc0e942c5896e) (w 0x27e2187cddb05e6 0x11f430182b919b6 0x1c746b8854d0772 0x1c1c50a89831382))) (q (q (w 0xe141c7830f0dfe 0x219c01d82c51cf6 0x12dc4a4887d10ea 0x331426a84ba8077) (w 0x289a162c7250dea 0x44425e439d9dc2 0x18e637a82c509aa 0x18e41ce8db31cf5)) (q (w 0x15246b8854d08fa 0x28544a7875f1bb6 0x54436286c315f2 0x21c443e89490076) (w 0x18b40f3886710ea 0x102c2bd84b70d12 0x169c445403b9e5a 0xee797803b10c6)))) (q (q (q (w 0x20ac417868903cd 0xee797803b10b2 0x141c2d38edf11b5 0x14245df881c83cf) (w 0x236c2438ed709fe 0x1a245c24a278b4e 0x79e0f38c2b144e 0x21c4513c5a510d5)) (q (w 0x23e201dc03b03ce 0x30ae48681e789c2 0x321e46c868f1e55 0x21ba6b3c5a71855) (w 0x359c74bc87909c2 0x2a443e4403b8076 0x219201dc03b1acf 0x379201dc03b1842))) (q (q (w 0x30861ea8a89005e 0x1d7c3b78cdb1da1 0x1b0c57c8a151306 0x5441c2838f0d8a) (w 0x166283805917e6 0x162752c5651841 0x79455d4059857a 0x28545df82f31d96)) (q (w 0xee4086871d102e 0x18fc3448d65098a 0x22c446f805911ce 0x3a9415e85b3113a) (w 0x1662b28c910bc2 0x16475285b3190d 0x12a435440598076 0x321e2d988e2977f)))))))) (q (q (q (q (q (q (q (w 0x16601d80591d4a 0xe3c3528dfb05d9 0x19bc08880610c1e 0x260c0a581510cd2) (w 0x1d7c3aa8af90d62 0x21f44a4854d12de 0x359643a8867096e 0x174c1318bbf1281)) (q (w 0x3bec344865d1c16 0x121c6b2863f1dca 0x308463f886b0bc2 0x21e441588651d2e) (w 0x16601d856500b2 0x1644318c2112c1 0x2a4a02cc03b0aca 0x159402c87c91842))) (q (q (w 0x1bc6ef403b8076 0x8a41fe813500b3 0x2efe49c814a92c3 0x3596284810d0a9a) (w 0x2f72705c02f14bd 0x24e453d4bdd8a0e 0x4345e24e979c06 0x18fc3d2897e9d97)) (q (w 0x1984142865c8f4b 0x1dac3d2887d17ba 0x380c0a5880d0202 0x1e043bb8af91306) (w 0x16c441588650c4a 0x25fe01d86230672 0x2aca5eec5b10075 0x11ec2068c950946)))) (q (q (q (w 0x5bc637440d80c2 0xc6264ac2530c32 0x1a52768c1e103be 0x32543b54f2b874e) (w 0x26cc34a4c959056 0x32562a18623192a 0xecc176837f0d65 0x40464a87eb06c6)) (q (w 0x1c8c57c86b10296 0x218c40686250f02 0x3b2c4bf833917ba 0x15324bfc03b0c46) (w 0x3a94786445b88b6 0x2f7643285b5113a 0x2aca4bfc03b12fe 0x1621dfc3bf0782))) (q (q (w 0xea02cc22907fa 0x37121e0c97f1d4e 0x3b841db497f8932 0x37166d98c958766) (w 0x1844358ea518dd 0x99443e8dc50d4a 0x2034437876b1c0a 0x5442d8886710ea)) (q (w 0x18943c0872315f2 0x41c08683c10c9a 0xce40808ed10222 0x2b9a702c03b0c46) (w 0x54402f86a51b66 0x1e04132872315f2 0x203c6ec86250ed6 0x3814431888f1102))))) (q (q (q (q (w 0x43408381111da2 0xce41e0864d0202 0x52c5ee803b0c46 0xec312878115f2) (w 0x1dae1c78e1c8783 0x6d2573c5a70ff5 0x3fa5eec52d014e 0x1904254878b1492)) (q (w 0xec1e08ea69bb3 0x136428d8c6c8077 0x381641c8e828783 0x35c42a684870c71) (w 0x270422c839d0a92 0x1e6c3ce87750e86 0x38243368e7b0bb2 0x232c42c88231256))) (q (q (w 0x2b441bf8327123a 0x15ec080810d1df2 0x190431886190442 0x260c5724e838c7e) (w 0x24ac0a586c3129e 0x381431f8e831072 0x88478d86650cc2 0x2b9614082088ccb)) (q (w 0x38dc3438b191ca1 0x1a522ecc5d90d2a 0x7bc4868abb0752 0x98c1458dfb0d4a) (w 0x7941b188030bb2 0xb8433182ef05da 0x3be4166861d0c3e 0x2164465891d063a)))) (q (q (q (w 0x41c08888231e56 0x19941108101021a 0x1c0427f8cd69ca3 0x1764131869517b2) (w 0x187c30e8ef910b2 0x26ea380c31d05c2 0x1c04411894b07ca 0x198c17683631006)) (q (w 0xc7477c82cd0c3a 0x1b0c4a786650442 0x332449547018296 0x1be426b8b7a9993) (w 0x142474b8c810342 0x33241d38823056a 0x2fb41db836106aa 0x1b7c465891d06fe))) (q (q (w 0x1c843618983129e 0x52c57c875f0d96 0x332607c8e288343 0xad4128c2510735) (w 0x2fb4168839b84ce 0xd8c17682f3098a 0x24740cc8cc91006 0xf3c6b54cd78cce)) (q (w 0x79404284190486 0xbbc3dd88e3143a 0x11e4245848707ca 0x1424640894b12ee) (w 0x18fc3318cd71046 0x1d7c0d087010d2a 0x52c3618af9129e 0x8843328b6b1ca2)))))) (q (q (q (q (q (w 0x39ec49541a18076 0x3cc418e834d06fe 0xb343088f291046 0x2264121470185da) (w 0x35ae14e826299af 0x404262839b17d9 0x14244958823069a 0x1c0416682d10a0e)) (q (w 0x2474179822105da 0xec0d0835316d6 0xdf40dd85808343 0xb846c5828504c6) (w 0x2d41bf87bb063a 0x19941a983b90766 0x208c02a810108f2 0x380c0a8814b0a9a))) (q (q (w 0x884702883910b2 0x2c3465b88cc8737 0x121c3dd88e300b2 0x187417082e30916) (w 0x8842a68695069a 0x9ec121405990b2 0x32de11086658502 0x198c13b827d0485)) (q (w 0x2f641708263196e 0x141c495863f069a 0x154080805909fe 0x380c0a8814b1046) (w 0x1c741cd8b6b10b2 0x1c1c50a86cb1382 0x16601d82210342 0xec02c8b6b1201)))) (q (q (q (w 0x1645b5889280b3 0x17844e640598076 0x1d542c5894f1306 0x141c06e854d07ca) (w 0x37141ce8e788343 0x1d7c03087230d4a 0xe6e243854d1822 0x2b4a65bc5a51145)) (q (w 0xc3a702c75f0a0e 0x1ac41b183b9056a 0x3b43af87ef0e46 0x11e4451873f0a9a) (w 0x106c20e8ce907ae 0x88c0578239046a 0x394631688a7000a 0x170415c808d04e5))) (q (q (w 0xe3c1c28db31352 0xe740f78e7b05e6 0x10a437a87ef0d4e 0x228c39f84d101da) (w 0xf541e783d71bd6 0x392c20e841f07ea 0x11e423e87ab010a 0x146b8854d15fa)) (q (w 0x1cfa046c8af114e 0x1fbc35280ed003a 0x229c0028363073a 0xee467f82f283df) (w 0x54402a8e4b03de 0x1d7c3918af90d62 0xe6c44e8e51011a 0x40408681111022))))) (q (q (q (q (w 0x141c4b788a7000a 0x9bc2fc408d915e 0x180c31c82ed067a 0x1524231894305de) (w 0x25dc2608d710a9a 0x1d7c70289cd097a 0x2be450a894f1306 0x2340a586c50d86)) (q (w 0x189c34488af0a0e 0x22ac43f88a71142 0xec2bd8059000a 0x236347883880b3) (w 0x185c32089d10ee9 0x2744239837c83df 0x187430f82e11376 0x19741428e09063a))) (q (q (w 0x8845a281ef0cc2 0x2ab2139c08d10b2 0x18642c389bb1cce 0xe6e11086611e36) (w 0x118e04682210e01 0xecc03082b91ced 0x1b2c38e81510772 0x1eba30bc707142a)) (q (w 0x157430a8565092e 0x1ebe0e18d6f15ee 0x232c48e861708c5 0x35bc4958111020e) (w 0x118e046810d1046 0x39943dd87af09fe 0x9cc471839b06a6 0x208c6b781011126)))) (q (q (q (w 0x393a30bc08d021a 0x7bc1eb8ead00fe 0x2341398b451c52 0x1b1450a870084e7) (w 0x20e627f87018296 0xd4c73287bb0f5e 0x2346b782210736 0x2d161108d548f5f)) (q (w 0x2d1467fc5651d31 0x9cc47187af026a 0x185c0468893096e 0x18c426c892a84e7) (w 0x1a0a26cc66113c2 0x24ac1bf863f1072 0x13641a9885b17da 0x1b0c36589830e42))) (q (q (w 0x9cc41144d99c06 0x224c110861709b2 0xe4473d4273811a 0x23343f48e4a89b3) (w 0xd8c40180ed01f2 0x3c4230bc08d0462 0x187c17189bb1492 0x387418747af8c3a)) (q (w 0x1c743078983142a 0xdfc1d98ae10e36 0x185c734831d121a 0x247411081010222) (w 0x21643d7892b1196 0x33244014839811a 0x2341b186171aab 0xc741bf8bec8c2f))))))) (q (q (q (q (q (q (w 0x23442c87af0442 0x12a41fa8e5e8f5f 0x1fc524841b083e 0x185c3d78e2907ae) (w 0x36ea30bc08d1072 0x2b474c47af84a6 0x2b604688e31126 0x118c27f8cff15ed)) (q (w 0x2b473287bb0386 0x1a2c30b88e30202 0x2b2231c08d1126 0x23444983631aaa) (w 0xc7430e8af6815b 0x2fb4380837f09fe 0x1eec0e1868b0442 0x1c0604688e31cca))) (q (q (w 0x38a45a2861b1491 0x118c0568701026a 0x1a2c44984b70c2e 0x33dc36140ad811a) (w 0xe4428d8e031e52 0x1a2c49580ad1046 0x22aa046c08d04e6 0xec02c808d09c2)) (q (w 0x52c6e883b280b3 0x5441578c54811b 0x4045e240ad8772 0xaac4bc8ef884e7) (w 0x3c6c2c389bb155a 0x1e0457c82210cc2 0x2b2231c625133a 0xd4c30bc2f303ca)))) (q (q (q (w 0x2be435884630e03 0x88431287810e46 0x4041f2894488c7 0x141c78d839b1376) (w 0x2674765880f112e 0x267615c8db29073 0x253c1dc83b30c72 0x18943c087770e46)) (q (w 0x15346b8848708fa 0x15ec28389f51a1e 0xb84139834c8c73 0x225c73e87a504c6) (w 0x203c41c83530c72 0x220441788891d96 0x118e1108463111e 0x20e61b18c050119))) (q (q (w 0x794121827b0cc5 0x187417082ef161a 0x18fc11082cd03c2 0xe94332866293eb) (w 0x27d41a6831d1016 0x154380863f0442 0x8840a581510202 0x1c8c57c86b11c06)) (q (w 0x297a332c6250f02 0x22ca380c56503fa 0x18741708b0d1c5a 0x3b2c4078273069a) (w 0x188c34a8665105e 0xec02c84630442 0x162c4b38b3684e7 0x250c334837f0bc2))))) (q (q (q (q (w 0x253c2838f150c1a 0x185457b44639306 0xa040cb86630352 0xabc121820904fe) (w 0x39a41bf80f9076e 0x6a60de8221063a 0x26ec0f2847119ad 0xb3430e896705de)) (q (w 0x6a478e46658442 0x6a602a86651cd2 0x180c2ff84f90891 0x35442888023003e) (w 0x2cc439386a50cd6 0xbbc6e282b50c1e 0x7944098821104e 0xedc15782430352))) (q (q (w 0xd54332831d06fe 0x15430b835306c2 0x54408081070222 0x1dfc2a1864d0296) (w 0x20e470187771306 0x1e04358872315f2 0x161a011c2210c4a 0x21142c541a99cde)) (q (w 0xf2c1e389ba8893 0x78c12d81a88c07 0x387c6bc41a98442 0x19a62d1881c8ccb) (w 0x1f9c405828518a1 0x18fc3458d6f0cba 0x380c41c802313c2 0x1e043918af90d62)))) (q (q (q (w 0x6b2011c2210c4a 0x6464b382ad0322 0xdec1bb8e091cce 0x98a142c221037a) (w 0x23405682e104fa 0xe6c1a982851b1e 0x2366b7882f0442 0x2b66b78e691165)) (q (w 0x2bdc71084510969 0x186430e861f0cc6 0xa160de8d6f015a 0xddc704819117ad) (w 0x6f4142865b06f6 0x5f20c8c82f0442 0x263c2a981b71bb2 0x26ec55683a3055a))) (q (q (w 0x187417082e312ce 0x6440568d6f0442 0x1c8c57c8979011a 0x23601186250f02) (w 0x8c0468ecb101d 0x8e139803b00b2 0x186430f88d51b15 0xd5c1b386f6811b)) (q (w 0xecc4ce83b8815b 0x64622583e282fb 0x18fc345852f0be9 0x5f41258dfa84e7) (w 0x2b14725424b9b8a 0x227464d84ab0e7e 0x1c042b281010b5e 0x380c40882731176)))))) (q (q (q (q (q (w 0x20cc312878115f2 0x11f41624285978a 0x35c420685070496 0x15ec68785070a9a) (w 0x253c39188a7000a 0x5443bf89c10eee 0x1e0457c814b0222 0x5dc27342c58c4a)) (q (w 0x1cfc7428deb0956 0x227465d8ab71996 0x38b43808b0d0b5e 0x18fc41988bb0aca) (w 0xa1445082c5115e 0x1e0457c8e031022 0x164011887f0c4a 0x16bc44e40238076))) (q (q (w 0x326c255860280b3 0x286c50e83fd0e02 0x1f343e385af0fa6 0x139a0bbc03b0046) (w 0xb8418e42858a46 0x88423142c5874a 0x103616882ec8737 0xdfc2c6861d0629)) (q (w 0x27344a183e50bc2 0x253c4c184bd0982 0x178456f84ba8beb 0x1f4a30fc66f1286) (w 0x2dac3f048138b5e 0xec01187cd02ee 0x17846d28dc28047 0x44c4c18d230c4a)))) (q (q (q (w 0xee08989511b52 0x107a0bbccd91c65 0x263e1ea89678932 0xee1c5803b1971) (w 0x1afa4cec1770045 0x1bb437484a50b76 0xe4137833d042e 0x210469e82930042)) (q (w 0x1ac44a78d9d060e 0x1e043bb871315f2 0x141678a070c4a 0x2732137c1130602) (w 0xcf647085911d8e 0x2332420c0ed0eb9 0x38cc01148e181da 0x1b0c4a88af49377))) (q (q (w 0x27d601181131376 0x216441182731255 0x380c56fc4e104e7 0x25443c38ade95ef) (w 0x2b7e1678af70d86 0xabc1d7825f0481 0xee45b9860a84bf 0x13fc34385e104be)) (q (w 0x24ac31f84870a9a 0x285418083371202 0x1c8436487690d8a 0xdfc57c875f0d96) (w 0x2544183820b1b3a 0x27d456f8e330d86 0x8c1678113133a 0x241445482ca95ef))))) (q (q (q (q (w 0xfac221840e9153 0x1bac24082170a9e 0x140428286f313f2 0xbcc13383b8881f) (w 0x103c42a444386c2 0x1bac10b80010072 0x44c18080050de6 0x33e427f8ad28073)) (q (w 0x15ec2218039124a 0xdfc1678113060e 0x22a46ce83870702 0x1c843af8af7059e) (w 0x28544a8894f0e62 0x1b0c36486cb15f2 0x2b7c1188e330d8a 0xe6011899d13ea))) (q (q (w 0x1bd42b4843b0bb9 0x128c2828e730bb2 0x328c26086610942 0x85c4018001007e) (w 0x1bac1a98363126e 0x37a437983b90dce 0x24ac31f844304be 0x247419b88231202)) (q (w 0x8c418080050af6 0x1c844a786c5142a 0xe041bf87870d96 0xc1c1058d9d070e) (w 0x254457a8adf059e 0x267408989bb0d86 0x1704305425f8046 0x39cc5bd85ed075e)))) (q (q (q (w 0x1304251850505da 0x85c000803f1946 0x1bcc3b386e70dd6 0xc0400289250df2) (w 0x44c57a82cf060e 0xebe6ce83870702 0x13ec66287150e99 0x1534251898d007e)) (q (w 0x12f426085491ae2 0x110c1d78cf909fe 0xdfc56f825f1152 0x1d7c6ce830715ea) (w 0x25444a787690e42 0x1b243658af9142a 0x19344dd86c50d86 0x8c44ce81130af6))) (q (q (w 0xe601c8023059e 0x44c4a789830679 0x1e7c336425f8a0e 0xe24523433d8e26) (w 0x97c4d38896875f 0x1384444814b0d86 0x8c08980391126 0x36244864039933a)) (q (w 0x1b2c5bb88e31d4a 0xb3c3868711142a 0x1e1c139440f90f2 0x44c20782cf15ea) (w 0x17b45bd860a84e7 0xc0400285050a02 0x3314260440f8ece 0x171c2d9840f0a9a))))))))) (q (q (q (q (q (q (q (q (w 0x18fc15e83b9126e 0x24ac10786f90e4a 0xc1c1c083871bd2 0x1d7c3b78d9d15ea) (w 0x25444a787690e42 0x1b243658af9142a 0x24040a586c50d86 0x15ec48e887904e6)) (q (w 0xccc31682cf0226 0x267401c80230602 0x1a243908ed2841f 0x30dc0a588970d96) (w 0xccc63382bd1112 0x267444981130602 0x8c01c820f10c6 0x1f4c6748a1a8073))) (q (q (w 0x281c0f287e10b5e 0xae46e5420f8fc2 0x83c011427386c2 0x3702107c0390f96) (w 0x141c3bb89831286 0x20b45998ab2881f 0xa5c2c586ed07ca 0x2b2c16b81190416)) (q (w 0xc04002857b15ea 0x17062f0838b059e 0x333408c81150d49 0x1c4450a8745105a) (w 0x1bdc3ec85c10e1a 0x18ec2f38ecd04e6 0x144ec89430cde 0x141c16787dd0602)))) (q (q (q (w 0x1f5a139c2310716 0x1a9412545c195a6 0xf1a2ecc7dd105a 0x3ab41ea8165152a) (w 0x392c3e385d90fb2 0x82c2e087d3010a 0xb5c3e181010232 0x27043c38af51596)) (q (w 0x1e7439187130d62 0x39d43d082730f3e 0x199c1678301000a 0x9ce1c587d70a0e) (w 0x2a4216bc3fd0b15 0x28941c5866f1d9a 0xe2c13987c9057a 0x13843eb85070f96))) (q (q (w 0x8e01c8023041e 0x83c01189a70fc9 0x18c472340238072 0x641e240398c2a) (w 0xf841ed8439002a 0x9ce2d78816841f 0x251a2e0ce9911c5 0x21e22ecc05b07d6)) (q (w 0x16d446c45e7990e 0x1bb62d788848bdb 0x176238ac1111da9 0x12a455a45d98222) (w 0x33323a6c6410e63 0x1c3c51f47678226 0x141c1c58af5196a 0x1e1e5b58af28ed3))))) (q (q (q (q (w 0x2d1a0b9c1730031 0x16bc44948558226 0xdf61a3837c9153 0x14444a1c4a30979) (w 0x26762528dbc928f 0x35c42a68b871791 0x27d610787d89377 0x289624382bd1dcd)) (q (w 0x7a63b781e91dd1 0x20523b7c5af1005 0x4a40928a450782 0xbb41668ad10202) (w 0x1ddc358894f1306 0xc9418086250f02 0x2b44363831a8783 0x88419283c10f0a))) (q (q (w 0x12d42b283e28d8f 0x139418584a90c42 0x340c0da84971c62 0x31dc46680a30ab2) (w 0x7041a58559093a 0x3c427f851b1046 0x3d407488cd0f0a 0xbcc0f28abb03d2)) (q (w 0x1c744868a150aca 0xd415e83b914b6 0x247449588cd10f2 0x102c0a3819f0b5e) (w 0x3a407a83630d8e 0x1daa0f4c0f10ede 0x21bc1768de30c1e 0x1ddc1e086b11306)))) (q (q (q (w 0x18941b180350f02 0x1fe447e89050ea6 0xc2e0a3819f1202 0x3a841e0c3251c29) (w 0x8c00d88030252 0x7ac752872a89cb 0xeca3b5c7290e6a 0x4a4114831d06fe)) (q (w 0xbcc17682cd0ed6 0x18943c087230d62 0x296c615476b86c6 0x1dac43c88e31d4a) (w 0x7a427283630d8e 0x3a407a80f10616 0xafc3d341e98046 0x47c708430b857a))) (q (q (w 0xf0475444e5864a 0x1b1e0f480231126 0x1894250851b1625 0x2dbc0928a49101e) (w 0x225c44986c70202 0x6a0f4c02303d2 0x30a363c73f09c6 0x138c408476b8146)) (q (w 0x20dc3f7476f8fce 0x138c44e48159802 0x16bc3b78e4b0fea 0x1ddc4c1894f102a) (w 0x20de31287810d62 0x20dc40384e3115d 0x18943c086b10d8e 0x20de1678cee89c7)))))) (q (q (q (q (q (w 0xa12522cd3d1155 0x38c40b086410952 0x28c064863b0686 0xae437487bb0d7e) (w 0xa3410b82af057e 0x254438e8acb0762 0x291437f8a151352 0xd448e82310af6)) (q (w 0x24ac455838b059e 0x1d1c3cf8c011046 0x22ac4f38363106e 0x56c271892b119a) (w 0x3a407a80f102ba 0x7a419a82310046 0x20544be88ae850b 0x1cc74f428d9106))) (q (q (w 0xa343b7899300e2 0x1ac44a789830d8e 0x18943c087770e26 0x1d1c3cf8c0080e7) (w 0x1c44c988371046 0x21e415e8dca8687 0x233440183630686 0x3c4039892b1156)) (q (w 0x7a414280e901ea 0x392c37640738046 0x45c4b88cb8850b 0xa1419a43438a36) (w 0x3a407a875d02ba 0x224c43f8343101e 0xc2c5b2415d912e 0x5740af8c7700e2)))) (q (q (q (w 0x8c07480f50eba 0x21fc1a1880f0716 0x203c0e088971126 0x224c44b80230686) (w 0x1ce0f4807310fe 0x23343128a030d8d 0x260c146876e82bb 0x1ddc38986b1129e)) (q (w 0x2792142c6250f02 0x200c41182cf06c6 0x57409182851156 0x40407480f501e2) (w 0xa16235858482bb 0xa36225846b0029 0x1cc01181e902b9 0x48c07a875c82bb))) (q (q (w 0x21fc1a1880f023a 0x1cc0ae88971126 0x1982039c1e90046 0x82c41b83530072) (w 0x1c4c565838b0d2a 0x1e043bb8983120a 0x222448088a10c4a 0x12d201cc1e900e6)) (q (w 0x10e4039c3c9078a 0x540aec00f0032 0xd8c07887f883d3 0x1f7c74688f8866b) (w 0x1c7440d8951142a 0x306c1d881170e36 0x46c45082cf0716 0x21bc15e84b7066a))))) (q (q (q (q (w 0x308453043438b5a 0xd8c3ef88f90aca 0x254450a897d0372 0xe2c1db871b0e3a) (w 0xd0c08d88a1059e 0x24142d6886f057a 0x8c01c84e11112 0x6e6171831c8073)) (q (w 0x12d21a1c2cf0fbd 0x940f844e38952 0x1dbe27387748d8f 0x20560a58b1d1a79) (w 0x44c356c6ad0295 0x25dc176497d859e 0x1b143618a15129e 0x264e2d088e292ef))) (q (q (w 0x52a4d4c5951219 0x253c6da497792ee 0x19447149e792a2 0x12a43104a458f76) (w 0x2b7e37f8d8895a7 0x174c00c800f01fd 0x2c4e2c7888a95ef 0x542559c6111565)) (q (w 0x16445a74b1d9d72 0xb3c1b186ac8b23 0x2cce1e484b49663 0x350407b80f106f9) (w 0x3b721bec9e10952 0x155c0e38d5b01ee 0x3c9a295c52b10ae 0xb1c11f4b378b5e)))) (q (q (q (w 0x363c10483ab0446 0x5641e481cb02b6 0x158407880f501d2 0x1e944f08a390ec2) (w 0x20ba0acc63f1db6 0xc040ac880b135e 0x28e407b89e106a6 0x5621d5c63f1db6)) (q (w 0xeac76e83171486 0x1584078815302b6 0x1e944f080f7011a 0x155a046c63f1db6) (w 0x35407f4153891a 0x56e249855682b3 0x380a1d5c4390791 0x237251cc3891dc6))) (q (q (w 0x21ca521c5b30b36 0x2d16521886b0b32 0x2e2a5a3cd010d05 0x162c4a8894f07ca) (w 0x254c0a7820b0d86 0x13c42a749538226 0xeda240c48116e7 0x172c51f42b18562)) (q (w 0x172e1cc811712e6 0x1f6451fc0f10ff5 0xac61c782b096ef 0x2b062a4837f1581) (w 0x105a5c3c1131139 0x274404184a11caa 0x2f262cb88729717 0x19825ebc083083d))))))) (q (q (q (q (q (q (w 0x16bc43583d517ee 0xfdc4a04bf78b62 0x2e2c2718729082e 0xf5407480f50106) (w 0x16bc2a6886b08f2 0x105c27f8682882f 0x253c4e083b306fe 0x1ddc3bf830b0e46)) (q (w 0x18fc3128a2f0f02 0x2e2e1a98c6f10fa 0x161a5e4c0231791 0x15942f886810546) (w 0x2f241ba85971d56 0x21f45c5863f1056 0x270420b42a398de 0x1ddc3bf830b129e))) (q (q (w 0x141c2d88625145e 0x18e4755441786a6 0xa8c20b87c90b2e 0x31bc2d8886710ea) (w 0x3c43f542a386a6 0x31bc1518bf6882f 0x146c2e542a39e0a 0xecc15c8de88b97)) (q (w 0x120c5b946398772 0x2e845a8872896e7 0x1bc427d4b518376 0x2e2e02f89228de3) (w 0x116a02fc05f02a1 0x358a22dc983129e 0x2f2c4924ba18146 0xd9c15b83b89793)))) (q (q (q (w 0x3dc07a8de497ef 0x3aac2b28c0187aa 0x123c4a04c1b9d3e 0x13ac2a44c2b892a) (w 0x12e47774c518a02 0x165c60d44b987ca 0xbe43104c1b98de 0x12a400a83c885f3)) (q (w 0x332c74d82f90956 0x15946748023156e 0x3a7c34a8eab0c7e 0xa8c3118c1b0b2e) (w 0xa8e7838c6f0a86 0x16d42b28d3911cd 0x13ac5bd42f98b3e 0x336a2cfc54d0a92))) (q (q (w 0x3c43fa4c1b8bc6 0x2b41c38e4c98ab 0x231a65cc6f50c72 0x11e462a88c787aa) (w 0x36da662c2a30a9a 0x2b431c4115822a 0x268e24789a2999b 0x18e266bc61b156d)) (q (w 0x32e266cc6f51bf6 0x146288cef96e6 0xf5420c4cf78602 0x7dc2ea857899ff) (w 0x205c40e8d9b07aa 0x202e31f88111016 0x1f6a680c12f1e2d 0x3c4420d4d038046))))) (q (q (q (q (w 0x1c0404380e907aa 0x348e2d788e69a1f 0x1414280843b19b1 0x2704233854d1be2) (w 0x11e420d84e30e46 0xf5470987810efe 0x2cdc3128087118e 0x229444689131d76)) (q (w 0xf1269cc0050546 0x107c1fe8d4181d2 0x3c8c04380f5083a 0x33dc6624d51917e) (w 0x1c8c2d7847d11be 0x153423c88c70f02 0xa8c312877f1382 0x11e46a888c700b2))) (q (q (w 0x1dfc4e082a30a9a 0x33dc51f4cc58c4a 0x1c8c45d85a31212 0x18943bf89c10f02) (w 0x113422585729aa3 0x31526adc49b1aab 0x31562d788df19ee 0x33de67481dd1a1d)) (q (w 0x33dc2d78c551139 0x270466285051aa2 0x18943c0877f0e46 0x165c6818d390546) (w 0x103e207862498ab 0x165c452826f1119 0x8c462a81470046 0x97c5a74c558546)))) (q (q (q (w 0x5dc50d4cc58226 0x165c3ed4d0f81ee 0x78c58a81771a73 0x343c0fd8b371512) (w 0x389c4ee4b158546 0x16bc3e9832b01ce 0xb7425986208657 0x239c4eec63f161a)) (q (w 0xcac66285af107e 0x15943808ce91a32 0x343c0fd8b150532 0xf5444e432b8546) (w 0x24d445d82990b5e 0xcae1518c550656 0x102400a8cd713a1 0x231c271841b08ce))) (q (q (w 0x1ff2204c3d5010e 0x102469c48c78b2e 0xf2249acebb166e 0x8d418e4b15801e) (w 0x198a62ac61d1e1e 0x15e40f286151d26 0x78c5444cc58ae6 0x23143514cd783ba)) (q (w 0x4440f886e50d32 0xbcc14782d105a6 0xecc176814b0886 0x2be43918363145e) (w 0x1b9631287810d62 0x7437280f9118d 0x339479285a30462 0xcac75d8b3707aa)))))) (q (q (q (q (q (w 0x231625b82a3126a 0xd8c3728e8102a1 0x18943c086b115f2 0x343e16682ee8dcb) (w 0x142425c846b1015 0x12fc09a801509fe 0x12a41e48101097a 0x1e2c310831d0942)) (q (w 0x12e6180863f074a 0x38244de866d104d 0x183c3308ef906fe 0x185c70182ef06a6) (w 0x25e425eccd7096e 0x8d468784b90d2a 0x150c3118a8903ca 0x1ac457c87230b5e))) (q (q (w 0x1ddc4c1894f0f02 0x3c944628cd70c4a 0xcac59b83d519ca 0xa8c2d184b7126a) (w 0x12e675d85d50ba6 0x87c18e8dd30485 0x5441e5810100aa 0x18742b780ed0296)) (q (w 0x15be312878115f2 0x1a5471c82190979 0x1c8c2a1862304b2 0x260c3c086b115f2) (w 0x175466b86250eee 0x15bc54481e50972 0x8c42d186e5118e 0xf546728f25118a)))) (q (q (q (w 0x2cdc19584b7126a 0x2be44bc82a31d76 0x12dc49a86250f02 0x1e043588cc50546) (w 0xf546728f250c4a 0xcac1518ebb166e 0x3c841cd88b68973 0x180c31281f50eee)) (q (w 0x3dc0438613045a 0xcac151832509ca 0xe6e79188bf0972 0x3644120829d06e9) (w 0x18245b244bd863e 0x7cc79088b70342 0xc54080837f097a 0x8c18f82db1be6))) (q (q (w 0x12e41108f230736 0x19920d0c2a30656 0x7ec011439b874a 0x282a25ecce919ee) (w 0x37cc00980230736 0x38b425e8405009e 0x35e450e856508e2 0xa8c19584b90342)) (q (w 0x12a458c41a1896e 0x107c02384148547 0xe6e09a831c8657 0x85225cc5971d55) (w 0x37a437986a5022a 0x3f43a741158702 0x287c0978734842b 0xc7c07e8b8d1bce))))) (q (q (q (q (w 0x382444e883f102e 0x15be44e883f102e 0x185e08883ef0981 0x23c2336c4a51099) (w 0x10e4599480b8392 0x3a407a8015041e 0x2784345852b06fa 0xdf64eb85d50ba6)) (q (w 0x107a295cd1b1935 0x1a2c046484d987a 0x1d2403a884c811b 0x14ac27184ab03fa) (w 0x3aec59b83d51936 0x68425c859711f6 0x161c0288404909b 0x68475148c58b0a))) (q (q (w 0x21c44d83c0918f 0x23c630d8d5c8783 0x1a920d4c1a90781 0x114433143c19696) (w 0x26f65f28776926b 0x371a1cdc2290735 0x90a50fc221063e 0x1d8444c8a3d05fa)) (q (w 0x23c420e858b091a 0x1d3c1fe822300ea 0x2c6607b80ef01fa 0xb3c78e836315c1) (w 0x22dc0d488bb0716 0x31bc07888b3011a 0x22fc426802301ea 0x5dc58c408d918e)))) (q (q (q (w 0x231c04688bf18de 0x214c3e841a9909a 0x28f41fe807503e6 0xc7c50f8603158e) (w 0x3f479181a91176 0x22fc0468c6f01de 0x3b02046c84d118e 0x16bc46c41a98cb6)) (q (w 0xdf401c47d18342 0x23442681a10046 0xabc262437d8fa2 0xbec2b782410226) (w 0x38ca2b7c3530cb6 0xec44e465b8d86 0x1cd4111856f1c0e 0x27744738b0701de))) (q (q (w 0x3dc2d7883f0fa6 0xdf40fd82990aea 0x159474f87011c5a 0x8a01dc84d011a) (w 0x213425e85651802 0x3c1214cc03b011a 0x213401d84bd0342 0xff420a41a1811a)) (q (w 0x138c07783c9187a 0xa6410181a11936 0xec67483d503ba 0x245a01dc84d011a) (w 0x686471808d8b32 0x32e214cc1130ed1 0x32d4636437d8e42 0x12f628381130afa)))))))) (q (q (q (q (q (q (q (w 0xd8c1dc89c70fbd 0x21f41c588648adf 0x237c0ea89088afb 0x75678485af0b46) (w 0x162a3e8c52714d9 0x18a233ecc130cfa 0x2baa3efc3271cc2 0x2c04490484d86ca)) (q (w 0x189c2de85b70d12 0x229c3ef887510a7 0x35b431647df924a 0x16cc43a48c787f2) (w 0x277646f862d064e 0x169c43a48c7918e 0x231c484862d064e 0x223a3efc8a70fbe))) (q (q (w 0x23bc45387df0d82 0x1f7c0ea891c8fbf 0x75645388ef1226 0x1f7e5fd8d291af5) (w 0x2472463c59703a9 0x223a463c8c70c5a 0xc9c191887510a6 0x214c2cb891c90a7)) (q (w 0x231c0ea88a7124a 0x214e3bd8c6083ab 0x1c62463cc61111d 0x129c68b8a1f9492) (w 0x26ac1b2888e947b 0x361c51e49ab86a6 0x2f2a51ec8a711de 0x138448e4ac79332)))) (q (q (q (w 0xe444264ac7958e 0x3ac4fe8718909b 0x26ac44787ff05b6 0xc9c42d8c6106d6) (w 0x1e6443a872312b6 0x2fcc33782bd0f3e 0x16e42de85b70722 0x30fa075cac71242)) (q (w 0x2484075891d1332 0x14a441085b9158e 0x23bc0ea8a3d09fe 0x13fc53640eb914e) (w 0x2f2428788210272 0x199c31287771306 0x23bc0ea80eb11fa 0x277448e40eb914e))) (q (q (w 0xc9c2cd887483ab 0x1c661fc89130c5a 0x1c6451d8be9143d 0x3ac48e81d5094e) (w 0x2aa2075c8a711de 0x21920eac4f306e2 0xecc1dc8389057a 0xb546d886508e33)) (q (w 0x15942c3820b0606 0x145444685e11116 0x19ac70e8adb0a3a 0x225c3198d0912d2) (w 0x152a410c3890d1a 0x36c45bd850d8a1a 0x18d4181820d0df2 0x19545da87c50c1e))))) (q (q (q (q (w 0x1c6c4a8838915ba 0x1c844e0871d12b6 0x2224279836b125e 0x25444c1895b1042) (w 0x223c497871b0e3a 0xfe4446420d86d6 0x166c09384cd110a 0x13fc28288870b66)) (q (w 0x1be46d88b7b0a96 0xc0e4478147033e 0x18d4181838712c5 0x194c32a8bb50c1e) (w 0x1c844a8895b1382 0x1f141dc871b0e3a 0x203c1b584f3057a 0xcc44318a75041a))) (q (q (w 0xc0e1978147033e 0xc2411581010549 0x16142c3820b00a2 0x13fc2f0888b0aca) (w 0x256c684866b15b6 0x1c6c38e89511306 0xaf41da83b1111a 0x70444b86330716)) (q (w 0x203c18188890d1a 0x218c53a836b041a 0x51c0cf87ed112a 0x83619783290662) (w 0x1c74152ca151a79 0x3182181c2bd0762 0x1dc418148218b8e 0x17fc6304303841a)))) (q (q (q (w 0x1ac44c187930cd6 0xb3c1768dcb0dfe 0x1a3443e85ff8c66 0xcc4181887b10de) (w 0x21ba181c20d0ee2 0x2a124b1c57d1a22 0x8341678771057a 0xcc4194830312c6)) (q (w 0x258e29185588607 0x1562467c8cf0969 0x2e3a4ccc52d19aa 0x6c40da849d01ae) (w 0x266410785230ab2 0x6c61f083db07aa 0x171c01982530759 0x22944ad856518c2))) (q (q (w 0xdfc1d883b50e3a 0x228c15e88af0c66 0x233a1d6c8650b4e 0x38f24ccc1c10362) (w 0x20cc467899907c2 0x266643285a71146 0x3d40748b350e7d 0xed444f88a50aca)) (q (w 0x2664408888316d2 0xaf42d388a3075a 0x22b4450868d115e 0xca4198830310ca) (w 0xc0e1068771065e 0x15e42b283d51485 0x183c17581e50aea 0x256c32a86530b8e)))))) (q (q (q (q (q (w 0x1c64451871d142a 0x22b440884f30b4e 0xeb63b888650fde 0xed616787711509) (w 0x203438cc38915c1 0x1dc419883b5057a 0xca410683ad059e 0x15ba1d6c3030662)) (q (w 0x13cc52643b5857a 0x10bc219849c8adf 0x266464d8eda9333 0x70c2ab84a90c82) (w 0x390c30549998ab6 0x139c1a3896a9357 0x190433086410952 0x22ba1a3c9990ab6))) (q (q (w 0xd1a4b5c827125e 0xfcc26349998a3e 0x27f667980fe93bb 0x287e2ba827f0065) (w 0x32624eec52513b9 0x14942af4a3d878a 0x29d61b8897c949b 0x2a162f783ff0b09)) (q (w 0x2b1e09d81330789 0x131a580c20f0969 0x35d2583c3c70792 0xd946ba4b1986c6) (w 0x2cd631a8db09667 0xd7e279835f0ca6 0x4fa59ac6371669 0xac551413f81aa)))) (q (q (q (w 0x183c41085789547 0xd9417982ed03ca 0x214403d86029043 0x13941928221048a) (w 0x136e1b284da89cb 0x180e0ef81e30b11 0x2b22421c84307f2 0x221a428c5370a62)) (q (w 0x166c3a44b4b8076 0xcc419487290df6 0x4c006801703c6 0x2041634b8f8c5a) (w 0x4c12a8241045e 0x2f9612d81df03ba 0x212a600c5b30e51 0x95432685a71c82))) (q (q (w 0x3002636c1e303ba 0x5c009800d0662 0x5c5c787350c5a 0x2f925c7c013001a) (w 0xd941d84be58662 0x166c5f2882a9803 0x21643e3857b0602 0x2f9408d873e97cb)) (q (w 0x5c006801310b2 0xcc45154be58f8e 0x78c0ef80131a4e 0x189c3448e2a9457) (w 0x217412d81e303be 0x213c515872918da 0x1f1c42c8b8f17ca 0x28ae009800d002e))))) (q (q (q (q (w 0x4c00685af0e69 0x4c6934735802e 0x1bba5c7c1e303be 0x33a47914be5888a) (w 0x1cd639a884f03ba 0x31b60f181dd0ae9 0x28ac39ac5970e69 0x78c0ee89749457)) (q (w 0x36ca4bac5750bbe 0x77c2c34c039806 0x2c445564cb583c6 0x2e3c3018627094e) (w 0x21642cc884f196a 0x96c0f181e10b5e 0x9544ba4cb58816 0x20ba4bac1e303ba))) (q (q (w 0xe4c5ef4c15982a 0x5c39a88cc97bf 0xb1a39ac013001a 0xb1e1228e6d010a) (w 0x1cfc39482bd186d 0x18b44308323065a 0x4c00b800d134e 0x9541634cc58e6a)) (q (w 0x95612d81df03ba 0x1d92163c0231085 0xabc15f8243010a 0x774009800d002e) (w 0x20fc15e882b03be 0x331442141dd996a 0x51c65a883f058e 0x12844ef84be8ecb)))) (q (q (q (w 0x2c4408983e506ca 0x210c2c4885d0d26 0x213c63f82c70c4e 0x78466b872b0b1e) (w 0x51c2a181e303be 0xc9c39f81dd1456 0x20fc12a832d0eba 0x340098735196a)) (q (w 0x1d944ba41dd802e 0x166c2d3884f1096 0x3400b81dd0e52 0x2ab20eeca2b0026) (w 0x5942c381e19a22 0x161c0f0858884ab 0x211c12d81e303be 0x6542b041e183ba))) (q (q (w 0x163c3a4425b907a 0x4c006801703c2 0xd941b58c1483c3 0x25d442542c78026) (w 0x77442384e103c2 0x7864ba8f2283bb 0x20fa39ac2bf0771 0x165c2d7884f137e)) (q (w 0x77446681e303be 0x77e0098017001a 0x774466803b03c1 0x7760098017001a) (w 0x1cf20f0c5291781 0x3400981dd03be 0x4e4581400d802e 0x7760068a3c8027))))))) (q (q (w 0x77e31c83691bd1 0x1d26167836519cd 0x17ea039c00d00e5 0x1d962c48585054e) (w 0x37e241ec1071af9 0x7b639b836f03da 0x295a4bac5ad0045 0x7041a549df8c1e)) (q (w 0x14946614a3d8a5a 0x305628f8cc29783 0x2a82569c64515a5 0xdcc3284cb59abe) (w 0x24d21b9c6f91b62 0x9358c2a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1491011),(3,1805979735667294212),(5,963857191877664901),(6,163),(7,119860593524869),(9,4503227301542266204636248473313425),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(17,1139537711398584407),(24,896324638614970502),(25,8707894651362471149736),(28,9372085527155850346583),(29,16979533911),(44,109963377582134),(47,153934379556869),(49,153934379556881),(57,9798992004),(70,136354877866057),(71,5760867886269935744369493029289988),(79,47525377332660032134062992879561867270),(80,9961593115210722435078),(86,1819512527667970077),(87,1121523314164293729),(88,9187550532427432124542),(105,15384953880132746133523),(109,8523427204579471048872),(110,3579091736498750930966),(113,100067639189659),(117,7181353014),(138,3456759802611396243639982158753626492445540356),(141,16711606425),(159,963857191877664902),(160,963870386419859607),(161,1927609366165815349),(162,1121500773102297223),(166,1261048029516054535),(169,1153045214564835529),(172,810733705035440260),(173,1153045214564819145),(174,119860593524870),(177,2150128559605231334346751075393563),(178,127008962560166),(180,1396185707164614678),(183,626473226191561373581543989405),(185,9224371949235441213587),(187,66526292402201),(190,1819630179841818684),(192,708130115659372115451963482134),(200,1026935627428962436),(201,7674638254518985408648),(207,548888),(208,136354878521464),(209,10551960978765486694414),(212,77682818994189793674821800),(216,567044547338930426836820418710),(220,855784545655636115),(233,6247244621162532862840330510188548),(234,4612235510914549719069),(235,1040449724912705683),(236,16913375373),(237,140202162643094),(238,118207298977924),(239,14906410432164667056183),(240,123709488029855),(243,1139547610224033888),(244,14631420108),(246,14020912673430744506413),(247,9335183041156771029112),(248,10773348923201055662084),(252,815244452427931781),(256,1062975419295572101),(258,810742502202318980),(259,1026919682362613892),(260,1026919682631049348),(262,77682782190751096599945268),(263,125908712800453),(265,1396172513025081391),(266,815235105236762648),(267,10847144907794660253702),(269,59848285192545700758487175),(277,819750800968704134),(278,8523224525001905701000),(279,69520023849408354581545094),(283,833265998501306502),(293,1819630179841818677),(296,311992928758686608703401328670),(298,75264155698221294521008294),(300,77075810226505036154028182),(301,77380587521261843340894365),(303,124830113842983000930181145),(304,436900847075950640),(305,102266259734690),(311,36573769570976976991485977),(313,109961766969374),(314,8707894651362471190696),(322,1040455772763971782),(326,1076480171736342663),(328,1720444882952527919),(332,4685909891718528278553),(333,31133418946815949248544841),(335,62870489056614781230874760),(337,140202430685341),(338,229252201373749),(344,175930383654953),(345,4685968442362444505105),(349,175925887311889),(354,77075920906969478210011286),(355,10939768893),(356,11879645328),(357,140204713124028),(363,1071983718397427847),(364,163425616602537183589726994436),(371,837769598330101906),(378,238052656472117),(380,76775497440148425603489833),(385,77682782190751096599945312),(389,11275468849),(391,762603104460553610464632094726),(400,29058629673),(405,114362699776135),(410,1008890435613466677),(414,1400689311288639550),(416,1270082716897075218),(417,11363649245956488470569),(419,1153060607929073883),(420,229252201357362),(421,67103020661321796974485639),(422,9408663734191356371094),(423,124258908332187),(424,828754151395762311),(431,7707625167344263710334683779022877),(441,556765093148058399595943209412217467682845),(442,1139514621721690274),(443,1139514621251829917),(446,1059708713483270558811305730077),(458,1720444882952609823),(461,8523251546600273862791),(462,14905541226990418763829),(463,175930249445405),(466,1148522920622260386),(468,631424380963437869832120541304),(469,65894242622850078675615876),(470,77682782190751096734187673),(471,3210003715043230998553),(474,454892702778335261),(477,122060489285782),(478,7416419872882549883013),(479,1540300898059345987),(480,122414069741461539647537158),(481,8449626707038980866180),(482,887298196832829572),(483,896305396087570564),(484,950348591616016516),(485,124804368744580),(489,936861435924906117),(494,139649252048969),(497,1026932878649892996),(500,8486403092793753395252),(504,12027736546106405347334),(514,963883583378350214),(515,1035941177416278150),(516,76473044624341177596190873),(518,169328817692725),(519,69820152100728444130148407),(520,175930249560117),(523,92369244717084),(531,208915598884909),(532,15053020595190753755202),(534,923326993851793540),(536,932334193106534532),(538,210564865777717),(539,986377388634980484),(540,119860593524899),(545,175942530408493),(548,9371986435870628913318),(555,9335083938325132976273),(557,124834577955048839111696463),(559,2251609936497483573855380341899308),(561,124830114095222515898785879),(569,68009604521225754697244822),(576,1585320400316342301),(578,1585335794821341201),(591,8265069197059324772488),(604,15436415097),(606,4685936918815998140441),(610,32988570263574),(620,572008833749524511),(621,563016477431971876),(622,124826092304153396034289690),(624,16980582625),(625,1794244),(626,8523220013705361375385),(641,119688342092277903713206338),(645,1144034165945630846),(646,12986944727638283509791),(661,15369576612),(687,9445746397715132317841),(691,8523364128893101547655),(695,4612140935320965709853),(702,1144014372185038888),(703,619042261483807790925434208406),(704,62870599741582824055120008),(705,125359358738473),(712,3468379729264097042454),(719,123323420585954960468361245),(726,16711491737),(733,227056332455986),(735,6789226069127060463679),(736,136354744303736),(737,32988570263560),(738,572025879065452597),(741,69824827285535),(742,38388006882169101574660121),(748,423386198627786759),(749,138554371768524),(750,130307430383788),(751,138554371571884),(755,136352864993400),(756,21104030009139818081447655068085469228),(758,1008916275814727721),(762,8377207150223629689048501349703702),(763,139654017630414),(764,122106193731505510311919660),(765,139654017433774),(767,4686035978764534865973),(769,15503769763),(777,69823878703367138647023751),(779,12618036868861837647879),(783,7748727289405614060789395989651518),(796,1819630178432155703),(798,8449559153044570308740),(804,1017933926738911415),(805,1144052860663316666),(807,1711437685778645084),(812,109963377033257),(813,226505234243609),(815,5172640921855136240223457207820450),(818,9371986446865275478185),(820,125354929758238),(822,1540282755445891091),(825,1121496374854353048),(830,77077544364577448055324822),(831,9445881521098660233422),(844,1751936540138848260),(845,7379409246058533036055),(846,1720444884832018526),(847,1878069770264739893),(848,4612122918174146920501),(849,1751958533056086060),(850,1823994134176776196),(851,1842008532686258180),(852,1126024165750956215),(853,139651399876734),(854,270245118056013846),(855,140754199847065),(856,3547445),(857,855785096552300595),(859,999887088877985934),(860,3318029),(861,3318031),(862,3481873),(863,1769972931565568044),(864,16711606453),(867,10773348923201055662093),(869,3514649),(870,1031448573240713380),(871,15302459560),(873,3318043),(874,3350811),(875,16711590057),(876,1148555910400819431),(877,279256165802983460),(878,3547421),(879,3383583),(880,3514655),(881,3547423),(882,36573695783999581769146393),(883,3252517),(885,3252519),(886,109963243364404),(887,262472305979671133941301526556),(888,307041169708493860410606764060),(889,1783483730447679532),(890,14942340130748496445506),(891,1819512527466643500),(892,1842030525603495980),(893,8523413693780588937384),(894,262474119257666047147497807878),(896,127008962322565),(897,1013428127752904902),(900,756691058054692904),(901,1711436586065633372),(903,3137847),(905,3547447),(906,1261055727171215367),(907,74961592138865116760277112),(908,270246217769173023),(913,3547457),(914,3318087),(915,3318109),(916,756685010740740136),(917,1026900988382969956),(918,13422616643),(919,20871061526),(920,1126021967331451037),(921,122060489285767),(922,21475328017),(923,1711436586065240109),(924,1134987379439861884),(925,1143994578694602878),(926,963850593599782998),(927,819735405523927094),(928,436900847075950633),(929,3449175),(930,3514711),(932,562984041973194774),(934,1139532766213562525),(935,684627416702812184),(937,1008886589873487968),(941,193520556802065),(942,810728206269186100),(944,1148557008503054546),(945,3481957),(946,1144041314113405126),(947,115465033918153988346667033),(948,4685909891718528278550),(949,62870046294216368882516103),(951,619044981234806482370571747448),(952,138548934582325),(953,125908041670792),(954,1117012568181407864),(957,3121529),(958,3449113),(961,8523395679379461947524),(962,9150409303414520447096),(963,1121496924609388596),(965,137454121574547),(966,4686035996358532849689),(970,3137845),(971,4686035992508094652447),(978,140754603188397),(982,125908041670854),(983,564555066070058200467288162436),(994,8389361709),(999,9150490359409638965264),(1000,140202833797270),(1007,9408961000907109638327),(1012,74960817064825511073480744),(1017,77075810226508334890238102),(1024,16711590041),(1028,14430027923),(1029,1013431975439212689),(1033,109961364316184),(1034,270246217768968214),(1040,14020912730611725082677),(1044,981897982156251301),(1046,1387164214124494853),(1048,9408979015306290380975),(1050,28253036566),(1051,238048294395957),(1052,792374722761754633654071697433),(1053,92369245487144),(1054,14456814951072598404406563834676953092),(1056,810734253583138868),(1057,127007083225174),(1058,139654017458353),(1060,1026940575633997924),(1062,4686036011753104908319),(1064,9408843898519966613556),(1065,1697925787183579189),(1066,819741999438700567),(1067,140752589545632),(1069,175930383761439),(1071,207264452149328),(1076,1035926878865449012),(1083,2150098843603716468584700197396484),(1089,139650191056927),(1096,98967590600869),(1100,139654017433777),(1101,60755274673633356132974724),(1108,136351522037812),(1113,125356406153268),(1115,139653278580857),(1117,125356540370998),(1119,15302459513),(1121,138553766936697),(1122,8781690634858846077128),(1123,14020336212679850819691),(1124,98966516506685),(1126,1116972980930379896),(1127,1031432078888337561),(1128,900819991636017215),(1130,9445872513899875303634),(1136,1116979028244332664),(1144,1040447525889581191),(1151,226505905651785),(1157,175926021685289),(1162,123323420671528301392281666),(1167,8707894637619850805385),(1169,15089828501747556081668),(1171,1711436585125765173),(1175,175925887426591),(1176,262473513798478917671705632772),(1177,12618036870511105556559),(1178,1139535514053419196),(1179,139105000063037),(1180,2892057),(1181,436900847075663880),(1182,1121500773102297238),(1183,1720444885033271358),(1184,981897982156013608),(1185,1540282755714834454),(1186,423386198426460182),(1187,1540300897656692758),(1188,9371909852130196578344),(1189,12618009843414641926169),(1190,1148536116574019785),(1191,3383639),(1192,3383607),(1193,71939609054679745840750600),(1194,4685968444013859700798),(1195,279253417023709206),(1196,14093884498192760234015),(1197,3416445),(1198,3121505),(1199,4612235516962065334364),(1200,8523301086194899755143),(1201,1013430326641557663),(1202,131401304367238),(1203,1013420430231478408),(1204,1720444884832018494),(1205,11807060221545627500604),(1206,1013431975908991133),(1207,51682885181459),(1208,1860056471401062422),(1209,12655038443398636167190),(1210,9335174024609922359383),(1211,3468379732013882744854),(1212,18791718937),(1213,1396149973036736534),(1214,391846156621488153),(1215,1153045213155156113),(1216,140202162249881),(1217,3383679),(1218,3137917),(1219,4686035995259021262879),(1220,1013428127551529110),(1221,169328347856925),(1222,169330361147421),(1223,1031448023216038024),(1224,140204713124076),(1225,1117002666804568105),(1226,3416349),(1227,2892061),(1228,1153060607929049303),(1229,3121473),(1230,1540282755446136851),(1231,3579091739248268337174),(1232,4686022494356415168604),(1233,1040445326866129032),(1234,833250051756556328),(1235,17114833145),(1236,1117018059967356969),(1237,1445715960773869616),(1238,1040455223679312073),(1239,391846156621488159),(1240,9408668240539762811030),(1241,9408668240540568117398),(1242,175926021627933),(1243,3579091739247999860806),(1244,1153045214363574432),(1245,8032705751221024315005589015511069),(1246,1697926886695092286),(1247,1040455773166575782),(1248,3514721),(1249,436899746759016496),(1250,176478126587984),(1251,2629941),(1252,1932097572764876880),(1253,1040449725517078678),(1254,115465033918161135642271766),(1255,138551887888505),(1256,14094541001),(1257,9408668240540769443990),(1258,999917328266420359),(1259,140204713017569),(1260,1720444884831944759),(1261,140754199945385),(1262,1013428127752904905),(1263,563016480049299507),(1264,140204712927420),(1265,1035953273654157408),(1266,270246217567690774),(1267,1860039978256883743),(1268,169328482099236),(1269,92369244815400),(1270,136349710483508),(1271,571987392601653286),(1272,3514653),(1273,905331839077220404),(1274,8043708265972699529240),(1275,226505905651792),(1276,262470492037476332793191841836),(1277,279253416688271382),(1278,968372886401384594),(1279,109413554995334),(1280,7933005284632488460420),(1281,3088693),(1282,2531449),(1283,66524144902180),(1284,1148557009911996597),(1285,855784545856987271),(1286,9445872479810987868322),(1287,833250047327371304),(1288,112713432350856),(1289,105015844151461),(1290,3416373),(1291,1013428127618302111),(1292,968389382095683719),(1293,125354527105048),(1294,1040457421293019305),(1295,8707894651362471116941),(1296,1445725306757038142),(1297,3137857),(1298,436900845800882217),(1299,109962437894184),(1300,140204713124024),(1301,1335320),(1302,3448953),(1303,8120664112),(1304,1720444883154198590),(1305,950360688727212182),(1306,1139532766213980314),(1307,2213847999418552500236),(1308,423386197419876377),(1309,118210789040275),(1310,8301967165713808564359),(1311,125354594041884),(1312,10478313637150787346444),(1313,15436677161),(1314,9150485859658302169097),(1315,3210012724991399206937),(1316,1720453),(1317,109961766314014),(1318,9445746393866841620625),(1319,3121461),(1320,1153061709319880926),(1321,4612235510911798231069),(1322,936859236566245509),(1323,563017031751532604),(1324,1391681012522254396),(1325,55529364168745),(1326,14020097521897922011165),(1327,125909249327237),(1328,123158724870185),(1329,139654890201312),(1330,169333179736117),(1331,176475643224114),(1332,21475328041),(1333,1585328098240086065),(1334,14899929238),(1335,1157563659545469103),(1336,3121463),(1337,14430027926),(1338,4612077861835095908377),(1339,138551887888425),(1340,1396185707164614694),(1341,1585320401323089951),(1342,571990141716283430),(1343,9150553435095270719608),(1344,572025878327312444),(1345,5152286701149998147341654684778638),(1346,1148544913740849359),(1347,32988906012689),(1348,125909249630372),(1349,1540278906014556182),(1350,2150175605558518084890695901233196),(1351,1035949974515990728),(1352,125354526449688),(1353,109961363660824),(1354,1605779),(1355,169330361204789),(1356,103374521194786397947920437),(1357,1144050653183565944),(1358,1153045213423935648),(1359,1148555359906676799),(1360,1135033015347019972),(1361,76171071311255214562287749),(1362,129672347174268019105546306),(1363,1878069772278267964),(1364,4612235510914550038588),(1365,4612235510914415722556),(1366,139654017376430),(1367,1387141674270367780),(1368,125354526711832),(1369,12618144956902162350131),(1370,9224371956382669463709),(1371,1139536614974398665),(1372,175930383720496),(1373,1139536614974398628),(1374,1396149973036736550),(1375,1071983720276615343),(1376,7047228260386444394588),(1377,628940642055360348704992313486),(1378,127008760733831),(1379,7932987261437885997188),(1380,981897982156111924),(1381,1396185707164639270),(1382,1139534965237235890),(1383,1711437685778513980),(1384,8523224525002509721750),(1385,140202900938930),(1386,4612172460519632535612),(1387,23689936956),(1388,436900847075967036),(1389,1711436586065633340),(1390,563017030140674077),(1391,1855538575371026473),(1392,34088887427122),(1393,193520556802121),(1394,1067478468093321348),(1395,125354794885148),(1396,1148555905367113890),(1397,563017030878871612),(1398,563017030878797872),(1399,270242367599198216),(1400,139651399532585),(1401,98967321387060),(1402,1396185707164639254),(1403,626469297182805269617078141080),(1404,3547417),(1405,572025878327296055),(1406,193520556818449),(1407,1787965337157812228),(1408,125908712833230),(1409,4503148070054836992469201363058833),(1410,1261030437330010129),(1411,8191322731717166416004),(1412,1026930678283837492),(1413,846777897297813668),(1414,77077544414110445611589794),(1415,14610298737421724516418),(1416,9482775003198496850098),(1417,125356406005812),(1418,65894242622850079749456006),(1419,9482747975546707083364),(1420,572010482547023901),(1421,18791604249),(1422,270245117116489736),(1423,15302459433),(1424,1067447680156934276),(1425,9408965508355497320607),(1426,2515281262251981717995589676318748),(1427,100066833014838),(1428,1013430327111630998),(1429,328796859336409105),(1430,436899746758729736),(1431,1139536614974136484),(1432,247727118509875222),(1433,572025878662783007),(1434,4612240021110173220910),(1435,15436677241),(1436,1013429776953188485),(1437,2629913),(1438,21542150166),(1439,34088081891350),(1440,92369446314012),(1441,1396146123605008409),(1442,15436677288),(1443,846828367532620926256339894294),(1444,3726571094802541387801),(1445,1139528365549494324),(1446,117661167321174),(1447,27649056790),(1448,4219238902654275056262650025615400),(1449,4685936917165053018153),(1450,109963377418294),(1451,1040445876621869191),(1452,6494006103054195196039),(1453,136354877866025),(1454,130857387729094),(1455,8449626694393858932872),(1456,4686035992508430155807),(1457,1720444885033213983),(1458,8120680496),(1459,1135017067729715261),(1460,572025877991653407),(1461,16711606441),(1462,77380661294708645384437919),(1463,6752319063033396625460),(1464,1720444885033345118),(1465,193520556679197),(1466,9187325324955051303045),(1467,125351036682264),(1468,14647012062339038109700),(1469,15053020599039849799746),(1470,138003139313814),(1471,1139531116677685405),(1472,1396149973036507155),(1473,136354743648297),(1474,16644866089),(1475,7379517332449589927959),(1476,77078171589914098054824056),(1477,123615875086324775648419849),(1478,9445872475962495828130),(1479,127007955943587),(1480,108313439338637),(1481,1148536116573946015),(1482,14093884489946423025695),(1483,9371954918370355814558),(1484,7674777890300112208007),(1485,9150589481488032718968),(1486,14094708658021262041135),(1487,1589840494832894014),(1488,67102393575606632236327047),(1489,6383334645262242160775),(1490,7932996253789706584092),(1491,11437553313092724842521),(1492,11437553330685045284889),(1493,13023973324872827199510),(1494,1711437685778587708),(1495,208915598762076),(1496,968389382095757447),(1497,968387732626989206),(1498,208915598639163),(1499,5030552625516973389041000359534712),(1500,9150553421901131186296),(1501,14094753694022032130095),(1502,1040453574143393993),(1503,23689633814),(1504,1013428127752904839),(1505,14020966716625669029933),(1506,8120377366),(1507,9298163434072474353694),(1508,210023767433310),(1509,210015244607582),(1510,1071983720075550921),(1511,14094897809210108289103),(1512,175930384293947),(1513,108312969494662),(1514,175930249535519),(1515,936859236566245521),(1516,9408965504507206557855),(1517,127008023060630),(1518,68009715161141307633746065),(1519,1720444884026351671),(1520,65894390187793823386845316),(1521,981902380337037398),(1522,269902968640626434001976442908),(1523,4686022485557973049373),(1524,968389382095954055),(1525,25703202876),(1526,34088887197718),(1527,21542150152),(1528,8228216240753963761694),(1529,572017632124321840),(1530,9335115446478148223133),(1531,175924880678941),(1532,1117019159478968361),(1533,127008492937417),(1534,1040449725382860936),(1535,4686035998008270356540),(1536,1441220604396478512),(1537,314468810091802611547632033836),(1538,169336803655733),(1539,175930249560109),(1540,1148557009912430780),(1541,9408965499558397796542),(1542,1585335794821480477),(1543,154487894032464),(1544,436900846270357512),(1545,8523395679381877997718),(1546,1013430327111729287),(1547,1035953269224316958),(1548,572025878662799389),(1549,1720444883556851799),(1550,37782510801553677655187481),(1551,553976843054014486),(1552,9335083949870005256360),(1553,9482774998799712067750),(1554,126459138850857),(1555,112713431916677),(1556,968389382498754719),(1557,8043721778971679006760),(1558,8265145758252990070920),(1559,936859236700397703),(1560,15436906723),(1561,8523413684433464918150),(1562,114362699792517),(1563,4685909891718528237593),(1564,131407076245695),(1565,981897982155882520),(1566,1013429776953188487),(1567,1720444885033402462),(1568,53198639737299335484866695),(1569,572017632124207135),(1570,572017632325533727),(1571,125358687567913),(1572,8412530502476195242009),(1573,7895918079571503816727),(1574,139654017458350),(1575,175930249445421),(1576,1585320401255981085),(1577,1067478469435760772),(1578,8375677594009993519254),(1579,828755251309903921),(1580,1585320400517718047),(1581,140202431144134),(1582,1121527164602957950),(1583,1148554810150936802),(1584,1711436586065690677),(1585,1148557009912447198),(1586,9445746389468392448153),(1587,139104932864184),(1588,140204444491960),(1589,9297915671219567656989),(1590,15839568035),(1591,15302197369),(1592,7342560826347343609896),(1593,63778253305456582278062212),(1594,8486470663288422318214),(1595,828749752879423623),(1596,1720444883556876350),(1597,7932928701997742358663),(1598,37782510954696409709248534),(1599,1121527164602957921),(1600,1585320400987488287),(1601,129757876101284),(1602,129757876101316),(1603,136352864600105),(1604,99517077700648),(1605,1040457421293019271),(1606,131407076384942),(1607,9408843898517549547550),(1608,1121527164602982497),(1609,1720444882952806479),(1610,1819630178432172085),(1611,10810269458237556883522),(1612,1761476),(1613,15369650377),(1614,118210789040263),(1615,563003285842878486),(1616,1711543788650594349),(1617,12617964804669589348377),(1618,1040457422433755271),(1619,15237433991081979469849),(1620,554009278781251606),(1621,544969643463712790),(1622,1126026915805282482),(1623,9445872513896787853474),(1624,102266998014131),(1625,14899929286),(1626,1135033015347060932),(1627,125356539977782),(1628,792313664997628419433094897693),(1629,1040457421494231175),(1630,15235391689),(1631,16040902799),(1632,936859236700594329),(1633,122060220809351),(1635,140754468610253),(1636,9150409306713458139256),(1637,1148544913740783817),(1638,14906410421715883900957),(1639,21475344401),(1640,122060220211335),(1641,563017030140936221),(1643,15369576611),(1644,6490633543660572011995913402097710),(1645,1720444884026613847),(1646,1040449724913057928),(1647,25300246536),(1648,3407993),(1649,14647165178680061501444),(1651,279256165937201174),(1652,127008962584740),(1653,591805162583386717836973244550),(1654,129757741654180),(1655,7140200494150643926110192521371677),(1656,391858252256043033),(1657,1761413),(1658,118211594543254),(1659,1040457421494231193),(1660,1148557009912316094),(1661,4612140935322240884789),(1662,761198506106298407),(1663,1031438677367636104),(1664,9371770235597569949822),(1665,9334863232799689334808),(1666,1040449725181534344),(1667,1040457422434017446),(1668,1720444885033271351),(1669,1540281106178498585),(1670,127008023060575),(1672,17114800353),(1673,130307430326444),(1674,175925551824927),(1675,14899929223),(1676,1139536614974202029),(1677,125908242997412),(1678,118211594215559),(1679,1067465825119142024),(1680,1071983720276877513),(1681,139651399532665),(1682,71637304344289428509073540),(1683,8523413693230765883526),(1685,8523395679382683246727),(1686,1400689311288770615),(1687,15301369897),(1688,9372022460269601341576),(1689,127008962281581),(1690,1153061707440185501),(1691,14430085321),(1692,126454038732824),(1693,14093884498192760496183),(1694,169328817659957),(1695,15369691337),(1696,887298197302591620),(1697,138003609215111),(1698,9372081032905092743328),(1699,14093884498193632993367),(1700,175930249560093),(1701,1013428127148531847),(1702,1040457421494362293),(1703,66522131382280),(1705,127008962543780),(1706,125909249695949),(1707,1013423729102028959),(1708,1441221703773904944),(1709,8449626722434090123464),(1712,15906668685),(1714,436896997979709465),(1715,125355601100824),(1716,193528073035870),(1717,860289795288826018),(1720,193520556818509),(1721,110514207260805),(1722,572010483016966175),(1723,7895945109968381460552),(1724,1071983720276615337),(1726,178283314408939000453610389508),(1727,14093884489946423287870),(1728,1008926177124515936),(1729,262474421489161483201370275844),(1730,1035911483957256216),(1731,122060220588179),(1734,114859317201752446468849724),(1737,1040455773166289031),(1738,1040455773166313607),(1739,119687567288493311217205314),(1740,75262384554053699334561942),(1742,11437373172956055117849),(1743,123323420585954960468557890),(1744,945862964699494161091715145790),(1745,963883583378350217),(1747,130857387704455),(1749,828750302635253896),(1750,1720444885033345086),(1751,262474118076930293647676858374),(1752,37782953658532082238308398),(1753,1819524075560099884),(1754,12618969115633971027999),(1756,1585320401457348681),(1759,115465033918169381509677135),(1764,1842030525804879918),(1765,571990141716308016),(1766,936859236700463249),(1767,208915598770235),(1770,1711437685778645052),(1771,4685968444013389733913),(1773,169331569106989),(1774,1040455772025577607),(1775,59847953106111429574983815),(1776,262463237929012188374643032068),(1780,1819512527802261548),(1781,981897982156128310),(1782,1135026966690889852),(1783,9371959419221405409406),(1784,1035947774888738918),(1786,1148522919883980959),(1787,1711436585126035509),(1788,1387176309222187044),(1789,1819512527668027438),(1790,756690507694317608),(1791,114859316620739711664037924),(1792,1153061707239112815),(1793,153937466613785),(1795,1031427681043259561),(1796,860288145685758111),(1797,15369781381),(1798,9445872513896116764834),(1799,8744680039376146169992),(1803,10847144917140509089798),(1804,8523251547150365376681),(1805,810730955048255540),(1806,1720444884831682607),(1809,115464222261428490498195516),(1810,1000371018179327176932072439861),(1812,9150409306713055330424),(1813,1144041314113142950),(1814,1139536614974136489),(1815,9150301217023463555192),(1816,9150598490336890331256),(1817,153937466810393),(1818,9150598493085333971064),(1819,9408956492908697215096),(1820,9445872502350774812829),(1821,8523413676736011075719),(1823,9298190461722317652132),(1826,127008760971375),(1828,463924093772226582),(1830,21475344431),(1833,9408956494009484279928),(1835,127006881923183),(1836,77077839584549018143350918),(1837,631424986385772032009985843350),(1838,1062975419631083653),(1841,20736843798),(1842,40136201150481),(1845,77078356169914583492591688),(1848,127004733988935),(1852,21475328045),(1853,572008833883799605),(1855,1720444883556818975),(1858,9408843892471176093750),(1859,9445872513895646904477),(1860,963883583378350223),(1861,72241841050081336164081814),(1863,1153061709319626942),(1864,1076487319904108719),(1866,238048294379556),(1868,136354743648329),(1870,1040455772025315463),(1871,13423149177),(1873,125359358943328),(1874,9335092958718527439016),(1875,92369178271768),(1876,98967321780276),(1879,1040457420286337199),(1880,1071983718800367782),(1881,1153060609606852813),(1882,41210489939766279169011299252318642296),(1883,981897982156275784),(1885,15436906617),(1886,1040457421494280327),(1887,572008833749540902),(1889,810742502202318983),(1890,139104060399804),(1892,549700692145365843807275499662),(1893,66526292205593),(1895,1400689310013571134),(1899,3579091732649990234137),(1900,2150158270771006118239079124811820),(1901,1153060609606844625),(1903,436900845800726553),(1906,1148544913941913775),(1907,436900846270644272),(1909,1013428127618293917),(1910,1013431975439179921),(1912,1121498023382663192),(1913,153936527040529),(1914,1121520012474957848),(1915,4685936913316292501535),(1916,1130507972356915350),(1917,1148554809681158351),(1918,633900261816902501809832304760),(1919,11843201538727361036295),(1920,9335174007567760212040),(1921,224857241894961),(1925,1153045214363123871),(1927,1022421581367271574),(1929,77075773283475643096572054),(1932,124809201172684),(1934,125354795540508),(1935,77077544220451813343961250),(1936,77077544224957611994587298),(1938,126455917781044),(1945,238718270457454614)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2735175 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x572662c68d1a69 0x14840aec493187a 0x1a342ad88570ac2 0x3356037876a8a43) (w 0xdac32a899b14d1 0x28544ad8dfe9337 0x124424b850a99cb 0x34a62c7891a9a1f)) (q (w 0x3662666c3c11999 0x153a680c8611a02 0x28c0624d3589de 0x357617e88969aa3) (w 0x35766ae862d1255 0x81c1ea863d1935 0x169c43e4207805e 0x358e1ea8aa09abf))) (q (q (w 0x1aae17482070d55 0x35b6065846d0181 0x33965718ce50ead 0x1b6a6b7c5330775) (w 0xaf46004d7b86ca 0x220c1678d7a9b13 0x16b44954883915e 0x163c4884d7b8d56)) (q (w 0x141423d80dc9b17 0x363e2cc88e681bb 0x1604027849708e5 0x15940b282551a4e) (w 0x241420585991236 0x23dc0d58473896e 0x239c50b80c90ab2 0x23da0d5c905131e)))) (q (q (q (w 0x56439d8473182a 0x12a425a81b101aa 0x24140e188611a1e 0x2e4454a873a8363) (w 0x32406581ab0146 0x8244c788e70362 0x139a0d5c9050386 0x18c439d84a902f2)) (q (w 0x2b6c05185511a1e 0x9fc48880c10196 0x1efc0e181ab03ee 0xdfc38e87930e6a) (w 0x2abc36d8a150d62 0x8f411d88af059e 0xba40f28327046a 0x2414347892d06ca))) (q (q (w 0x1e4c6fb41ab8c4e 0x6aa13fc5c90363 0x34a20d5c62d005e 0x1b6e47b84738046) (w 0x167a239c2e908e5 0x1be44038a6d09fe 0x1cec1c080ed0262 0x246c5b58567115e)) (q (w 0x270446989250b1e 0x23dc15c82b50e0e 0x1cd43df802f08e6 0x285438e83b90766) (w 0x189c0d585430d26 0x24ac6ae86ab1af6 0x239c77987be88e7 0x82439d8bb11746))))) (q (q (q (q (w 0x1b6c253802f01da 0x1a4c2398363100e 0x150c3f2862705d2 0x24ac3558d7b0356) (w 0x1c1c3658d5d1222 0x11ce5b588ae8357 0x159e09881370e75 0x6ac0f289e908e5)) (q (w 0x6ae4958d5d0d56 0x1f940808e63155d 0x1c1c3658e3288e7 0x2c0236dc7e5155e) (w 0x129c53685390a66 0x11cc36d88f711a7 0x34044578d7b03ca 0x1aac0d581fd03ee))) (q (q (w 0x83a239c92b1aba 0x29b45bf84b50a72 0x3cca2b3c4a70ace 0x23dc08982cf03ca) (w 0x7dc68088af0ace 0xd8c496880703fa 0x24ac0d5847306ca 0x35746bd87e50d56)) (q (w 0x2dac51c88ae8357 0x1a3c48287e50a12 0x159e69f8d8a88e7 0x94c2fd46db9b1e) (w 0x162c1048475131f 0x1b6c48d840302ca 0x3b439d8d171a3a 0x11cc47b84a7005e)))) (q (q (q (w 0x1aac495862705d2 0x2442104c8271af6 0x2dac44144738b4a 0x824496882703ca) (w 0x25aa104c6ab1256 0xbcc50a871d16d6 0x82440381e506c6 0x24ac6ae86ab0356)) (q (w 0x8261b282f28357 0x1aae2c28475098d 0x220e23884750999 0x25ae0d58d3f1a45) (w 0x1c0a50bce9d1865 0x22dc0d5470387fe 0x9b4517496b92d6 0xb3c26d427184e2))) (q (q (w 0x2e8e0fd88b69473 0x23dc01d85c91259 0xbe2680c1ab12d6 0x24442e381ab0462) (w 0x82444b42f99a02 0x244417c887d03f6 0x1e0435881e51a02 0x23dc01d892d0c4a)) (q (w 0x201a104c1ab12d6 0xbe61b5889701f6 0x183c104865118c2 0x24b4312877912b6) (w 0x6ac4b588f70076 0x82426d82f88413 0x23dc01d892d03ca 0x6ac51781ab12d6)))))) (q (q (q (q (q (w 0xbe415e887c85f3 0x82426d88971746 0x23dc01d892d03ca 0x201a0d5c1ab12d6) (w 0x147c1dd420981e2 0x25ae299820e85f3 0x2e8e134826705e5 0x2c62b280b116b9)) (q (w 0xe2c680c2cf15c1 0x243a691c36b1a1f 0x166c48c4d5d8b1e 0x2e4422a85789af7) (w 0x141c5ff45798136 0x2ffe098880e9723 0x36461fc8023110d 0x13fc2878bff14d9))) (q (q (w 0x225c43f838b12aa 0x36544d38b6b0eba 0x1c0401185e1110e 0x224c4468c910aca) (w 0x16bc2cc888b10c6 0x2ffe24385a50b66 0x2f865f083f3001d 0x26942d38ea51115)) (q (w 0x224c011862d0b5a 0x25543048bf29b33 0x2214674888c9b37 0x169c2d9859b1116) (w 0x17841c58bf29b4b 0x308c2c582bf112e 0x189c04282390f52 0xfe4316832710fe)))) (q (q (q (w 0x22643d78c4c9b53 0x3540ee804d0b16 0x10742348ac918b6 0x22345ed83f91b52) (w 0xf541e7888b0b1e 0x2c1a6dbc4ff1932 0x36ee68b8a6d01aa 0xa046424dbd905e)) (q (w 0x222c446820507aa 0x218c2d3859b1b4a 0x218a6dbcdbd1b6e 0x8326dec88d0b36) (w 0x189c347862d01e2 0x232460f8aea841b 0x4843ae4c1f8b92 0x163c4464dc18256))) (q (q (w 0x37162f7858a9b87 0x22526e3cbab0a95 0x164c4464dd1934e 0x25c4188887e8b27) (w 0xedc2f0871b0b16 0x4041c8850f188a 0x14cc5f084ca8623 0x374e2538d3714da)) (q (w 0x8c4438dd98272 0x2214199882f1b7a 0xc445ed4de3912a 0x13846c888871112) (w 0x374444b88950046 0x166c4464311910a 0x378c40783111bcb 0x22126f1c863057a))))) (q (q (q (q (w 0x366644a86231b32 0x221c0aac15517b5 0x22146f18dbd1b32 0x29243ae4d998c5a) (w 0x20bc6e98bb10262 0xa041214dbd894e 0x10dc76282230bba 0x11a41eb854101aa)) (q (w 0x36a420e82af0836 0x36445fd8bdb0622 0x20bc2b4858f111a 0x1c6c1d983531a6e) (w 0x203c085850f12e2 0x2dac43f838b1b7a 0x1f2c3168dd1112e 0x225427088890b5a))) (q (q (w 0x106a188c8851b32 0x222c1ea84e317c2 0x333c3d48311010a 0x42c28789710e36) (w 0x1f2c1c58dbd101e 0x34dc27085ad1112 0x374444b8895105e 0x22146cc8b6b10fe)) (q (w 0x15064b8871a8623 0x2c4a6c8c4e11129 0x21a46eb87cb0812 0x25d44468d911112) (w 0x2dac43f8311110e 0x225c44a88851b32 0x102657983119ba2 0xc4444a814717fd)))) (q (q (q (w 0x2c1a188c5ad0f96 0x21a63c181370262 0x3fa188c3110811 0xe2c43f44098012) (w 0x49c09c833292eb 0xc4427088889627 0x27745644311912a 0x22144d684a713a2)) (q (w 0x15dc2288aa29593 0x303a551c1fd0aea 0x6ca582cb050916 0x141c2e6417182e2) (w 0x161c02882368b9b 0x137c31042378b0a 0x137e06a80d90992 0x303e2b28bff894e))) (q (q (w 0x153a42fc85f0c49 0x337c3124d91977e 0x366669f86ec99bf 0x22ca6d4c0f51b81) (w 0x292470d4d999b32 0x1c0c58082f9182a 0x37042654b01894e 0x36f63ae80ff0806)) (q (w 0x101e62d8733080d 0x1cce030805b15fd 0x44c40783a710fd 0xe2c3354dc1821a) (w 0x374e49989f89ba3 0x222a6f1c5b31349 0x16642c788851936 0x36644494de78952))))))) (q (q (q (q (q (q (w 0x129c6d484ca9be7 0x189465489bc9bff 0x19ba4dec3990216 0x1d72654c50f0722) (w 0x36645a54e058262 0x2d2e32683111126 0x3a42708c50f0a99 0x17de2fb85fb07f2)) (q (w 0x26f203ec07d18e5 0x10ac5cb49bd8a1e 0x31ce035876a972f 0x26a009c1bb0025) (w 0x366444342838506 0x25561cc89549c27 0xc6270ac4030995 0x286270dc2e30266))) (q (q (w 0x25c45a74a19894e 0x4043e58be910fe 0x221466184ff1432 0x28444284e1f894e) (w 0x10c6618e1f112e 0x129c44283fb1432 0x286644283fb1bfe 0x36f41e3888d0b32)) (q (w 0x20bc07a80f101d2 0x36a62538da90996 0x2c0444585a51591 0x199c32686270d26) (w 0x36dc4424ac98622 0x2b24446859919e6 0x210607c88409593 0x1022580c1371c09)))) (q (q (q (w 0xc427344098022 0x2b246f94031896a 0x140e28189ba9593 0x210233fc6450cfd) (w 0x11844fc49bb9432 0x68c5a1854d052a 0x2be436f89510ebe 0x52c1b483590d86)) (q (w 0x224c18884e917da 0x13fc44788811b32 0x149c44488510876 0xe246d487cb0216) (w 0x225c29d880f10fe 0x13cc44a42959592 0x22244dd8b4b0fda 0x118656488970a4e))) (q (q (w 0x164a33cc6790635 0xf6c563888b1c2a 0x20bc52484b51082 0x11842538851052a) (w 0x149c44484f30fda 0x22a214acac9112e 0xa5623082950622 0x1a0c65782ab14a1)) (q (w 0x29246dd44618c7e 0x20bc14a8593894e 0x1b7e23d8c58852b 0x32442b280df1621) (w 0x33cc445888d0eba 0x129c31385a50b32 0x34444448ac9112e 0x225c4498d1714da))))) (q (q (q (q (w 0x7523f6c8851592 0xaac2fd49bb8c66 0xf5c5638bda94a3 0x2d0e2b28e2c958f) (w 0x2d2e43d83310fc5 0x8f42c484131aa5 0x1bd2657c5650472 0x194c28b8db3088a)) (q (w 0x336c61f866b0ca2 0x1bfc35889830f26 0x141c22d4d998c66 0xd1413b8d6a88b7) (w 0xd16257813c84ef 0x281e0a88021140d 0x302a66ac49519a9 0x3782605c40508de))) (q (q (w 0x1a8a084c1030212 0x13e2351c38d0706 0x377227cc4fd0846 0xaac18e44fd87fa) (w 0x2e3a112c225157e 0x297c1e242ab99ae 0xf1c1018abf8aee 0x15942c385850452)) (q (w 0x1ca5c7c2ab01de 0x15da101cabf0406 0xe9431081ff0966 0x89418e8aad0cf6) (w 0x80c1148589009e 0xaac07782db0aca 0x3bc10141ff971e 0x3772112c00d0aca)))) (q (q (q (w 0x7fc11282ab8806 0x12b456641ff8aca 0x192c21985fa844b 0xad415c8250957f) (w 0x146e28d8bf2959b 0x2b4e2f78ad30029 0x29e05384910189 0x98a5c7c20f0ae5)) (q (w 0x3a7c2f342c5858a 0x35ae2eb8b8e8bcf 0xb142b28073002a 0x13c114800d1dca) (w 0x34946a942c580e6 0x34962b2820f171e 0x115622a84531909 0x36de556825d0c95))) (q (q (w 0x1c7433586010761 0x18cc37f8a151306 0x1c8c7114dbd86ca 0x31843bb89830f02) (w 0x1de44ad83650c66 0x284e1708a129bbb 0x21c568831b048e 0x852568c4e5064a)) (q (w 0x3a4039421581de 0x37ce52a82049bc3 0x37fe07480f500e5 0x38161e383c50835) (w 0x27e2568c22115a1 0xecc32a828f087e 0x10fe6508bb50772 0x14fe215842f0a7d)))))) (q (q (q (q (q (w 0x328602f871515fd 0x387e30a86471619 0x385e1828e17060d 0x852420c0fb1081) (w 0x70c5ee421581ee 0x30562568c1497bb 0x2c0a355c3ff0d55 0x159412a4b038376)) (q (w 0x3761f380dc84ab 0x1642710cef50fc1 0x10f459245918226 0x10fe5d7843e887b) (w 0x22ca592c3d1083d 0x2b44110889b03f2 0x165c48c41f9810e 0x231e2db88c6975f))) (q (q (w 0xe92711c5c71ba9 0x16ec2144e27801a 0x41c089892305b2 0x16f41278c610222) (w 0x93e49184290b6e 0xb6647c859511f5 0x194a2ddc50f12a9 0x216a4aac63509a6)) (q (w 0x10525b1cb631446 0x31fc1fa85f3189a 0x39062d687da9c7b 0x1c2a2b6c5c90ad9) (w 0xdc4176470b8c66 0x48409587529c87 0x392e2d088d89c8f 0x3ada66ac09519a9)))) (q (q (q (w 0x236a727c491092e 0x20044424e518b1e 0x397e2938cc29cab 0x2fae1c58beb1ba1) (w 0x1bca730c58f1145 0x138448b4e638e66 0x96a733c8ed0076 0x164c2928df1198e)) (q (w 0x1a3c4cc884f1932 0x34fc59b425b9cce 0x245c733884f9d76 0xd94517425b84b6) (w 0x37c61bb86629333 0x21ea28dc3910a35 0x14a42c94e678076 0x23d429488249cd3))) (q (q (w 0x30a736cba9174e 0xbb43de87710392 0x23940a4805500ca 0x12d44e884530896) (w 0x1b840d1809d094e 0x1c440858a150d96 0x39b44128ded0e1a 0x13fc294851f0a4a)) (q (w 0x166448c4065859e 0x19442e8592813b 0x24b45a5832d112a 0x18b419388ad1a22) (w 0xafc55c406590f6 0x23d47198b4a8347 0x18b419388ad00ca 0x2ea438886cb10f6))))) (q (q (q (q (w 0x19447a832d112a 0x18b45a58327115a 0x3444496406590f6 0x382c692406580ca) (w 0x16cc03244538aca 0xc0a386c8e50dc3 0x1ef6316830381e2 0x243a44ac5430c4e)) (q (w 0xbf46748e6d8b4e 0x19411883010666 0x35ec37088e5112a 0x168447246e180ca) (w 0x1b86370862c8b43 0x35ea44ac5a700c9 0x285417981e519d2 0x39be3b88a690e3a))) (q (q (w 0x39bc25a80f90c79 0xba4032823107aa 0x19644a890f0e1a 0x22b403286c10621) (w 0x12a464d40658dc2 0x2be43af845a8dc3 0x1014619470d8d86 0x4561098114912b)) (q (w 0x84e32285350d05 0x2242737c59911c9 0x383c2b94e7393fe 0x365c2cf4e0f87a2) (w 0x39de16d83189ceb 0x1d0249dc0671275 0x24ec50c88411192 0x52c5c581508e83)))) (q (q (q (w 0x10a45bd8d349277 0x245648a85050a02 0xe7a5c5cac9112d 0x36cc70e4d35857e) (w 0x260c4ad842706e6 0x10a40be871b0e3a 0x13d41b586330dea 0x81c6d2437389da)) (q (w 0x36964498b6b10c6 0x221a617c3fd185d 0x141c3c64ac99592 0x51c11886729cfb) (w 0xd6416a8ce69d03 0x44c15a8b3e85ab 0x2cf60898b3c86b3 0x301c37c8bbf1229))) (q (q (w 0x21fc1ac811305aa 0x2cf444788810622 0x44c77f4b3d90fe 0xc1401f8a8a9d07) (w 0x1b0c4a8894f0612 0x225a746c1131c66 0x15ec4b483e90a42 0x1bcc0e486eb042e)) (q (w 0xad446484bf0f52 0xecc3078611057e 0xc241828c07076e 0x25444a789830e42) (w 0xb5444786c30d96 0x2a2c18242178622 0x52a184c951129e 0x2cf44448e8d042e)))))))) (q (q (q (q (q (q (q (w 0x85e43f81131d02 0x218c2d98da51109 0x1f2c10b862316d6 0x25d444b420d841a) (w 0xfa66888b6b042f 0x188c6d28d11042d 0xfa61f4820c842f 0xfa457982171109)) (q (w 0x1a345c5420d841a 0x83610688870c4e 0xc4450c8841183d 0x85e08583890816) (w 0xf4a1f4cd3f1116 0x14ec53143d380fe 0x370a290c4cd097f 0x1486580852107f2))) (q (q (w 0x1f2c1f4880f07a6 0x834188864d0b5a 0x14821f4cd3f1116 0x148610683110c9a) (w 0xfec0ee84af0969 0x21c10b87ca8dd7 0x148440786eb1422 0xfa42258d3f1116)) (q (w 0x1fc6828dc2842f 0x85e69f888b042e 0xfe45f08de71119 0x1a4a1f4c217105e) (w 0x186c31384c710a2 0x112e10683110c9a 0xfa603f83e91ae5 0x1aac26388510ec9)))) (q (q (q (w 0x112c6ca81dd095e 0x85c1f48dc307f2 0x21fa10bcd3f1116 0x188c3f6821716d6) (w 0x203c085814a842f 0x260c68488970a76 0x15243af875515f2 0xcc43e5821709fe)) (q (w 0x222414a83110c5a 0x85e5b5887f041a 0x22246d487410f95 0x218c14a8311041a) (w 0x222a14ac4ff042e 0x85c43185a71a7e 0xa5431187ec842f 0x81c68d4217842e))) (q (q (w 0x169c4458207896a 0x38cc44342958462 0xae462743e9842e 0x1c843af89150df2) (w 0xe1c1f486cb15f2 0x2dac43f8b3d0702 0x112e089883487d3 0x77c57184ef0de9)) (q (w 0x327c225871f0eb2 0x21fc59e811301ba 0xc44440888f0f0e 0x85c443820d1112) (w 0x169c4f9829483bf 0x218a0efc1df110a 0x220444781df07d2 0x222410b88870622))))) (q (q (q (q (w 0x270422d41df841a 0x15ba106c71b0e42 0x13cc4e1421786d6 0x188c6f1429586d6) (w 0x27ca1f4c1df0f96 0x77c3e589a50b4e 0x11346f9444b8c46 0x354c6428aa10502)) (q (w 0x19342b2844b08b7 0x169c44583310622 0x188c0ef87cb134a 0x26941f488851bca) (w 0x18b431181df0f96 0x1d5c3068aa683bf 0xfa61c583b28623 0xef2225cc0b1865))) (q (q (w 0x77c45443bd83ea 0x2744017863c8a43 0x159467483d51542 0x15be43185a71116) (w 0x13f46db878b0eb9 0x35e43808a1d0dc2 0x22142b788b30aca 0x77c44980230a42)) (q (w 0x15be44b8ac9028e 0x1bae0ef8ea91125 0x7e458447418462 0x77c4498b6f03fa) (w 0x20bc2b787cb09ca 0x1bb20fcc74110c6 0x1d0443181f915a2 0x224c417856f0f96)))) (q (q (q (w 0x7dc27241f983be 0x77c459889289cb 0x7dc71d875c8adf 0xb8c2b78b431546) (w 0x20bc18c82590c3a 0x80212cc22103f2 0x9ec48f80890056 0x1394120822d0586)) (q (w 0x28740278f2103ee 0x964584802b8442 0x77c449882f03f2 0x2d9402a8c568113) (w 0xb8c70c837f1a9e 0xef45b7875d0f96 0xac04486131e42 0x224c41782590202))) (q (q (w 0xae11081f903be 0x224c4438dc11789 0xfe433e408983be 0xb8c06a831d0112) (w 0x283c3e5822103f2 0xae11883010056 0x77c4498cbb1165 0x9ec72e88b28113)) (q (w 0x1d740fa807f0486 0x224c110802b0112 0x384656402b83be 0x387c65d87010eba) (w 0xe941108f1f063a 0x22cc0fc882f0056 0x224a015c1df1126 0xae01581df0dda)))))) (q (q (q (q (q (w 0x2261318ae90d51 0x1a5a015c02b0dd5 0x10fc2a740e18c7e 0x7e6279836b03eb) (w 0x77c449802b1e49 0x80667b88b28057 0x1e0457c8e330f95 0x224c015887f0c4a)) (q (w 0x804375402b83be 0x221401581df1126 0x77c4498f250a42 0xae0ef88931c26) (w 0x2f120efc2871641 0x43c0a642018216 0x8b6297896c829b 0x2f8212cc4330cfd))) (q (q (w 0x11a41a542878872 0x324060844f0936 0x117a1a5c0a300d6 0xe546b8854d04d2) (w 0x216c65482911462 0x1dfc39189831382 0xe445b287810eee 0x11342338be28523)) (q (w 0xef62d188ea872b 0x10e660a8bc10029 0x1caa227c3891a01 0x212222fc0ed026a) (w 0x2122272c2a30a7a 0x2122290c5230a5a 0x228a2b7c5390a66 0x244447c88eb0ed2)))) (q (q (q (w 0x14842b7810108be 0x6ec0d981ad09ca 0x3ec015818f012a 0x244076872b0146) (w 0x23e461b88ea8367 0x23e222fc5210ade 0x4dc4758c370ab2 0xabc05f845f035e)) (q (w 0x1f640c780950376 0x3b439580a301e2 0x228c6fa89110122 0x24c42581b31c12) (w 0x21241f184e2817f 0x1d9c47c84910932 0x1c4438987450f3e 0x10c4bd88eb0326))) (q (q (w 0x6ec0d78101026e 0x3c43ec818f012a 0x1cac05180fb0056 0x24441bf809101da) (w 0x6cc70488a31bea 0x24605f80931096 0x15bc47c829911d5 0x228c48880910a42)) (q (w 0xac0d98e091bea 0x212c07880fb0fb2 0x31ba048c0950126 0x27e205fcebb15a2) (w 0x24fc33584651c3a 0x6be15a89f8831f 0x2b8a0d9c4691091 0x14dc5c4445f95ae))))) (q (q (q (q (w 0xfe4563841a88cb 0x148670a807289cb 0x3852309ccf31bc1 0x474039466b8256) (w 0x19fe07680728cfb 0xbc1e146a981f2 0x236a1e1c3d51512 0x7944f446eb8b2a)) (q (w 0x1cae2918ab48ddb 0x1ca3a0c13114d9 0x27543a0875981f2 0x1d7629883ba8e83) (w 0x277a3b3c0fd0055 0x1e1e721837109e6 0x1ca3d4c2e300e5 0x3405f47cb97d2))) (q (q (w 0x18945018786817f 0x4ec09980728f0f 0x203e08f80728fdb 0x20be02280430635) (w 0x4cc51d82f917c1 0x20d63198a568267 0x23a2420c03b11d9 0xec475484b8076)) (q (w 0x17a627785e890a3 0x154424c85930809 0x70c05380cb0eca 0x1e4c39187350f56) (w 0x318440882230472 0x1a4c319884d04aa 0x94c3138833115e 0x15d413d85c703b2)))) (q (q (q (w 0x38b4456836503ee 0x18b4196802b0aca 0x12a46588cac814f 0x3bec62f86711bd6) (w 0x354c2ba8451014e 0x189c2b2825703ee 0x38fc6a940a78c5a 0x64c3d548638aca)) (q (w 0x101473284090096 0x113420f8593113a 0xd9441985710bbe 0x139a025c02b115a) (w 0x12c5c784a9069e 0x8d411e823b02ca 0x2c3462f867510c6 0x15944d38efb1c3e))) (q (q (w 0x3bc419886271066 0x12e053862d065a 0x164c2138d99113d 0x32b43588a6f0f26) (w 0x142548cb105e6 0x17840f288a71066 0x15942c38aad04ba 0xd94313823502ca)) (q (w 0x18cc316832d0056 0x64e02588af115a 0x171c6308a4f05e5 0xd943198193171e) (w 0x22bc196802b115a 0x59423881e50096 0x159431682350b0e 0x3b457b8b8e8097))))))) (q (q (q (q (q (q (w 0x227c6ca8073181e 0x161c238804b0046 0xcc42b2823502ca 0x12e380862d065a) (w 0x129c03980d90c41 0x195c011889f1b2a 0x1c04025857510c6 0xcb419886270aca)) (q (w 0x218a025c0a70c5a 0x10bc22940a7840a 0x64e01985df0856 0x112a11dcd6b1bd5) (w 0x2c441ea82e70022 0x8ec21784a91542 0x19dc338856504ae 0x189c3498efb0326))) (q (q (w 0x22842b28c7f0096 0x8ee18183328327 0x18b431381930a86 0x353431641938096) (w 0x22740258b268607 0x38520c9c1930606 0x34921a7c403142e 0x1cfc6078deb01de)) (q (w 0x12c253834f0d56 0x64c2b28e0b0aca 0x38f42718dea8327 0x269c2b283d5156e) (w 0x189c0c9868f1142 0x12e02588650cb2 0xee20c9c04f0369 0x2acc175444b9356)))) (q (q (q (w 0x1e7c3cd86b10e86 0xaac5a644539a8e 0x382a2b8c56509fa 0x1cfe03986598aca) (w 0x19c45b5878b0ae2 0x189c349856518fe 0xa8c3fa45718a86 0x28544a58e43102e)) (q (w 0x16cc38d871d129e 0x1faa419c36514d2 0x2b8c40684f30546 0x1c1c4a789c11296) (w 0x20cc43582ed0dfe 0xb1418e82cd06ca 0x13f4645804f07ca 0x19643c580730452))) (q (q (w 0x7fc0158b6b0ae2 0x159463f86710cee 0x150c31386931df6 0x159427e8a76858b) (w 0x1e2c39f457190f6 0xb142b8873f8aca 0x159463f867116d6 0xb162a186270d26)) (q (w 0x159463f86710e7d 0x15c62a186270d26 0x1f242b884fd1525 0x15945b5811b058a) (w 0x15c62ef8032858b 0x2d32044cee50111 0x2dac610483396d6 0x1e2c705807290ff))))) (q (q (q (q (w 0x17ec12980330cae 0x189c15584a70d56 0x22062b281ff16d6 0x7fc16280231065) (w 0x20cc4d388809067 0x31fc0ff811b10fe 0xb1602582c50aca 0x2f4c17184af1959)) (q (w 0x1a4a257c5650556 0x13f4313873f0ce2 0xa0444848338aca 0x21fe0ff8c851aa6) (w 0x220643f83e10fd9 0x221611282f90d25 0x83a1efc3df001d 0x189c316830d110a))) (q (q (w 0x317c2c3888110fe 0xc362b2858507fe 0x94c5be86711559 0x15942ba8033095e) (w 0x206a257c62703fe 0x241427f88859886 0x36043ae83bb1ade 0x2ab2443c86f057a)) (q (w 0x34442b8876504a6 0x12bc22888870d1e 0xc342f086271106 0x7fc2b2887f1102) (w 0xd22186c04b058a 0xd26576871d0c1e 0x12be1b282bd14d2 0x2ab455f8c8b0e7d)))) (q (q (q (w 0x15c4440c25304ae 0x189c0ff85650d1e 0x23a401186929107 0x220e2288882910f) (w 0x1a3c44188810065 0x46c3138565110e 0x183c630403383fe 0x21bc4198a609103)) (q (w 0x189c01989a70d1a 0x8c34788e88067 0x95c325873e9067 0x101421584330ae2) (w 0x21fc1ea81ff0aca 0x161c2c28c5f0452 0x189c419887f0066 0xce0ff85650236))) (q (q (w 0x192e65682570c95 0xca39fc0651205 0xce02582c5061a 0xca162ca4f18c1) (w 0x235a019c04b16d6 0xcc65b404b8b4a 0x2143d5430d96d6 0x21fe23c848b083a)) (q (w 0x162c40885e11951 0x20240ee82231762 0x129c36189831492 0x263c689488387f2) (w 0xd4c1118ec50b16 0x20444048d7503ba 0xf5c2348deb0a66 0x52402a8cdd083a)))))) (q (q (q (q (q (w 0x34dc5fd81011106 0x22bc44f8bdb07f2 0x1f3401989a70046 0xcb401588a10b5a) (w 0x2dac186889d0c5a 0x316c6828dea9107 0xfe4253894d0472 0x221e313862d1846)) (q (w 0xa341518d651021 0x1d42c5841d0836 0x3e407680730446 0x21fc56a84f30fde) (w 0x3a1442a897690ff 0x1914217803109fe 0x27446f5488986ca 0x104c25a48899112))) (q (q (w 0x1eac15f844a8827 0xf4c61385e108f2 0x12a41e48c7f1bd6 0xfd4444861b0956) (w 0x221c44f887f07fa 0x22b434985c906ca 0xac186889d1106 0x18b431387cd065a)) (q (w 0x228c00688a10b5a 0xf1a186cb6b0066 0x107c065802d0956 0x23c40428499083a) (w 0xf4e5aa88a2805b 0x160420e8aad046d 0xf4c0428499005a 0x1c8c39a87ab0386)))) (q (q (q (w 0x318442687931022 0x22b431985c906ca 0xcb434788af0056 0x186c31686271a22) (w 0x2dac01988a3001a 0x258c6f5402d861a 0x126420e83f513a2 0x1cd43d581c3010a)) (q (w 0x21343c988110e46 0x17240168633175a 0xac1b280331146 0xc3427088ad065a) (w 0x3444457402d96d6 0x18b45b5830d005a 0xcc5b588a316aa 0xb42d38864805b))) (q (q (w 0x328211bc0331146 0x125c2b0430d8cda 0x132c0ab8c2c87a7 0x1bec1fc861b098e) (w 0x133430d8a168b03 0x13361ff85250e06 0x1f22381c1371c29 0x8dc2d3887f8236)) (q (w 0x46c11b4883805a 0x220e01988830fb2 0x21f2440c88105d9 0x169c51348879a22) (w 0x1aa424c8c2e9113 0x1c8c39a87a71112 0x344443e8bad0f26 0x52444c3650b4e))))) (q (q (q (q (w 0x20740de872b1aae 0x186c65e88eb16c6 0x13f44888c9d0c2a 0x222e3548d1107fa) (w 0x222c446c5b311b5 0xcc444887106ca 0xaa444c237005a 0x2226444888b81f6)) (q (w 0x2502447c6c1046d 0x107420f83f5079e 0x258c088814900aa 0x1ac424c830f10da) (w 0xad40f081c315f2 0x2bb440687930616 0x21f4319884d175a 0xdc42d2886b1a22))) (q (q (w 0x219c43887eb0b92 0x784475430f90ea 0xe4461f881d0a2e 0x13b41b9818f0bca) (w 0x256c1768d8d05a2 0x17442e78983142a 0xe7c257871b0e3a 0x344448882bd0c66)) (q (w 0xdc42d388bd1212 0xcc1878ae70056 0x2224441802d046e 0x1920c7c88f0056) (w 0x63e0c7830f89c2 0x2924257c7ed0a41 0x380c128452181da 0x2bb43c982b515f2)))) (q (q (q (w 0x183c1688aeb0ca2 0x17241b282ed1bb6 0xee44938f028ba3 0x270438e8793122a) (w 0xd943838a150d62 0x1a4c33385d11107 0x8c43d85c90c4e 0x219c43887c910da)) (q (w 0x63c016803310ea 0x8dc191802b0652 0xca40118e6c8ba3 0x24ec48a48898646) (w 0x1c7c390877d1382 0x169c1b2890914d2 0xc8c697802b1112 0x174411b8033188e))) (q (q (w 0xca401985d11522 0x37644464329846e 0x296c4888b19103a 0xcc573802b06c6) (w 0x8dc1948323001a 0x148625385208ba3 0x29241bf81b90e51 0x385427f80af1cf6)) (q (w 0x20345898a6d0996 0x1fac43e83631632 0xc8c015802d0ba2 0x8dc1948521094e) (w 0x85c3f541b9934e 0x12bc56380ed10d6 0x129c0068a49096a 0x2c7a10bc87110f6))))))))) (q (q (q (q (q (q (q (q (w 0xca40dc82170fbe 0x298c019802d046e 0x132a0dcc1b9031e 0x312401540af815e) (w 0x6e60dc862c842f 0x21ba11bc4f31335 0x63c019802d0b06 0x186c4e5402d8372)) (q (w 0x63e36b802a8067 0x10440dcca23127d 0x11469843298a0e 0xc040b28c33054e) (w 0x7e2153c565005a 0x22642c5452192aa 0x202470282230486 0x337420e83d708d2))) (q (q (w 0xfe45fd81ab10c2 0x1fc404873a8ba3 0x17461fc85d100ea 0x56429181d10359) (w 0x12ac0bc80ed09ce 0x142c23a81b68fbf 0x3b41e7815901ae 0x25943ef84ab096a)) (q (w 0x8e42c4858b0c2a 0xdfc03f80750e76 0x2145238389104e 0x8c49683650fca) (w 0xac2d685d111ee 0x104c016862d0dae 0x1d403f873b0956 0x107c6f786928827)))) (q (q (q (w 0xff470283d709c6 0x23dc011862710c2 0x104c2d686d70ba2 0x88c22482428a17) (w 0x107420d83d71c0a 0x104c0d588610a16 0xc1c67e83b88893 0x1bfc50a89510e3a)) (q (w 0x112407688071c86 0x44c49683650826 0xb3c2e888f70046 0x1b5c2d6802b0fca) (w 0x24446af81ab005a 0xcca209c1ab19d2 0xed2224c0f501fa 0x104c57843b5859e))) (q (q (w 0x174619f89f88a17 0xabc47b80af0485 0xee402a81010226 0x1b2c38e81510296) (w 0xd9469e8707142a 0x1b5c015802d0356 0x3932057c5ad0fca 0x1a9431c8dfb1bd2)) (q (w 0x52c22181050e77 0x16c3918af90d62 0x1534608875f00c2 0x121c47b859309fe) (w 0x1f94057892d0046 0x21f436b85ad0056 0xc0400284b30a16 0x239c4928861005a))))) (q (q (q (q (w 0x250a057c9050826 0x1b5c1ee450b8a02 0x8ea1eec41311ce 0x8c4316862709c2) (w 0x2bc2a1802d0602 0x38cc47b423b87ba 0x1c7449788271cd2 0xbb43838a150d96)) (q (w 0x13843f2892d06ca 0x218411d887d0b5a 0xf7401582cf015e 0x8ee64c80af805a) (w 0x6ac0578d5308e5 0x1a1a057c41311ce 0xf762f7853d0db2 0x201421d82a31bd9))) (q (q (w 0x1414280898d0dea 0x385c01f89451946 0x37a435f83dd0dd2 0x142bd8921104a) (w 0xba401182310602 0x253c3628a15028e 0xdfc167830713ce 0x25446ce8381070e)) (q (w 0xb4089814b0d86 0x2854390844314ca 0x44c0a586c50d96 0xd6201fc0af005a) (w 0x1448a86f9070e 0x1c845e143598602 0xda436286cb12b6 0xb561c082d487bb)))) (q (q (q (w 0x3b9a209c03f031d 0xfac2604473857e 0x173c0d741198232 0x6be15c8655176a) (w 0x1bd46f483651a01 0x1415c81af09de 0x140428283650602 0xfae17a802c835f)) (q (w 0x195430685450975 0xf943ec85c915b6 0x21420f841d07aa 0x121c24587d30f42) (w 0x38c27344c188f2 0x7ec2548cad0db3 0x15d45c786750ce2 0x1f642b280b11df6))) (q (q (w 0xb418085c70b92 0x2c63138413015e 0x10723efcc810f85 0x106c430c58b051a) (w 0xff403a82231113 0x16944fa488d8d52 0x3244558488f8bde 0x6bc25d488f911e)) (q (w 0x17842c4860b07ca 0x186c3a78c7f0446 0x1f4c44784b501f2 0x2c4630860d111a) (w 0x1d1c3b687930982 0x3b4015836507d6 0x1f043ee802d0dae 0x6be20980af09e6)))))) (q (q (q (q (q (w 0x6bc3e082a30fbd 0x13040588df709e6 0xfac3a3875f0f26 0x199c36b802b06ca) (w 0x34ec21a802a8163 0x150c016869313b6 0x2c605880af0c9a 0x2e520d7cd0f0059)) (q (w 0x1f0c18285e10e1e 0x100c38181010b16 0x1f043548e151a3a 0x8ec1c581af06c6) (w 0x8c3ea84a7134e 0x6be016802b059e 0x21a211dc365089d 0x8ec3e143eb8a76))) (q (q (w 0x129c0168a4907d6 0x28ac3ea86270d26 0xcc40d78b4b0a86 0x2c4118832d0056) (w 0xcb411881af1696 0xe2c2ff40b18662 0x2bc21ac365035f 0x1a3c346873f0983)) (q (w 0xac05887d70c4e 0x18b40168331065a 0x182e5278df68163 0x404337870f15e9) (w 0xe2c26384cb09fe 0x32b23a3c5e10e1f 0x162a172c64305ca 0x190e01683f90e8e)))) (q (q (q (w 0x2b2c080820b1825 0x4ac039474795ea 0x1db60588d668e9f 0x18b419983031525) (w 0x1f2401683010eda 0x2004015476d8162 0xb41c580ae8fbb 0x189c34487bc8fbf)) (q (w 0x1f7e3b687df0f7b 0x298a3dec7bd0ed9 0xaa447c7bd0c9a 0x2dd2448c801066a) (w 0x2bd4182802b059a 0x3212449c1011c8e 0x1e0c1ef8d810ba6 0x1d1c44983ff0776))) (q (q (w 0x2004313802b0352 0x19ba0d4c565005a 0xe21ddc20b1c8a 0xeec56543df9002) (w 0x20040d4802b09fe 0x2bc2b283df11d2 0xec438d898312a2 0xb44378891057a)) (q (w 0x23e41a187dc8353 0xec438e8a150352 0x21bc15e802d1122 0x2c43de888f0e7e) (w 0x6a63ef876d1456 0x1e0a1a1cd11015d 0xd942ff43b18e9e 0x18b4197802b0777))))) (q (q (q (q (w 0x6a4270873f005a 0x6a41a1876d0fbe 0x3a433583c48353 0xf7e2538c991492) (w 0x116e2b2880108b5 0x95c17345ff87aa 0x20042eb8ec28e8f 0x32146a98aa1112a)) (q (w 0xb418085651df6 0xec409087828e9f 0xec633a86590243 0x341430d81570995) (w 0xb418086fb07f2 0x1ef60938bb282af 0x1f7e569842f1a49 0xffe1ff85391965))) (q (q (w 0x1aac10784df0789 0x129c64c8e0b069e 0x1594058802d0602 0x223e0df8c7289bf) (w 0xa7c13ac27b04e9 0x33ac04188010196 0xb418085651922 0x3502041c1a90162)) (q (w 0x28fa14fcbd707ae 0xaf42438295852a 0x2c4438829f11b6 0x20c14fca2b0352) (w 0x20e3b681bf111e 0x159440081d9143d 0x622448c0b103b3 0x1c740d6899502c2)))) (q (q (q (w 0xabc13c83b91bea 0x48c051806b0192 0x2bc14f808b037e 0x1fec1b584f315f6) (w 0xb404188910122 0x1db40d4864d1456 0x22e3a38ad28107 0x20043138693014e)) (q (w 0x150c058802d0602 0x440d48c910aca 0x62640082048123 0x622048c64d0121) (w 0x10ac2b28d6b0162 0x1b346a94189885e 0x33ac0488189035b 0x1db4058802d0602))) (q (q (w 0x6260d48c910aca 0x6da14fcac516ad 0x2bc0bc85350cee 0x260c1e88d3b1052) (w 0xbac14086ff190a 0xf1c0f28205023a 0x30cc4b28ce907ea 0xac1678365053e)) (q (w 0xc040c486271002 0x1db451580b1005a 0x4760d48c910aca 0x2467583d914a9) (w 0xc042b28c91023a 0x1db40d480b1005a 0xc046758c5e823b 0x299c15d4179805a))))))) (q (q (q (q (q (q (w 0x200401582cf06ca 0x1edc01680b110e2 0x20e3b68083023a 0xaf423c82950351) (w 0x1db404180b110e2 0x11ac2ff8d5a823b 0x20c08e85651922 0x19340d485430162)) (q (w 0x7145ac40838eda 0x2b141fe8165093e 0x5cc039411d8aca 0xf642b88275023a) (w 0x19d4338845b07a2 0x200434983ad1df6 0x2c4313862d03b2 0x15943b6864d0a86))) (q (q (w 0x349208ec1a91922 0x2004215842f0162 0x47467580090122 0x1db4058802d0602) (w 0x2460d48c910aca 0xe2408b87490fb9 0xb40418091103a 0x2c45a680838eda)) (q (w 0x2c43b6864d0bfe 0x21b2041c08311d6 0x3dc01540918b4e 0x1ac427981b081ef) (w 0xd9407882ed0fd6 0x6a405885c90b4e 0xac01682cf0106 0x20e3b6862d065e)))) (q (q (q (w 0x1a4a08ec5a710d5 0xfe4313861b1726 0x2c401683010df6 0x20c32681a90a86) (w 0x298c4c0808282e7 0x6260d4864d0a86 0x169c40e80db1495 0x2034041802d0602)) (q (w 0x2a4a06dc1890162 0x36c3e487c302e6 0x8ec01540db8162 0x20040b9c0db005a) (w 0x2c4416f81dc8313 0x32443138659069e 0x2bc2d387d90aca 0xedc38d898312b2))) (q (q (w 0x6243e482bd094e 0xe2404180b10602 0x36c0b981a9005a 0xc0401986fa8107) (w 0x269c4874033805a 0xec431340db8106 0x28ac0d480db1922 0xf6c008808a81b7)) (q (w 0x19643a78179014e 0xc0440089a70bfe 0x32442b280b1005a 0x2c5c313408b8352) (w 0x199c04180db0116 0x17c470683328117 0x324431f86891452 0xc0404587d90fc6))))) (q (q (q (q (w 0x28ac0d480b1005a 0x174c5c7408b8106 0x1594215842f01b7 0x2a4a0b9c0830fc6) (w 0x5e605887c907aa 0x39ca0c4cce90fa5 0x1d942d987d31d7a 0x159451584330bf6)) (q (w 0x6a464880b10f92 0x5e464285d51aa6 0x2a4a0d8c0830fc6 0x38ac61980450832) (w 0x30ec2f9847108d6 0x32440b981790362 0xc043e487d90aca 0xb404580b10352))) (q (q (w 0x141c43488d682e7 0x1594619800917e6 0x31142d988db102e 0x2c45158301057a) (w 0x22c057802d0716 0x11c423a85e10352 0x2fcc3de894882f3 0xe2c74581bf0616)) (q (w 0x5cc0d4808b015e 0xc042b28a170bc2 0x2c44388471005a 0x6c42dd880c8363) (w 0x2c40bc886b090e 0x6a404580af005a 0x324436741798bc2 0x5e60d480b102f2)))) (q (q (q (w 0x137a0d8c0b10d9d 0x34920e2c1b11456 0x225400480151002 0x2c40168301038a) (w 0x6c42b2817902e6 0x7166108dec82f3 0x11c40e28ab70d25 0x15946488627054e)) (q (w 0x20c0d485430162 0xfd44e88848838b 0x82c63f858b0c36 0xd8c5f98ebf0bc2) (w 0xe2c28380f10ff6 0xac0d480af005a 0x20040e28871057a 0x2c4045817902e6))) (q (q (w 0x37340d984c683b3 0xfe40ab85810c36 0x18b40ec88eb0df6 0xc040bc8801038a) (w 0x6a42a180b1005a 0xf7a0abc1730116 0x6ce0b981799456 0x10dc2f0820b05ad)) (q (w 0xd8c0748bf31d7e 0x3c401583d70ff6 0x141c367880109c6 0x21c415e81b311d6) (w 0xb41c580b11456 0x5cc0d4808b015e 0x20041e141b382ae 0x6cc2b281730162)))))) (q (q (q (q (q (w 0x9741738cac838b 0xc0432085fb0952 0x20043498433005a 0x5cc04585430c4e) (w 0x225400881a91922 0x10cc0d98565038a 0xb418080b102ae 0x1182045c17302f2)) (q (w 0x19ac03941578d12 0x15a40d8417381d2 0x125420f41798116 0x6ce2d3808a8363) (w 0x39ea0e2c0f10ed9 0x7143f581d986c6 0x2bc1c580b10366 0xac01686270d12))) (q (q (w 0x6a4283876d1002 0x6a63138689015e 0x1db40d481550121 0x5e4316808b0162) (w 0x2442d3887a8123 0x20e04580830162 0x30d2045cbab14d5 0x6409e40919672)) (q (w 0x133465e85290872 0x129c0198bfb135a 0x51c01683010df6 0x44c62540b18106) (w 0x1e7c57c814902ab 0x1142c585e1187e 0x5420e896300aa 0x154c077807307fa)))) (q (q (q (w 0x3f44e884ff0aa2 0x6a6623886c82f3 0x6ce1c5830b13f5 0x11420e849902aa) (w 0x9742fd858b0416 0x5ee1fe801102f6 0x12420e85551585 0xff40268045044e)) (q (w 0x68c1cf87a28093 0x37443cf87230616 0x37420e2c6330932 0x89e31986c31306) (w 0x89c0a481130351 0x17840e2841d00aa 0x3ec0bd80490b16 0x543b2861509ce))) (q (q (w 0x2744181830107fa 0x2bc36b80b102f2 0x189c27080651a22 0x12601680830056) (w 0x1240bcc0ef00e5 0x242a024c02b01fa 0x1c2c43887fb06d6 0x1e7c3cc872312b6)) (q (w 0xdcc319838b1ba2 0x98c47787f70676 0x2640a482890226 0x89c17e82fb01f6) (w 0xb242c585e10be6 0x1540bc8c2f008a 0x116424683f5083a 0x274407e85db0092))))) (q (q (q (q (w 0x18b40418301000a 0x34270830300ca 0x2c40168d11015e 0xf22024c02b0dae) (w 0x12ac30d829f01fa 0x123461e8b148133 0x12ac04c80b18926 0xac00680490952)) (q (w 0xff4562841a8093 0x5e600783aa8133 0x160a0bdc00d078d 0xcc47441a987aa) (w 0x21ea0e2c1010226 0x8dc3ff42279bfa 0x308a11bc5b71242 0xc0c624886d1a3a))) (q (q (w 0x189c36b808300e6 0x2a7c057423b81fa 0x6a4271427593f6 0xb20d4c6d710de) (w 0x21820e2c083038a 0xcc68e8c990086 0x1344444295894e 0x146c40d404d8086)) (q (w 0x74415e8ac3015e 0x11d42f985ef08ee 0xa3407d8015185e 0x186c2f084b5079e) (w 0xb418085890b16 0x23a44378083028e 0x6a402686d7052a 0xaf430a8274852b)))) (q (q (q (w 0x11a44d185850366 0x284420d8015051a 0xa541058045083a 0x1b5c0e2886f005a) (w 0x3f43a941a98352 0x1d4c1fe80ef0352 0x1b5c316844901de 0x33ba0d4c02d0602)) (q (w 0x2b9c0d9c301000a 0x1a242828501046e 0x1c843af80af0a9a 0x1b0c3658af904be) (w 0xb408980fb0296 0x7160418c490106 0x2bc2a7868918d5 0x1b0c57c825f0ebe))) (q (q (w 0x8de041802d1c66 0x24bc3cf86e30301 0x2eac38d866f0a96 0x2bc2be89710bc2) (w 0x40427f880d0b16 0x2fec5d88d1d0476 0x8dc43684a70066 0x3ec67481c50fd6)) (q (w 0xb4180847905fa 0x3bc31686270dae 0x21b424582368303 0x20920e2c7a70fd6) (w 0x6d457787e706d6 0x19d433b89e7057a 0x52405786c30d12 0x71462481131bae)))))))) (q (q (q (q (q (q (w 0x178436b8083005a 0x3ec019858b03a2 0x1540218041008a 0x6043d68c2f083a) (w 0x189c36b8083028e 0xf2c61940338352 0x18b422480ef0066 0xce01683010dae)) (q (w 0x112401983fd02f5 0xc04316804901de 0xce01586d7005a 0x3bc020c0fd00e5) (w 0xf8c33a8b96808b 0x34743818c990b1a 0x12600484a71966 0x1a4a0a4c6d70d9d))) (q (q (w 0x2c4465685750cae 0x18b431382f705fa 0xbf46a941818aca 0x2d740c084b30353) (w 0x6a20e2c62d0292 0x12a40a4862d041e 0x8de0e280450802 0x5242b281810b0d)) (q (w 0x1140e28051046e 0x94c17e8862808b 0x1594101805104aa 0x1384316800d01de) (w 0xbdc32588628293 0x10cc259862d05fa 0x138468881490eca 0x1142b2862d0352)))) (q (q (q (w 0x606201858a8293 0x35240d4cb410fe9 0x7161c5879f0e46 0x236c475806712a5) (w 0x1c744ad8adb10e2 0xdac5f583b30bc2 0x13fc6dd838b0c66 0x1cfc05781c51a12)) (q (w 0xb42a1808309c2 0x3ec0d4800d0012 0xcc02286d70292 0x119c14241498056) (w 0x3bc0a480408353 0x344402240418056 0xce01580330082 0x32406182790135))) (q (q (w 0x1160e483d28083 0x1144dc8a4d03d1 0x15940d640458392 0x183469683048137) (w 0x602061c38b0c22 0x52663f83cb0446 0x6ca0bcc01502f1 0x1d7c365872110ea)) (q (w 0x13ac4cf418195f2 0x30643fb41ad8a02 0x17c405741b391ea 0xb419d8bdf04c6) (w 0x2e7c2a441c58bc2 0x8de1b18d008407 0x59411a8ec30455 0xb418084710be6))))) (q (q (q (q (w 0x32b2115c03305d2 0x2f8a11ac4a90c82 0xb9c11a8b8f0ba6 0x8ee25582e4846b) (w 0x19bc68e84031cad 0x326452484ff078a 0x2bc00684a70b26 0x90c5728ec484ab)) (q (w 0x1aa4042888d0446 0x21b43d9804b01f2 0x1e7c12a82bd057e 0x27bc1a98713055e) (w 0x2bc53e838b14f2 0x8c01682cf0d12 0x20c0a3803305d2 0x9d631380ed0ad2))) (q (q (w 0xba40118c990095 0x9e60198083028e 0x24d402584030091 0x8c039827907c6) (w 0xcc041814705d2 0x15a431380ed0a86 0x186c2538d268093 0x343a025c0091492)) (q (w 0xb4025804906a6 0x189c34480af0066 0x1eba024c2750416 0x10742c58c4d0542) (w 0xccc039807507fa 0x82c024862d01f2 0x51c016830104ea 0x3b401982e90106)))) (q (q (q (w 0x1262b486270d12 0x8da025cbab1c21 0x9e63fb82758716 0x190c105860113dd) (w 0x16943fa8ba50e1e 0xb3c2bd838b046e 0x1a240578279094e 0xba401180490c4e)) (q (w 0xb40418033028e 0x1e7c3898ba68093 0x1c0c12a881b04f3 0x8dc3fc86a901da) (w 0x20cc05784a70716 0x124313868f0d12 0xba40418147005a 0x303c10740498066))) (q (q (w 0x1c0464c875304ab 0x18b43558333194a 0x20cc47c84a70aca 0xb418086270d1e) (w 0xcc1748083028e 0xe2c11b8032850b 0x4044ab428d805a 0xa343fd86a91c2a)) (q (w 0xba401188eb094e 0xe2c04181470066 0x189c34480af005a 0x138c66e8be2852b) (w 0xf5455b8caf0456 0xcc174802319d2 0x18b42b28083028e 0x4411a422b9686)))))) (q (q (q (q (w 0x1d942fd840504ba 0x8ec39e42358aca 0x17cc71582630446 0x8c0168301046a) (w 0x20c0a3803305d2 0x1c045a18565001a 0x95464c422b8456 0x1aac6528073046b)) (q (w 0xccc380822b094e 0xa542b2862d1922 0xc0414286270d12 0xba40418147005a) (w 0x358c024c0490066 0x347c642422b8aca 0xccc657822b07a2 0x20c0a3802d0602))) (q (q (w 0x8ae316803305d2 0x6cc08985071289 0x206c46483ae8367 0x20c016873f11d2) (w 0x8ee024803305d2 0x17247218a4f0ca9 0x23d447587f71192 0x19d436c425585d2)) (q (w 0x1a4c62f86711622 0xb401982e90602 0x6431384b10092 0x3c2548a48850b) (w 0x3e14283fd02f6 0x88c11c8d731c09 0xccc00786030b12 0x51c0168301050a)))) (w 0x18b401982e90106 0x1f 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1491011),(3,1805979735667294212),(5,963857191877664901),(6,163),(7,75264155684709394852446409),(9,549710363957796167558068674705),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(17,1139537711398584407),(21,1474612),(22,16711999542),(24,75566055066686830931099782),(25,16711999540),(28,9372085527155850346583),(29,16979533911),(31,616563961265769125533633126425),(32,515044717463179285298995593348),(34,1153045214094663825),(36,16980582631),(37,314466089897960452498001223702),(38,8523377657286786998407),(44,109963377582134),(47,153934379556869),(49,153934379556881),(50,138555177050236),(57,9798992004),(62,7785431311701242953865),(65,16711999512),(68,631419243951253399769156255906),(69,314470321249072618537153339414),(70,136354877866057),(71,5760867886269935744369493029289988),(72,1013429776416292997),(76,1040455772227010695),(77,127008962617508),(78,138553901154377),(79,47525377332660032134062992879561867270),(80,9961593115210722435078),(83,76170850062906974077780100),(86,1819512527667970077),(87,139654688727166),(88,68010121084113462272213138),(95,8412620621752239833209),(97,572017631386066966),(105,15384953880132746133523),(109,9335083949871146320077),(110,436896997912944662),(112,1157565308813115616),(113,100067639189659),(117,7181353014),(123,1253428),(132,262463237929012188375112933380),(138,421967749342211455522458759613479662010372),(140,12617996332615961337863),(141,16711606425),(142,109962437894216),(144,8523395679379461972100),(153,68010010372119423368839315),(159,963857191877664902),(160,963870386419859607),(161,1927609366165815349),(162,1121500773102297223),(164,616566079173750576227887906913),(166,1261048031529345031),(169,1153045214564835529),(170,963857185367072791),(171,1148557009912316066),(172,810733705035440260),(173,1153045214564819145),(174,1013429776953229513),(177,2150128559605231334346751075393563),(178,127008962560166),(180,1396185707164614678),(183,626473226191561373581543989405),(184,67103463518288104782012558),(185,1040449725516685444),(187,66526292402201),(188,981900731069595794),(189,109411205955716),(190,1819630179841818684),(192,695773080541881246069406629917),(196,8523427176538635304984),(199,16711491636),(200,1026935627428962436),(201,67102725648525156399825031),(207,548888),(208,136354878521464),(209,175930383720465),(212,127008761323727),(213,17047003262),(214,436899197472710678),(215,572025876179771445),(216,923348437684068488),(217,623986463087137202691073564697),(220,1445725307763671102),(226,115461603328233109619753019),(233,6247244621162532862840330510188548),(234,4612235510914549719069),(235,1040449724912705683),(236,572008833883742237),(237,140202162643094),(238,118207298977924),(239,130302598029444),(240,123709488029855),(243,1139547610224033888),(244,14631420108),(246,14020912673430744506413),(247,9335183041156771029112),(248,10773348923201055662084),(250,63145470000283397004509128841547497532),(252,7708187255893969360900892949757981),(255,127008962437301),(256,66524144721945),(257,4685968444013859799102),(258,810742502202318980),(259,1031434828741247144),(260,139648245415964),(262,1445725305884565583),(263,125908712800453),(265,1153061707037786271),(266,12147802136),(267,8412152194057900466201),(269,59848285192545700758487175),(274,1139534965237276850),(275,1134999475543580712),(277,136904701681865),(278,1148541613997547677),(279,69520023849408354581545094),(282,1040457422434058387),(283,34088551882781),(285,75264155675696694817947744),(293,1819630179841818677),(295,4605621133465306571621582010157976594623422468),(296,311992928758686608703401328670),(298,623990696467458768084981424178),(300,1153061707776245979),(301,1139537164662710374),(303,124830113842983000930181145),(304,436900847075950640),(305,102266259734690),(311,36573769570976976991485977),(312,8121065517),(313,109961766969374),(314,69822679785501),(315,105016045478050),(316,14130777947854319378457),(319,1945623765279539253),(321,918838238302544004),(323,8043748803320638677191),(326,136904700846109),(328,933445177480538992481072070687),(332,4685909891718528278553),(333,31133418946815949248544841),(335,1040455772696813703),(337,140202430685341),(338,229252201373749),(341,1040455773166428295),(344,175930383654953),(345,4685968442362444505105),(354,1391681012522385461),(355,10939768893),(357,140204713124028),(362,68723436609558),(364,1035953273653952553),(371,837769598330101906),(378,238052656472117),(380,123709756727446),(388,15237402456538739040278),(389,11275468849),(390,983027764680769056539849072665),(391,16711950460),(392,1589839394113216572),(400,29058629673),(404,4686035998007800348725),(405,114362699776135),(410,1008890435613466677),(414,1400689311288639550),(416,1270082716897075218),(417,136904701649022),(418,64987548150027427373047942),(419,1153060607929073883),(420,11843372704652608315440),(421,4543754980432328064379527609065607),(422,9408663734191356371094),(424,828754151395762311),(428,7139717697535322614281187126247449),(431,7707625167344263710334683779022877),(441,314474552821478168263240663069),(442,1139514621721690274),(443,1139514621251829917),(446,1059708713483270558811305730077),(458,8744738593318865789014),(461,8523251546600273862791),(462,14905541226990418763829),(463,175930249445405),(466,1148522920622260386),(468,631424380963437869832120541304),(471,3210003715043230998553),(474,454893802491289629),(477,572025876313989173),(478,125358687854678),(479,1540300898059345987),(480,122414069741461539647537158),(482,887298196832829572),(483,896305396087570564),(494,154489773064237),(500,175930383761463),(501,9408879927314166833284),(504,12027736546106405347334),(511,127008023109791),(514,963883583378350214),(515,77077507502626044510847176),(516,98966516727943),(518,169328817692725),(519,69820152100728444130148407),(520,175930249560117),(521,75264155427950332706742297),(523,92369244717084),(531,208915598884909),(532,15053020595190753755202),(534,923326993851793540),(536,932334193106534532),(538,69827377422389),(540,1013428127752880263),(542,307041169708493862060008423452),(543,7708107968795103873711117114556476),(545,175942530408493),(549,495455338007855152),(551,32989040255007),(553,2576175537922622588514282166984740),(554,127008962617485),(555,9335083938325132976273),(559,436899746289270844),(560,1153061709319749794),(561,124830114095222515898785879),(562,9408956492909435781240),(569,436900846270644241),(576,1585320400316342301),(578,1585335794821341201),(591,8265069197059324772488),(599,8523364151434700537988),(604,15436415097),(606,4685936918815998140441),(607,9298280532617098616991),(608,9372067512753649541173),(610,32988570263574),(620,572008833749524511),(621,563016477431971876),(622,124826092304153396034289690),(624,16980582625),(625,1794244),(626,8523364146486898344072),(636,1567320846489067548),(638,1040455772226904199),(641,8032705751221024314995693410861085),(645,1540284404982276118),(646,12986944727638283509791),(653,572017631654445087),(656,63145470000283397004522633042554486813),(661,15369576612),(671,1144037465621446861),(672,1445725305682976790),(687,9445746397715132317841),(691,1144032516342005863),(694,13134644785966536491044),(695,8412719718539650654308),(700,8449383495065305981060),(702,1144014372185038888),(703,619042261483807790925434208406),(712,423386197419933721),(713,14899929250),(719,123323420585954960468361245),(720,1135017065582485545),(726,16711491737),(735,6789226069127060463679),(736,136354744303736),(737,32988570263560),(738,572025879065452597),(741,69824827285535),(742,38388006895679900456771609),(744,2150158270771006118244576347389979),(748,423386198627786759),(750,130307430383788),(751,138554371571884),(755,16644636840),(756,2576175538225075449395465035399212),(758,1008916275814727721),(762,8377207150223629689048501349703702),(763,9372022475663905243337),(764,122106193731505510311919660),(765,139654017433774),(773,1391681011582730293),(777,14429659270),(779,12618036868861837647879),(783,7748727289405614060789395989651518),(796,1819630178432155703),(798,8449559153044570308740),(801,616563962963247939863517847605),(804,1017933926738911415),(807,1711437685778645084),(812,15504023685),(813,226505234243609),(815,5172640921855136240223457207820450),(818,9371986446865275478185),(820,125354929758238),(821,1040449725516685447),(822,1540282755445891091),(825,1121496374854353048),(828,77682892754121400601854102),(830,716156463525970052),(831,10537189508),(844,1751936540138848260),(845,7379409246058533036055),(846,1720444884832018526),(847,1878069770264739893),(848,4612122918174146920501),(849,1751958533391613983),(850,1823994134176776196),(851,1842008532686258180),(852,1286278),(853,1040455773166649551),(854,270245118056013846),(855,140754199847065),(856,3547445),(857,855785096552300595),(859,999887088877985934),(860,3318029),(861,3318031),(862,3481873),(863,1769972931565568044),(864,16711606453),(867,10773348923201055662093),(869,3514649),(871,15302459560),(873,3318043),(874,3350811),(875,16711590057),(877,139652406165607),(878,3547421),(879,1585320400450560031),(880,15369724105),(881,3547423),(882,36573695783999581769146393),(883,3252517),(885,1026930673116053545),(886,169335864090677),(887,262472305979671133941301526556),(888,307041169708493860410606764060),(889,1783483730447679532),(890,14942340130748496445506),(891,1819512527466643500),(892,1842030525603495980),(894,262474119257666047147497807878),(896,127008962322565),(897,1040449725516734599),(900,756691058054692904),(902,1265581320789745743),(903,64987511328579828742283317),(905,3547447),(906,1261055727171215367),(907,74961592138865116760277112),(908,270246217769173023),(913,3547457),(914,3318087),(915,3318109),(916,756685010740740136),(917,9224385467181551575197),(918,13422616643),(919,20871061526),(920,1126021967331451037),(921,14647043593583743614985),(922,21475328017),(923,1711436586065240109),(924,1134987379439861884),(925,6490633536406168440485859173646340),(927,138555176222816),(928,999917328266420381),(929,3449175),(930,3514711),(932,562984041973194774),(934,1139532766213562525),(937,1008886589873487968),(940,10537287814),(941,193520556802065),(942,140202431144086),(944,1148557008503054546),(945,3481957),(946,1144041314113405126),(947,1089588),(948,4685909891718528278550),(949,62870046294216368882516103),(951,619044981234806482370571747448),(952,138548934582325),(953,125908041670792),(954,1117012568181407864),(957,3121529),(958,3449113),(961,8523395679379461947524),(962,9150409303414520447096),(963,563016480384786461),(965,137454121574547),(966,4686035996358532849689),(970,3137845),(971,4686035992508094652447),(978,140754603188397),(980,100617327526020),(994,8389361709),(997,7933045818130055708804),(999,9150490359409638965264),(1000,140202833797270),(1006,16711360564),(1007,347127729631534970387783350444765740064900),(1012,74960817064825511073480744),(1014,118209782145156),(1017,77075810226508334890238102),(1028,14430027923),(1029,1013431975439212689),(1031,824242854582861956),(1033,109961364316184),(1034,270246217768968214),(1040,14020912730611725082677),(1046,1387164214124494853),(1047,855785096552194183),(1048,9408979015306290380975),(1050,572025880273715260),(1051,238048294395957),(1052,792374722761754633654071697433),(1053,92369245487144),(1054,14456814951072598404406563834676953092),(1056,1139537163924217958),(1057,127007083225174),(1058,139654017458353),(1061,1139533865389334624),(1062,4686036011753104908319),(1063,15436800121),(1064,1139536064412590180),(1065,1697925787183579189),(1066,819741999438700567),(1067,140752589545632),(1069,175930383761439),(1071,66526963794000),(1076,8523395679379462021252),(1083,2150098843603716468584700197396484),(1087,1121496923803811864),(1088,14020912673431214325813),(1089,765084727195202121863285719093),(1090,67705675641564158260658224),(1091,1121520013548699688),(1093,1286196),(1095,7674561691126296838279),(1100,139654017433777),(1101,60755274673633356132974724),(1115,139653278580857),(1117,125356540370998),(1119,15302459513),(1121,138553766936697),(1122,8781690634858846077128),(1123,1711466822836895851),(1126,1116972980930379896),(1127,1031432078888337561),(1128,900819991636017215),(1129,125908511088790),(1130,9445872513899875303634),(1136,1116979028244332664),(1151,226505905651785),(1162,123323420671528301392224322),(1169,15089828501747556081668),(1175,175925887426591),(1176,262473513798478917671705632772),(1177,12618036870511105556559),(1179,139105000063037),(1180,2892057),(1182,1121500773102297238),(1183,1720444885033271358),(1184,981897982156013608),(1186,423386198426460182),(1187,1540300897656692758),(1188,9371909852130196578344),(1189,12618009843414641926169),(1190,1148536116574019785),(1191,3383639),(1192,3383607),(1194,1711436584253612092),(1195,279253417023709206),(1197,3416445),(1198,3121505),(1199,4612235516962065334364),(1200,8523301086194899755143),(1203,1013420430231478408),(1205,8449613206687204286623),(1207,51682885181459),(1208,1860056471401062422),(1209,12655038443398636167190),(1211,3468379732013882744854),(1212,18791718937),(1213,1396149973036736534),(1214,391846156621488153),(1215,1153045213155156113),(1217,3383679),(1218,3137917),(1219,4686035995259021262879),(1220,1013428127551529110),(1221,169328347856925),(1222,169330361147421),(1224,140204713124076),(1225,1117002666804568105),(1226,3416349),(1227,2892061),(1228,68727597342768),(1230,1540282755446136851),(1232,4686022494356415168604),(1233,1040445326866129032),(1235,17114833145),(1236,1117018059967356969),(1238,1040455223679312073),(1239,391846156621488159),(1240,9408668240539762811030),(1241,9408668240540568117398),(1242,175926021627933),(1243,3579091739247999860806),(1245,4686035998008270037021),(1246,4686017983607143129113),(1247,1040455773166575782),(1248,3514721),(1250,176478126587984),(1251,2629941),(1252,1932097572764876880),(1253,1040449725517078678),(1254,115465033918161135642271766),(1255,138551887888505),(1256,14094541001),(1257,9408668240540769443990),(1258,999917328266420359),(1259,140204713017569),(1260,1720444884831944759),(1262,1013428127752904905),(1264,140204712927420),(1265,1035953273654157408),(1266,270246217567690774),(1269,92369244815400),(1270,136349710483508),(1272,3514653),(1275,226505905651792),(1276,262470492037476332793191841836),(1278,968372886401384594),(1279,109413554995334),(1280,7933005284632488460420),(1282,2531449),(1283,10330721647072387473413),(1284,1148557009911996597),(1285,855784545856987271),(1286,9445872479810987868322),(1288,112713432350856),(1289,860288146155643045),(1290,3416373),(1293,125354527105048),(1296,1445725306757038142),(1297,3137857),(1298,436900845800882217),(1301,1335320),(1302,3448953),(1303,8120664112),(1304,1720444883154198590),(1305,950360688727212182),(1306,1139532766213980314),(1307,2213847999418552500236),(1308,563016477566214180),(1309,118210789040275),(1310,8301967165713808564359),(1312,10478313637150787346444),(1313,15436677161),(1314,9150485859658302169097),(1315,3210012724991399206937),(1316,1720453),(1319,3121461),(1320,139654017433791),(1321,4612235510911798231069),(1324,1391681012522254396),(1325,55529364168745),(1326,14020097521897922011165),(1327,125909249327237),(1329,139654890201312),(1330,169333179736117),(1331,176475643224114),(1332,21475328041),(1334,14899929238),(1336,3121463),(1337,14430027926),(1338,4612077861835095908377),(1340,1396185707164614694),(1341,1585320401323089951),(1343,9150553435095270719608),(1344,572025878327312444),(1345,5152286701149998147341654684778638),(1346,1148544913740849359),(1347,32988906012689),(1348,125909249630372),(1350,2150175605558518084890695901233196),(1351,1035949974515990728),(1354,1605779),(1355,169330361204789),(1356,103374521194786397947920437),(1357,1144050653183565944),(1358,1153045213423935648),(1360,1135033015347019972),(1362,129672347174268019105546306),(1364,4612235510914550038588),(1365,4612235510914415722556),(1367,1387141674270367780),(1371,1139536614974398665),(1372,175930383720496),(1373,1139536614974398628),(1374,1396149973036736550),(1376,7047228260386444394588),(1378,127008760733831),(1381,1396185707164639270),(1382,38085074311363111414013982),(1383,1711437685778513980),(1386,4612172460519632535612),(1388,436900847075967036),(1389,1711436586065633340),(1390,563017030140674077),(1391,1855538575371026473),(1392,34088887427122),(1393,193520556802121),(1397,563017030878871612),(1398,563017030878797872),(1402,1396185707164639254),(1404,3547417),(1406,193520556818449),(1407,1787965337157812228),(1409,549700692145365843257385468049),(1410,3579091711206292111377),(1411,8191322731717166416004),(1413,846777897297813668),(1415,14610298737421724516418),(1416,9482775003198496850098),(1419,9482747975546707083364),(1420,572010482547023901),(1421,18791604249),(1422,270245117116489736),(1425,9408965508355497320607),(1426,1031438677636096136),(1428,1013430327111630998),(1429,328796859336409105),(1430,436899746758729736),(1431,1139536614974136484),(1432,247727118509875222),(1433,572025878662783007),(1434,4612240021110173220910),(1435,15436677241),(1437,2629913),(1439,34088081891350),(1442,15436677288),(1443,846828367532620926256339894294),(1444,3726571094802541387801),(1445,9298280511169976664088),(1447,27649056790),(1448,4219238902654275056262650025615400),(1449,4685936917165053018153),(1453,136354877866025),(1455,8449626694393858932872),(1456,4686035992508430155807),(1457,572025877991751711),(1458,8120680496),(1459,1135017067729715261),(1460,572025877991653407),(1461,16711606441),(1462,77380661294708645384437919),(1464,1720444885033345118),(1465,193520556679197),(1467,125351036682264),(1468,14647012062339038109700),(1469,15053020599039849799746),(1470,138003139313814),(1471,1139531116677685405),(1472,1396149973036507155),(1473,136354743648297),(1474,16644866089),(1475,7379517332449589927959),(1478,9445872475962495828130),(1479,1062975421309206734),(1480,4686035998008136097852),(1482,14093884489946423025695),(1484,7674777890300112208007),(1485,9150589481488032718968),(1486,14094708658021262041135),(1488,67102393575606632236327047),(1489,169328347848749),(1491,11437553313092724842521),(1492,11437553330685045284889),(1494,1711437685778587708),(1495,138553901154425),(1496,968389382095757447),(1499,5030552625516973389041000359534712),(1500,9150553421901131186296),(1501,14094753694022032130095),(1502,1040453574143393993),(1503,23689633814),(1506,8120377366),(1507,9298163434072474353694),(1508,210023767433310),(1509,210015244607582),(1510,1071983720075550921),(1511,14094897809210108289103),(1512,175930384293947),(1514,175930249535519),(1516,9408965504507206557855),(1517,127008023060630),(1518,8301967182756440096913),(1520,8043748802220925706402),(1521,981902380337037398),(1522,269902968640626434001976442908),(1523,4686022485557973049373),(1524,968389382095954055),(1525,572024230267813943),(1526,34088887197718),(1527,21542150152),(1528,8228216240753963761694),(1530,9335115446478148223133),(1531,175924880678941),(1532,1117019159478968361),(1533,127008492937417),(1534,1040449725382860936),(1535,124259512541331),(1536,1441220604396478512),(1537,314468810091802611547632033836),(1538,169336803655733),(1540,1148557009912430780),(1542,1585335794821480477),(1544,436900846270357512),(1547,1035953269224316958),(1549,1720444883556851799),(1550,37782510801553677655187481),(1554,126459138850857),(1556,968389382498754719),(1557,8043721778971679006760),(1560,15436906723),(1562,114362699792517),(1563,4685909891718528237593),(1564,131407076245695),(1565,981897982155882520),(1567,1720444885033402462),(1568,53198639737299335484866695),(1576,1585320401255981085),(1577,1067478469435760772),(1578,8375677594009993519254),(1580,1585320400517718047),(1581,140202431144134),(1582,1121527164602957950),(1584,1711436586065690677),(1585,1148557009912447198),(1586,9445746389468392448153),(1587,139104932864184),(1588,140204444491960),(1590,15839568035),(1591,15302197369),(1592,7342560826347343609896),(1594,8486470663288422318214),(1595,828749752879423623),(1596,1720444883556876350),(1597,7932928701997742358663),(1598,37782510954696409709248534),(1599,1121527164602957921),(1600,1585320400987488287),(1601,129757876101284),(1603,136352864600105),(1604,99517077700648),(1606,131407076384942),(1607,9408843898517549547550),(1608,1121527164602982497),(1609,1720444882952806479),(1610,1819630178432172085),(1611,10810269458237556883522),(1612,1761476),(1613,15369650377),(1615,563003285842878486),(1616,119996218165282677155110930),(1617,12617964804669589348377),(1618,1040457422433755271),(1619,15237433991081979469849),(1621,544969643463712790),(1622,1126026915805282482),(1625,14899929286),(1626,1135033015347060932),(1628,792313664997628419433094897693),(1630,15235391689),(1631,16040902799),(1632,936859236700594329),(1633,122060220809351),(1634,1148554809277931677),(1635,140754468610253),(1636,9150409306713458139256),(1637,1148544913740783817),(1638,435607954788769882470789233889333920022534),(1639,21475344401),(1640,122060220211335),(1641,563017030140936221),(1642,61964864567030738534408327),(1643,15369576611),(1644,6490633543660572011995913402097710),(1645,1720444884026613847),(1647,8120377352),(1648,3407993),(1649,14647165178680061501444),(1650,37782510945678763282047012),(1651,279256165937201174),(1652,127008962584740),(1653,591805162583386717836973244550),(1654,129757741654180),(1655,7140200494150643926110192521371677),(1656,391858252256043033),(1657,1761413),(1658,118211594543254),(1660,1148557009912316094),(1661,4612140935322240884789),(1663,1031438677367636104),(1665,9334863232799689334808),(1666,1040449725181534344),(1667,1040457422434017446),(1668,1720444885033271351),(1669,1540281106178498585),(1670,127008023060575),(1671,69823015346229),(1672,17114800353),(1674,175925551824927),(1675,14899929223),(1676,1139536614974202029),(1678,118211594215559),(1680,1071983720276877513),(1681,572025875844210717),(1683,8523413693230765883526),(1684,139653412798565),(1685,8523395679382683246727),(1689,127008962281581),(1690,175930249289745),(1691,14430085321),(1692,126454038732824),(1694,169328817659957),(1695,15369691337),(1697,138003609215111),(1698,9372081032905092743328),(1701,1013428127148531847),(1703,66522131382280),(1704,62870636590026727588167815),(1706,125909249695949),(1708,1441221703773904944),(1709,8449626722434090123464),(1710,138553766936679),(1712,15906668685),(1714,436896997979709465),(1716,193528073035870),(1718,7637744768020833730696),(1720,193520556818509),(1722,572010483016966175),(1723,7895945109968381460552),(1725,138553901154345),(1726,178283314408939000453610389508),(1727,14093884489946423287870),(1729,262474421489161483201370275844),(1730,1035911483957256216),(1731,122060220588179),(1732,1441220604396478505),(1733,139653278580839),(1735,139651399532647),(1736,436899746758729750),(1737,1040455773166289031),(1739,119687567288493311217205314),(1740,6267579042081335271672296522612780),(1741,572017632325910590),(1742,11437373172956055117849),(1743,123323420585954960468557890),(1744,945862964699494161091715145790),(1745,963883583378350217),(1747,130857387704455),(1749,828750302635253896),(1750,1720444885033345086),(1751,262474118076930293647676858374),(1752,37782953658532082238308398),(1753,1819524075560099884),(1754,12618969115633971027999),(1755,9372081034555299676359),(1756,1585320401457348681),(1757,122060220416132),(1758,1391682112234962997),(1759,115465033918169381509677135),(1762,1148544912465641638),(1763,314466089898014505589604278294),(1764,1842030525804879918),(1765,571990141716308016),(1767,208915598770235),(1768,1720444884832075831),(1769,3813571725788089097428966604677465285943738412),(1770,1711437685778645052),(1771,4685968444013389733913),(1774,1697926886896156725),(1775,59847953106111429574983815),(1780,1819512527802261548),(1781,981897982156128310),(1784,9335178530957926088861),(1786,1148522919883980959),(1787,1711436585126035509),(1788,1387176309222187044),(1789,1819512527668027438),(1791,1253510),(1792,1153061707239112815),(1793,153937466613785),(1794,7416320781044350500996),(1795,1031427681043259561),(1796,860288145685758111),(1797,15369781381),(1799,8449626711988192723080),(1802,1040449725516660871),(1803,767611684168060962188527058950),(1805,968375087236694163),(1808,1013393487498772504),(1809,1711498159052529724),(1810,1000371018179327176932072439861),(1811,140200551833772),(1812,9150409306713055330424),(1813,1144041314113142950),(1815,9150301217023463555192),(1816,9150598490336890331256),(1817,153937466810393),(1818,9150598493085333971064),(1819,9408956492908697215096),(1820,9445872502350774812829),(1824,1121522762394681368),(1825,1387177408264028189),(1828,463924093772226582),(1829,1008916274606768169),(1831,8302016732800453058632),(1832,125357748183112),(1833,9408956494009484279928),(1834,1121506268646277172),(1836,77077839584549018143350918),(1837,631424986385772032009985843350),(1838,1062975419631083653),(1839,1148541614467727495),(1840,125356540223542),(1841,2150116177182228783602249391816713),(1842,40136201150481),(1843,756672915240050728),(1845,77078356169914583492591688),(1847,138551887888487),(1848,127004733988935),(1850,8276203673190378826876190141726749),(1851,828762948898177174),(1852,21475328045),(1854,4686035998007800291353),(1855,1720444883556818975),(1857,1445703312832929799),(1859,9445872513895646904477),(1860,963883583378350223),(1863,1153061709319626942),(1866,238048294379556),(1868,136354743648329),(1871,13423149177),(1873,125359358943328),(1875,92369178271768),(1879,1040457420286337199),(1880,1071983718800367782),(1881,1153060609606852813),(1882,41210489939766279169011299252318642296),(1885,15436906617),(1890,139104060399804),(1892,549700692145365843807275499662),(1893,66526292205593),(1895,1400689310013571134),(1899,3579091732649990234137),(1900,2150158270771006118239079124811820),(1901,1153060609606844625),(1903,436900845800726553),(1906,1148544913941913775),(1909,1013428127618293917),(1910,1013431975439179921),(1912,1121498023382663192),(1915,4685936913316292501535),(1916,1130507972356915350),(1917,1148554809681158351),(1918,633900261816902501809832304760),(1920,9335174007567760212040),(1921,224857241894961),(1925,1153045214363123871),(1927,1022421581367271574),(1929,77075773283475643096572054),(1932,124809201172684),(1934,125354795540508),(1945,238718270457454614)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2735175 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x189c0078ccb0d25 0x202409e400f8092 0xc042198c29009a 0x272c041802d028e) (w 0x3474321428587f2 0x326452480d5078a 0xa1478c8c5b015e 0x78c01983f91396)) (q (w 0x12434942858c36 0x88c2c542958cce 0xa5405786750666 0x20c0a3802d0602) (w 0x18b4313803305d2 0x15b447542a187fa 0x104c2b688f8854f 0xbbc3828763054e))) (q (q (w 0x127c05e824303ca 0x88c03a841d00a6 0xb3c18086670666 0xa143168563005a) (w 0x138c1e683fd0456 0xba478c8083028e 0x124349800f0066 0x182c72142a78c4e)) (q (w 0x104c47c87f90b92 0x1cc407f425584aa 0x2415082a70282 0xba40a383010022) (w 0x1854041802d0066 0x5060078f19050a 0xb401982cf04a9 0xf1212ac0490106)))) (q (q (q (w 0x12d452484e701ae 0xa86057853501af 0xa9e01f84f30fed 0xf14076823b04aa) (w 0xccc15084b51492 0x20c0a3802d0602 0x18b414a803305d2 0x189c1428f190282)) (q (w 0x3c30a81e30c36 0x88c6e241418456 0xc0435483330d26 0xba40418147005a) (w 0x18b431380490066 0x8ea0f1c14107ea 0x11b40e886b7054e 0x8e420e89a308d2))) (q (q (w 0x199c2f782550b16 0xb418083330d26 0x8ac14286270c5a 0x20c0a380ff07ea) (w 0x50402481e31492 0xcc174800f0c36 0x78e3b4803e8283 0x1cfc47a81130666)) (q (w 0x3c31682850282 0x20c0a3802d0602 0x3e024803305d2 0x375c01f414193a2) (w 0x31fc47a85e10477 0xb40a0861b094e 0x12439f80330106 0xa1633a80ae84ab))))) (q (q (q (q (w 0xb418082550ce5 0xcc1748083028e 0x26fc11c8d0484ab 0x6cc58880ae852b) (w 0xf9425580ed01b2 0x8e403f858902f6 0x189c0248083005a 0xa541e7809918fe)) (q (w 0x112a04cc00f0c5a 0x1ecc1b282bf0b92 0x12543498667007e 0xf3c04c841f08f2) (w 0xcc63f85e1052a 0x95400780490106 0x50201fc6270c5a 0x8ec47540998c36))) (q (q (w 0x31fc14a803f0bc2 0x20c016862d0132 0xfe007822b0066 0x27e204cc0850361) (w 0x11fc50a895b03da 0x2bb4225871d0c6a 0x142e482bf0e6a 0xd9447e802d0602)) (q (w 0x178462e40d98066 0xb541c380d90716 0xd9404c87b519ce 0x10ec01982cf079e) (w 0x8ac47c8255001e 0x20c01f88e90226 0xa54316403f805a 0x3c65e800f007e)))) (q (q (q (w 0xba40a383010ce6 0x3e041802d0066 0x3c0328d110981 0x3e01680330092) (w 0x1c368834114a5 0x42c082810f003e 0x5440a58a41030e 0x13cc38386cb13e2)) (q (w 0xc040028e4306e2 0x20c019802d059e 0x2660068592807f 0xd0c0198d230059) (w 0x3c2d288d881b3 0xfac497881a8283 0xdc40a088f90cb2 0x1cfc7218a150e3a))) (q (q (w 0xb401982cf0092 0x14cc5c7417b908e 0x159432c85c710d2 0xdc40a088f90ca2) (w 0x18cc42386b10f26 0x2bc5d3881b07fe 0x390c37f895102f6 0xb416780490e7e)) (q (w 0x36447480830066 0x23d206cc0490e7e 0x50606c8049007e 0x345c53680df03b9) (w 0x32443138b110cea 0x37e25385650cb2 0x4040858bc714d9 0xfc019802d1662)))))) (q (q (q (q (q (w 0x50414680830092 0x3b40a4403f81b2 0x2e9c142862681b3 0x1b0c43d895101b2) (w 0x2094080814b1692 0x3b439c87031c2a 0xcc167890f1b76 0x3c472885d005a)) (q (w 0x33cc25380830092 0x189c06f869281b3 0x20142a1804901b2 0x83c64c40d98092) (w 0x19fc11a801a81bf 0x159425387010d56 0x51c1808673194a 0x20c016803305d2))) (q (q (w 0x33cc1f5401b807e 0x526006881d0283 0x5242d2814111a1 0xe2c1c480af001a) (w 0x2b84007802d0602 0xb416783650036 0x6e019803f01b2 0x36603189390eb5)) (q (w 0xcc04c85270981 0x506024873f005a 0x13fc4ec87951a79 0xd940168cf31b76) (w 0x211c05786330066 0x206a0a4c0490e7e 0x52467983eb0e32 0xb3c0a0884706ca)))) (q (q (q (w 0xcc024873f005a 0x6bc057401b8036 0x5061b2802d1a22 0x12447a81498066) (w 0x288c208417b8036 0x6c6319838b1ba2 0x1b2c0dd8b1b0195 0xabc15f87070f66)) (q (w 0x171c0f2844b05d6 0x2f8c5c7809b08aa 0xfc3fb82cf0546 0x159477d8d5b06ca) (w 0x17840d880af090e 0xcc02488f51922 0x3c46b802d0106 0xfe00d817b11d2))) (q (q (w 0x55440c83890e91 0x20c0168033007e 0xfe00d804911ea 0x26e3288a4f1a79) (w 0x235c01f85a511d5 0xca00dc00f0036 0xb42de809b06ca 0x39f4209403f8066)) (q (w 0x3c46c802d0036 0x4742d281490106 0x19ca057c00f0b4a 0x20c0a3802d0602) (w 0x1f7a08ec03305d2 0x94c0b28e2b08e2 0x24053825705ce 0x4401982e90092))))) (q (q (q (q (w 0x6c25b800f19d6 0x4601683010aca 0x2a32053c2310239 0x1d546b8854d0e6e) (w 0x17341cb83930f12 0x104c319825f0a0e 0x21ac0a488d9193e 0xc0400288df014e)) (q (w 0x6c089800f0066 0x27da0a4c02d0106 0xb4209825f0a0e 0xc1a0aac01b0106) (w 0x3244008820b0e5e 0xb3c243815510e2 0x2bc01681130066 0x46041801b0292))) (q (q (w 0x34f40e2836f0d7d 0x1b143618a151306 0x385c5af86e90296 0x349c2c38035158a) (w 0x3674183820b0526 0x3c01982cf0af6 0x20c00d8113096e 0x44c3978565005a)) (q (w 0x20c00d800d005a 0x16dc01f400f823a 0x3c0a088f8807f 0x2bc0198011007e) (w 0x21ea007c1490b66 0x44c01980a703c6 0x1cfc041801b005a 0x2372007c049001e)))) (q (q (q (w 0xaa008c00f0b8a 0x26145d6401b865a 0x1f62019cb71005b 0x14a4475403f8b1e) (w 0x2c946f54049903a 0x14b42918499010a 0x2eb440887ab1146 0x1c8c4ad885b0e6a)) (q (w 0x22bc5b8879f0f32 0x3c3168327114a 0x20e0328d1109fe 0x20c053cb6b1139) (w 0x20c1b2818e8107 0xb4684408380ca 0xb61b2800f1a52 0xb448881ab0a55))) (q (q (w 0x13fc0328083031e 0x63c1b281af1a22 0x63a016c08300ca 0x3c46e80830b8a) (w 0x194688802d11ce 0xe2c7678ba8805b 0xb6270802c8107 0x192057c63315d9)) (q (w 0xcc472a8c670b8a 0x3444473800f11ba 0xaa08ecb6b113a 0xc9c44e832d0022) (w 0x68a008cd1111ce 0x1ec45d489510e36 0x155c2c98e4f11ae 0x4439f868f068e))))))) (q (q (q (q (q (q (w 0xc9c196889d0056 0x239c41f802d0a86 0x171405340119a22 0x3c46e86d70056) (w 0x239c0088c6700ca 0x4743e940119a22 0x171477840118022 0x390436b802b0c5a)) (q (w 0x54c61d40a7801e 0x1a3c1a386af02b6 0xb42a180a70e7e 0x1554660402d8022) (w 0x914117835100a2 0xcc4007811b0356 0xb43f286af010e 0xd1a008c0111a22))) (q (q (w 0x288c6d6402d8d1e 0x1d22053c39110b6 0x3984452411d8716 0x107c25580b08283) (w 0x5261ea86e11936 0x7a20aac58f0ff5 0x21ba0a9c15b02a6 0x1904018415b910e)) (q (w 0x5ee52487288063 0x2e520c7c58f10e1 0x166443541af84f2 0x27ac71987c88363) (w 0x123437089408367 0x21e42f38c6f0926 0x14cc4ea80d6838b 0x129c69b89410c82)))) (q (q (q (w 0x20ac43d8e6710da 0x1ca4077820481af 0x15cc55080290bae 0xf546748565083e) (w 0x21e463784b9038a 0x77628782908053 0x1c220f1c955087d 0xd6443241ed81f2)) (q (w 0x28bc015836903fe 0x18246378dcf1332 0x1de44ad88750c0a 0x21e4312877f1382) (w 0x382c638422b801e 0x12ac30d8415083e 0x1f22117c3d5096a 0xa42f3423581e2))) (q (q (w 0x8e61ea88ce8053 0x250211dc8090e51 0x316c253894d13a2 0x89c1b2888a84ab) (w 0x42c5f642798c9a 0x27aa142c2790712 0xecc3e4871d054a 0xa161c48279050a)) (q (w 0xa363ae8cf51281 0x33c01b801f1af9 0x29040c3814b02a2 0x2722148caf90dba) (w 0x13cc4358143090e 0x345c3f58d3709fe 0x9e44f5883b01e2 0xad40e9429590f6))))) (q (q (q (q (w 0x1c8c35883b91746 0x30443af806100b6 0x2a3c24384ff0a9a 0x3c43a886710d6) (w 0xa8613c842b1a6e 0x21942be892f191d 0xa961d9837f028a 0x21f443583fb04a9)) (q (w 0x260c4e08b7115c6 0x13cc152871b0e42 0x32246dd87eb09fe 0xa8401580fd01f6) (w 0x20ac13c82950f92 0x3f6007887310f6 0x4044a4832313a5 0x52c606880d10ca))) (q (q (w 0x1df44e08e031c66 0xa56436871f0e42 0x27e43af85051819 0x6cc0d68af907ba) (w 0x51443281130702 0xecc1dc837f051e 0x1f243f584f3052a 0x9e44f580fb1912)) (q (w 0xac436887510ce 0x3f443d843b0543 0xa9e3998150854b 0x41c6cb801f15fd) (w 0x5446068a410222 0x1b143ab89f10296 0xaee279869f0286 0x1743d38c2b16a1)))) (q (q (q (w 0x219c3998aff10d6 0x2540dd876a8593 0x153423c80b50f4e 0x219c15782c91b2e) (w 0xd4217843b10ea 0x154086880d020e 0x84499824e816b 0xbb417984e90c22)) (q (w 0x253c50a895b0d3e 0x93e1b2871b0e3a 0xbb45d182d10de5 0x2d4164875f0d62) (w 0x10441dc82af051e 0x10bc0078873049e 0x10ec1b282bb0fd6 0x41c01a886710ea))) (q (q (w 0x374a05ac10d101a 0xee430882d1051e 0xbb422184e90822 0x285434f894f0e42) (w 0xd9436286c30d96 0x52c05a81508593 0x3e407687290592 0x21d443382bb0fd6)) (q (w 0xd9421d800f10e6 0x141413585d0816b 0x29040c3828f0a02 0x27c41d983b9181a) (w 0x1a7c0a1871d0eae 0x105c135c36509e6 0x1f2421d887510ce 0x21ec152886d016a)))))) (q (q (q (q (q (w 0x11040c540b581fa 0x50c3ab89f10a9e 0x1fac279826b0d3e 0x219c4f5827901e2) (w 0x203207ec87b10ea 0x14c4299887d1666 0x330c0958cf51282 0x21b44f584a71076)) (q (w 0x3f605a887b01fa 0x203442d83910371 0x33d427f89410a66 0x6e2135c4a714da) (w 0xa9642d83910a1e 0x3224432811d0055 0xa9440681370272 0x47613c826b0202))) (q (q (w 0x345c09c8c890ce5 0x5ea135c53b14da 0x219425380d50276 0x21f4135880d050a) (w 0x21ec07e80b5023a 0x129c08e887d051a 0xaa08ec0b510f6 0x25dc1bf817b927a)) (q (w 0xa142848bed10ca 0x9ae13c886d021a 0x24f443281810365 0x10840c0c3b306fe) (w 0x21b401582a1052a 0xa8c3f584d104f2 0x1e4a0d9c26b101a 0x7e424084850522)))) (q (q (q (w 0x1084142c71d0eae 0x13cc0d982bb0d3e 0x219c26882a30fd6 0x203413c886d10ea) (w 0x108c14241b384d6 0xa1627982bb0d3e 0xa360db818d0369 0xdfc1d38a4710c9)) (q (w 0x3b439480ab051a 0x219c14287eb01f2 0xa4629e845910ea 0x108c3f582950301) (w 0xa4401582a101f6 0x20340d9894108b2 0x60613c886d04d6 0x62c2a784410541))) (q (q (w 0x21d443384f3050a 0x1b144ca827910da 0x1a7a0d9caf90ebe 0x9ae36282c909de) (w 0x3ec21081b30fd5 0x219c135802b0542 0x21b4007887310ea 0x13bc56040fb84f2)) (q (w 0x18cc01582a1127a 0x9b416284428367 0xfb40108452850b 0x36cc4fc85e90d4a) (w 0x13bc12783b9050a 0x2e441c2838f09d2 0x252431981b30652 0x41c0c0886510fa))))) (q (q (q (q (w 0x54408081130222 0x21b413c80fb0296 0x3c439887510ce 0x21ec07e87c9023a) (w 0x14c420340b5816a 0x3c5a240fb8866 0x47629c894081fb 0x21ca0c0c2df0055)) (q (w 0x21c40d9c00f0b1e 0x110c76c82ec849f 0xa161d983b9051e 0xa4631a84e91551) (w 0xd8c56e860f15c1 0x31841338df8852b 0x9c61b082710772 0x1a92150c12b17b5))) (q (q (w 0x62c0878105003e 0x1b7431c814b02a2 0x942152c72315f2 0x52c15a833f0336) (w 0x1f14152839f0766 0x1b740c38af90e46 0x7cc015419b86d6 0xa9617482e683e7)) (q (w 0xaa15dc32f0055 0xba407f42c585fe 0x39e073802a81ff 0xaa077c0ef0055) (w 0xbf401540f381e6 0xb5618f802a8593 0xaa16bc2db0055 0x7ec01542db85ba)))) (q (q (q (w 0xb76174833883f7 0xcda16fc2e90665 0xba410242e585d2 0xb9e1bc802a840b) (w 0x38a175cb0b0055 0xdd401540e385d2 0x5160a2802a85df 0xaa17bc2e90c79)) (q (w 0x381c01542fb93fe 0xbfe32f802a85fb 0x8a181cd190055 0x2e34015402385d2) (w 0xe61748038860b 0xaa18fc2e91a05 0xba40ac43239412 0xca617489fc82b3))) (q (q (w 0x231a0ffc1ff0055 0x854015432d85d2 0xcbe1748408842b 0x81a199ce770055) (w 0x1b04015420785d2 0x8e617482388057 0x23b2174c59b10d9 0x163c47543378b32)) (q (w 0x1a1c07086848673 0x191c16d862081c3 0xcee69a87b685b7 0xd06534869f0e39) (w 0xd0e32682270d3d 0x1cd20aec48d02b9 0xd1e1b282bf0692 0x105420f804705f5)))))))) (q (q (q (q (q (q (q (w 0x3546618b068693 0x1f4429384a719e6 0xd4607c88e0869f 0xc3211cc2390bcd) (w 0x1c6c38f894f0efa 0xecc5fb8db2861b 0x141c37a8b0f061a 0x2bfa186c4f109d6)) (q (w 0xe14379871512de 0xecc5fb82b100be 0x141c186820d0e1a 0xc361c4823680bf) (w 0xd6650a895b1101 0x10541978027078d 0xf540a484ab0162 0x10b2058c6e11936))) (q (q (w 0x4ca1b4c0f901da 0x1ca00bc0171a6e 0x5c2538be919e6 0x4ce2c7890c802f) (w 0x4f417c82870995 0x5209ec9dd0872 0x561fd89891652 0x4f2143c57b1d75)) (q (w 0x5e69b8017094e 0x3544c482f90031 0x1d9c03940199a6e 0x292407f40d59a96) (w 0x129c00c801701aa 0xf140958014802f 0x3d40748a2b096a 0x5669b84a7028e)))) (q (q (q (w 0x3e4076843900e5 0x34dc2538015002e 0x33d417c820e802b 0x339a00bc4a71932) (w 0x12d200cc2cf06c6 0x18b41648a890c36 0xe542b940d587aa 0x8f430d841f0836)) (q (w 0x14ac10384e3096a 0x35606a83d50c5a 0x23b2095cbcf13f1 0x16b4479800f05d2) (w 0x163c476413d91e6 0x774312423d801e 0x1524282852083bb 0x21b443782270fd6))) (q (q (w 0x335c03e877285d3 0x13cc34f42f981d2 0x119c0bc436f86e2 0xf542b9841b089a) (w 0x335c03e84a90c36 0x1f664d82f901d2 0x1e3a17cc48f1731 0x12a40bc4375945a)) (q (w 0x1d45cc41798956 0xff420c43798862 0x38246d081aa8727 0x23321cac37f074a) (w 0x141c4af439781de 0x1bc6a843ab8c66 0xec60108922875b 0x245c1e1c59b10f1))))) (q (q (q (q (w 0xbe603782f8878f 0xf264a789831399 0xf5417bc2f70969 0x1fa411880f91116) (w 0x1f3a1e5c0ed01f2 0x1c841b18a690e6a 0x200c02a81510d96 0xf3603e87e10796)) (q (w 0x21e403f80ef0fd1 0x1c7c3be806287a3 0x60c35e80b880c7 0x1cd40a880d90d92) (w 0x18e15e848b00c6 0xe5a05ccbef14d1 0x18c3dd807900de 0xf2c401805507a2))) (q (q (w 0x18e1e6807d0fc2 0xd22037cd3f11e5 0xf5466b802701fe 0x1b840ae83cb00fa) (w 0xf5454a80631202 0x1d9c0778072804f 0x3660ae834880c7 0x60e1ea8cd70dc2)) (q (w 0x12845198cf11155 0x1d7c6774397896a 0x1441cb43cb8e42 0x34fc47983d5009e) (w 0xbec1f2807d0fc2 0x9c1ea841b19ae 0x1b2c57c83ca80a3 0x38cc72481ad05f7)))) (q (q (q (w 0x247446588ab0226 0xb541e143978fc2 0x200c6748917072e 0x1f4028888b0592) (w 0x2402028cd3f11e6 0x9c66b80510292 0x1b840ae841e80a3 0xe5e01383d51202)) (q (w 0xf2e4af860d136d 0x1a5c07085f116d9 0x13fc28488231bea 0x150c1d5892b0796) (w 0x200a070c3e51252 0xff407084f30d52 0x15cc1408e0f0b8e 0x335c2b28ce91542))) (q (q (w 0x23cc494802707aa 0x3861e383971a7e 0x24a450a895b1041 0x24521d5c3d500a2) (w 0x1d5c0a8814b0762 0x247446583ab0d8a 0xe5c69f88f31252 0x31521d8c07d0fc2)) (q (w 0x7dc7148799072a 0x15cc6768e5d0756 0xe5c49483d519ae 0xbca070c0e11a7e) (w 0x247446583651106 0x23cc494839700a2 0x3842e383b11a7e 0x44c1678f3281c3)))))) (q (q (q (q (q (w 0x1441d880e11156 0x34fc479807d0fc2 0x1424086894481c3 0xeae23c8cfe872b) (w 0x9c1ca83e51aca 0x34fc47980e11046 0x38603e87e1072e 0x2a0c77c81950cc1)) (q (w 0x38e410d80a90746 0x150c0138cd70d2a 0x2a610f80e1072e 0x5bc30e8ab70751) (w 0x87c054863f069a 0x44c08688ab1046 0x1f43f08cd70202 0x33fa054c0e1096e))) (q (q (w 0x2be41f2875f1ad2 0x9c054814b128a 0x23341cb807d0fc2 0x245c1e1801d01da) (w 0x1f407080510046 0x65637c859e8153 0x33fc1f2898d0975 0x253c3af854d08f2)) (q (w 0x1b143618af9142a 0x86e0288397004e 0x1b540b5833f0765 0x6140c5859f09ae) (w 0x28544f889c10e3a 0x7c1b182f30e0e 0x86c70181510042 0x200c001891d1196)))) (q (q (q (w 0x1441cb87e10152 0x265c0c3400380fa 0x38ca10dc5490153 0x9417942fb85f6) (w 0x6164ca8a15030a 0x544010801f146d 0x6dc0b081850d8a 0x38a459183a7197e)) (q (w 0x232c1b182fb1156 0x144011801d123a 0x141427f807d0fc2 0x18fc28488230a02) (w 0xe5c00185071256 0x2dc3dd439581c2 0xde422382af091e 0x2840f4854f048e))) (q (q (w 0x1aec21d848310f2 0x37a466c820b0422 0x44c4ab8387060e 0x335c45582e5059e) (w 0x9c48e88cb07aa 0x8c48b8001003a 0x1d3407685010a0a 0x2544284882309fe)) (q (w 0x1d7c36486bd0d86 0x1b1450a844315f2 0xe5440186cb0e42 0x1f841cb80e10006) (w 0xa32000c05100fa 0x38a459183a7197e 0x38ca050c0e10c7e 0x200c05088ab0002))))) (q (q (q (q (w 0x141c411892b072a 0x8c00184ff0a12 0x1f8400e80e1072e 0x6037805100fa) (w 0x129406986d302cd 0x36d41c081151bd2 0x3924167895705f6 0x1b0c4a7850b12a2)) (q (w 0x285436587210886 0x29ea001c14b0d8a 0x33244118d65087a 0x1d7c724864d1006) (w 0x1b0c4a7850b15f2 0x40400188ab0296 0x23cc0708023122e 0x1441cb80011a7e))) (q (q (w 0x232c03e87e1123a 0xbcc5348ce280df 0x1bc5b98363161e 0x247446585690886) (w 0x285448b8e490002 0x1d7c36587210d8a 0x1b0c4a7850b15f2 0x8c08083970296)) (q (w 0x1f43f080e100a2 0x7a2037cd3f11e6 0x174c75a40b7891e 0x333c49b82af0f76) (w 0x38407683b3076e 0x1f45a787e081a7 0x37ec39a87ba822b 0x5bc72d828b0376)))) (q (q (q (w 0x41c08986a51156 0x34c1bf81150222 0x24744658cd70c7e 0x34fc47980230002) (w 0x1f84028871b00de 0x34e070874d00fa 0x22ac1298b030f75 0x141c25e8e3915fa)) (q (w 0x335c069892b0d2a 0x8c48b83970a86 0x1f840288d3f11e6 0x3843aa806f00fa) (w 0x34c701882281a7 0x1f843618d3f11e6 0x44441e40d380fa 0x52c0a88a690e6a))) (q (q (w 0x102c069880306c6 0x1f8400080511196 0x1c6c69f88f300fa 0x178c1e440d38d86) (w 0x325c0f841158a0e 0x28543af82f316e6 0x1b1457c82bd0572 0x59e1b1814b098a)) (q (w 0x45449580f90141 0x253c28581671006 0x8c48b8e4901a6 0x469f88f301c2) (w 0x1f8448e8051072e 0x2862b488cb00fa 0x19b46c184831ac9 0x28441185091296))))))) (q (q (q (q (q (q (w 0x232c28580031156 0x245c1cb8001123a 0x34fc47980e10046 0x1f8402880d3129e) (w 0x2a45b9400380fa 0x166c03440a189e2 0x86c2758b7b1822 0xd8c05980a11b2e)) (q (w 0x232c0c6880303a2 0x5843f08543123a 0xe9c65f8e5b036e 0xe5c205863f1646) (w 0x3840288023122e 0x22ac57f892300de 0x1ad408688230226 0x232c00081070d32))) (q (q (w 0x34fc47980030222 0x1c82037c07d0fc2 0x178c1258cdb154a 0x1bc49585070143) (w 0x44408389230d4a 0x232c06989830006 0x245c1cb8001123a 0x14469f88f30046)) (q (w 0xe03e87e101c2 0x10a449b8a971265 0x208c71b843b0ba6 0x1d7c358863f021a) (w 0x19b43538b7b0a9a 0x8c48b86170002 0x247446580e100a2 0x34fc479807d0fc2)))) (q (q (q (w 0x52c00184ff072e 0x2dec2a6875f15f2 0x433686a7123a 0x8c48b86171196) (w 0x23cc00184ff01c2 0x1f8402883971a7e 0xc84034406f80fa 0x15342398c110ebe)) (q (w 0x38dc2e989370756 0x342c25d882307ca 0x24ac31f806f0946 0x9c48e840b0142) (w 0x1ad435286a71306 0x232c000866d0d32 0x8c48b894f0c2e 0xc27f80e100a2))) (q (q (w 0x1f841cb8d3f11e6 0x13440f4406980fa 0x19340bf84570de2 0x52c491859e80df) (w 0x33fc237806f1006 0x4013891d1196 0x35c42a486c301c2 0x11f423c8afd0f76)) (q (w 0x1f8403487550a9a 0x13fc69f88f300fa 0xba2000c3970006 0x1dfc391895b1382) (w 0x21e431287810ef2 0x21bc433887b016a 0x3bc03c80728007 0x358436783ad018a))))) (q (q (q (q (w 0xd8c1578c0905fe 0xedc23587a706a6 0x30e41d08ccf0766 0x318c67c8cbf06fe) (w 0xec43c800f1056 0xd8c07b87c8804f 0x15f443e83b3097a 0x3c4398865004e)) (q (w 0x5ea013c03b10f2 0x1ac408a81011316 0x1d7c3aa837f0c1e 0x178c2a482031342) (w 0xdfc4da832280d3 0xd5c0ca406f99f2 0xecc13482b51382 0x39fc1c8851b0f3a))) (q (q (w 0x21d4037887d0bc6 0x21e4007887310ce 0x27a037c5090076 0x130c37183ed07de) (w 0x39fc4b980c30f3e 0x1e61c481170bc6 0x1aec03c89a710f9 0xd9c15f82b50dee)) (q (w 0x21944978d1506ae 0x21d4406850900de 0xec43c800f10e6 0x21ec279800280df) (w 0xbb2001c54302fe 0x1e616e83650d66 0x156204fc0151d3d 0xf5419540a18386)))) (q (q (q (w 0xa474f8c6f038a 0x27c436803b0c46 0x153411588728053 0x1dfc4e085070b2e) (w 0xa44378e670c4a 0x141423e854c813f 0xe9c03c888a8153 0x434089880d10ca)) (q (w 0x188c0a581470202 0x1e043588af91cce 0xc3f5887d0c4a 0xa443784b7013e) (w 0x12242a640798076 0x1fac03c8234813f 0x21bc25b803b0006 0xdbc43740038052))) (q (q (w 0x132203ccce10052 0x2034432853b0272 0x7b2059cbd50702 0xc43684a71986) (w 0x13fc1488d9e818b 0x9c405986f9018a 0x270420883b9051e 0x18943c0877f0e46)) (q (w 0x1e43f58ce1142a 0x219c43a887d06ca 0x21b4253802910de 0x2f4409540798006) (w 0x28bc27784e904da 0xd945678c611776 0x260c3c087230c66 0x18943bf89c10eee)))))) (q (q (q (q (q (w 0x21bc43a88670167 0x47203cc0790052 0x1e444540c58a66 0x7e422e8c0c80f3) (w 0x1e043bf87231382 0x194c31a862510be 0x1e43f5822709e6 0x1934014886f10ce)) (q (w 0x14c4018407986ea 0x20ac12a83fb17c2 0x3a7c03c887b13a2 0x34e001886d094e) (w 0x21bc433887503b9 0xa6069887d0052 0x35c4ea83f30475 0x2924014880d018a))) (q (q (w 0x129c03c8e9f13a2 0x21c2001c00310da 0x3c439858f1a7e 0x21e2014c00310f2) (w 0xa403cc00301fa 0xbb4068816a8053 0xe1460d81870da6 0x1e644f88db31b32)) (q (w 0xd0c0a187c51502 0xa4436886710ea 0x21e400788730bc6 0xee2062c7eb0006) (w 0x1e6439183590c0e 0x145c34e80d18f3e 0x366472140d38c66 0x34c1b9824d05a2)))) (q (q (q (w 0x2fac432802b018a 0x21b443388750fd6 0x21cc2f186330052 0x3160018879001e) (w 0xc2c2cc880b10d5 0x21e4007887315da 0x1bba06bc6330006 0x35c2e780d11836)) (q (w 0x5fc2a1886710ea 0x21cc014886d01a6 0x3460018879001e 0x1ac46cc87930e6d) (w 0x306c6d840fd8c66 0xb443cc838f01ae 0x344176869f1502 0x21cc2f180fd01a6))) (q (q (w 0x21e4014886d001e 0xac43a88670006 0xc43c8199018a 0x34416f888a81a3) (w 0x21e40cc862d018a 0x171407b40c58006 0x3c439811b10ca 0x9e4062800310f2)) (q (w 0xc43c854302b6 0x155c0ae81b0818b 0x314032868f005a 0xc43c800f10e6) (w 0x155c0ae8b4480cb 0x21e4007868f005a 0x1a3443e402d8006 0x12641138557014e))))) (q (q (q (q (w 0x21ec00788731016 0x1a3412c8152818b 0x3141858b6910fa 0x3c016887b00f2) (w 0xc43c802910da 0x62016c065101a 0x2d2032c389022e 0x21e4016886f134e)) (q (w 0xad42fc40c58006 0x5f41b38357015a 0x1d542a6847d0dea 0x299c12540d18e36) (w 0x24cc0bd86f506c6 0x404307860d06fe 0x260c1e4869d0cde 0x13c427580d1129e))) (q (q (w 0x12f443285e300d2 0x3c439886710ea 0xc43c802910da 0xc43c894910fe) (w 0x21f4016886f0052 0x9c0374069818a 0x21cc63c879f0e46 0x21f405a886d001e)) (q (w 0xb443780291292 0x21e406280690afa 0x1a620b80278006 0x219403484bd0f91) (w 0xa4436800f10e6 0x21bc05a815710fa 0x20ac0018879005a 0xc1278878805b)))) (q (q (q (w 0xf5417b802a80d3 0x166443580f900d2 0x21cc01387eb005a 0x9e0018879001e) (w 0x21e41ea82070055 0x364437402d8006 0xb443284bd0106 0x269c27187c910fa)) (q (w 0x21cc41583d500fa 0x13fc014886d001e 0x63c0018879004e 0xc43c800f10e6) (w 0x189c43c402980f2 0x1544117402d8006 0xa405a886f005a 0x9e013800310f2))) (q (q (w 0xa600181b310f1 0xa443880270361 0xc43c800f10e6 0x9e1338aae8007) (w 0xa625681751469 0xb655e803d12f5 0x78a01ec0ab00a5 0x1f6a029c45d06ca)) (q (w 0x14b42af40698b36 0x1e62708e9880df 0x2142016c02d1b5d 0x118203cc0790b52) (w 0x1a2c4eb85d31ca6 0xa0c0ef8ec48157 0x32406084971c62 0xd8c687892a816b))))))))) (q (q (q (q (q (q (q (q (w 0x27b40788803018b 0x2164055807881a3 0x35e0df834a81a7 0xee415782bf0f76) (w 0x34c1768a150e3a 0xb3c032882301a2 0x3d407488cd0816 0x12dc078880306c6)) (q (w 0xaf400140d193da 0xecc1dc837f1416 0x25c29f8ec881a7 0x6fc051888f0082) (w 0x15343dd847900d6 0x35d42838823013e 0xd8c42c84b71256 0x10648087851006))) (q (q (w 0x1ae3d28f130d9d 0xe9c50582390d9d 0x1042438c811046 0x27b420587211382) (w 0x22ac07488cd01e2 0x34c48080f501a2 0x200c1b180e9119a 0x34445589ed01e2)) (q (w 0xe4046404181ea 0x1042a189ed0073 0x1a2c055806a811b 0x21642058041011a) (w 0x3d406888ab0f0a 0x1dc03688cc8083 0xabc15e80c10006 0x49c02088f280d7)))) (q (q (q (w 0x2366ee86248083 0x286c69c86651d4d 0xbf400140978cce 0x16bc0fb8188813f) (w 0xe9450d8d391d4e 0x25e3e380970fca 0x2ae35585f71799 0x1622068c38b1bb9)) (q (w 0x140a069c5871cb2 0x52c240806116f2 0x36636589c102a2 0x3a3c1098eb303d1) (w 0x4fa08bc6890c7e 0x5140bd8073025e 0x23b406a8338823b 0x23b42cc88d7001e))) (q (q (w 0x1c8c0fa40d5801e 0x27043bc895b0f02 0x11c53941278efe 0x4be12480028257) (w 0x381209cc1fb0005 0x1f447c413f9086 0x54e2d88900828b 0xa0adc0011219)) (q (w 0x235432e407180e2 0x59e2cc88d882c3 0x22720b7c5990fe9 0xa0bac8a300fa) (w 0x1952008c0110b4e 0x246a0bdc37109e6 0x1664471417d8b32 0x63612280028313))))) (q (q (q (q (w 0x4fe25b81d7027d 0x63e1c3838110ed 0x129c69b803117c1 0x7bc330403187f6) (w 0x110c14781d28363 0xdc39186b10766 0x337c5e28a2f0f02 0x25ea0d9c3630c4a)) (q (w 0x16bc48b41b7867a 0xec3fb41c58b32 0x74e5b5800283a3 0x129c6618cf3160d) (w 0x77e01d889e83af 0x78e298853703d1 0x1de4636895b1c45 0xec39c8625058e))) (q (q (w 0x3c54741ed878a 0x7d62de832c83e3 0x1ba0fdc1bb19a9 0x2fc45f406f8386) (w 0x4860068120817f 0xd620a4ccd70291 0x18cc426420386ca 0x8462458472840f)) (q (w 0x18bc109c3310005 0x8ae1618002844f 0xa0f9c1f30005 0xb04001422f864e) (w 0x2060408002846b 0xa042c0850005 0x1ec0014087810e 0x1de03b800280f7)))) (q (q (q (w 0xa036c06d0005 0xc94001407580ea 0x8ee16a80028473 0xa10cc2190005) (w 0x88c001421d843a 0x88611080028447 0xa0fbc1f70005 0x1fc00141fd83fa)) (q (w 0x87e10f800280ff 0xa00dc01b0005 0x8fc00142418482 0x9161238002847f) (w 0x812001c2430005 0x8c416e42058462 0x90e1b2826a8463 0x812123c1390aed))) (q (q (w 0x8162bb85730502 0x106a124c2130c59 0x183c429424d810e 0x2ca127c4db0c4a) (w 0x49a059c6250ef6 0x11743bc895b12aa 0x49e3bf89c10a9e 0x30606080a30eb1)) (q (w 0x16c411083fd02c9 0x9564e78baf1186 0x8e403d8e1b00e5 0x12ac0448db684b3) (w 0x2a84039842f0f16 0x33a41ea81fd03ee 0x16c40b285650b0e 0x2264e7885d175e)))))) (q (q (q (q (q (w 0x9a611c80870319 0x3a52044c0891185 0x6cc66f87810042 0x222010c3630c4a) (w 0x2fe2044c22104aa 0x11f428641b397b6 0x9ae110824484ab 0xd42136ca670c71)) (q (w 0x1ca13cc4a717d2 0xa0e6d5815f0252 0x1f8a145c69b0fa5 0x187430f428d8076) (w 0x40418d831906fe 0x260c4a782210bea 0xb0e1c88ddc8583 0x174c55d81f717e9))) (q (q (w 0xa7c61a8072858f 0x34842b285f708d6 0x4a4407429f87f2 0x48e091867c85ab) (w 0xb7603f807500e5 0x236416fc59911f5 0x240417bc00f05d3 0x3c2c788fa85fb)) (q (w 0xc1e0b1818685ff 0x278c2ce807d11b1 0xff4111858a8617 0xc8e75189008643) (w 0x7f62b281fd14bd 0xa0a192ca4902b1 0x1a4c317428381ea 0x81630d8204864f)))) (q (q (q (w 0x4aa196c4a718e9 0x88412c412b8086 0xc64509824484b3 0x86413143318636) (w 0xe94170831b067b 0x87c03943438fe6 0xd2e4d989b105c6 0x3c47d85950289)) (q (w 0x23ec1248e4b0492 0xc2c4804145801e 0x206a185c57b028a 0x18941618ddd0b7e) (w 0x3dc47d82210472 0x12dc42589030616 0x17b2161c1451202 0x51448082c300fa))) (q (q (w 0x240416185ab11f2 0x34431242c3828a 0x212c48182c31142 0x3460a28901096e) (w 0x91c0738da703d9 0x17842da856503fa 0x1f446c80d11ba2 0x260c18588fb0c66)) (q (w 0xb0c45086250eee 0x240425b884b1206 0x5144808ea3028a 0x39e0a2815281a3) (w 0x5920a9c35d0819 0x181c4cc41ed8442 0x12dc4258903049e 0x4ba127c1451202))))) (q (q (q (q (w 0x20415788a10472 0x1ac453282bf0f6a 0x212c48186250f02 0x7940a28901096e) (w 0x1e02161c0e7049e 0x240c185c62505ea 0x12dc0a289011096 0x18340808b4686a3)) (q (w 0x99421383430c62 0x206c00e893086af 0x4a408f81250ea6 0x3234340401d91fa) (w 0x94c30c82210d06 0x741a183170636 0xd44450823906ae 0x93c1618c0106fe))) (q (q (w 0x1c8c4ad894f01ce 0x18943c087790eee 0x240c0688905108e 0x12dc480884b0d2e) (w 0x24042d180f7028a 0x1b4620401d828a 0x1cc115809301a3 0x39e0dd80ed1606)) (q (w 0x1d4094c3310319 0x81425a4145843e 0x14b40f4420587aa 0x7dc2ba424f9e16) (w 0x1ec03942538baa 0x1ee171807180e2 0x8fa161c1f305d5 0x3252198c21f00da)))) (q (q (q (w 0xd5e08483518d4a 0x8ec10f813b0665 0x8ec17382c28277 0xb9e00e88e88587) (w 0xd42199cf030851 0xd4618080051702 0x7a21acc1f51241 0x4221aec4970922)) (q (w 0x31621b9c2b900c2 0x9dc11f437588fa 0x82c001423f8626 0xa24226849a8417) (w 0x32e04980cb1ada 0x4a2144c2e70fad 0x884096823904b2 0x4fa096c5650556))) (q (q (w 0xfe4043824d07b2 0x369a12ccd070446 0x88c00142e78be2 0x1b409b8dde8627) (w 0x32e21bcc4030446 0x2a66288b730152 0x34c023804f0251 0x11e110856502ca)) (q (w 0x275a027c565156d 0x1dc03940d38ba6 0xc4263406d80da 0x342538d3703c6) (w 0x596081835680ef 0x49a1abcd3f1d75 0x27041b58c0d09e6 0x25406841278efe))))))) (q (q (q (q (q (q (w 0x25607c81e900e6 0x28d406dc0db03d1 0x159431f8cad01c6 0x83c3768576870b) (w 0x139c0718cac871f 0x1594253838f0c8a 0x22fc2b28a8500b2 0x38e502884f17f6)) (q (w 0x133c18e84030f51 0x15fa1c7c2210fda 0x161c039867b05c6 0x15943f6838f0556) (w 0x38c11088bf03fa 0x38e4278bfb094e 0x60403982231b25 0x15dc1078645195a))) (q (q (w 0x7f409c8565150a 0x213c5fd80e3117e 0x3b450040e3894e 0x38a0c0c00d01f2) (w 0x341a740e38b62 0x12d41ed88be85c7 0x14dc29881e9094e 0x954183434f81c6)) (q (w 0x50c1c6875713e2 0x13cc1b282950d3e 0x1fc1b48158860f 0xfe45ed841b009a) (w 0xd3a026c00d079e 0x14c40f484a713a2 0x7a203fc0e30a6e 0x374407540e396fe)))) (q (q (q (w 0xcf21a7c5bd0b72 0xc5c18d826505c2 0xcf612487cc84cb 0xda639186b10885) (w 0x1dd21c7c6190cc5 0x14ec5bf8bd9058e 0x342b28a850c7e 0x98c32481e8872b)) (q (w 0x2a141298ee5058e 0x7a21cbc00d0aca 0x1a542328a850052 0x94c71c82c704c6) (w 0x1e82014c00d0aca 0x42c02542c7810a 0x372473c404b8a1e 0x1c8c64a838d0d46))) (q (q (w 0x7121d0c3750ebe 0xe844118e99072a 0x13ec3a587510e4e 0x24740bf864d0de2) (w 0xe5603b88e31196 0x7142b28a850709 0x238c25383011d32 0x7121c2c46500ee)) (q (w 0xe144558e99072e 0x1dc47183950876 0x2a1406d43859256 0x134474c81c50aca) (w 0x24ac03b88e3070a 0x6de27f81b681b7 0x2df46a1838b0202 0x58450088ab0c62))))) (q (q (q (q (w 0x3e4354827901da 0xe1600684a70002 0x8742c484030d51 0x3a640e285650052) (w 0x199c34a838511c6 0x38a014c54301b6 0x246a06dc81708de 0x16643e940e38db6)) (q (w 0x1c4c1a8421d8fb6 0x1d7c030838b0e46 0x15346088913114a 0x36a1cac4870b32) (w 0x236c0d7870f07b6 0x237444e858f0bc6 0x3c4253821d072a 0x17746f840db89fe))) (q (q (w 0x894152825704ba 0x107423481e90c82 0x34dc69f83fb1862 0xd409580e301b6) (w 0x269c35480ed045e 0x3c2c98c990c5a 0x1c82014c00d0052 0x52a01ac3e901b2)) (q (w 0x2be41b489b50212 0x208c3af80610e46 0x13fc29d854d1822 0x20e206cc8cb123a) (w 0x36e3918af90d62 0xb4439983330b85 0xcca084cb0f05a6 0x8965f684c50706)))) (q (q (q (w 0xf0435c80cf011d 0x1b741b4824b0296 0x16c030872315f2 0x39942a68c110ebe) (w 0x22aa02dc48706c6 0x16c01a84ff0e2e 0xd8c465891d11c6 0x163c0ad88e2806b)) (q (w 0x5ca047c917038a 0x3644954173894e 0x1e0c4718035090e 0x5cc3f0815917b6) (w 0x13c42538a49011e 0xd600680291006 0x3660f48c3117fd 0xcb467a8d371a7e))) (q (q (w 0x129c0ac832f01fe 0x3c2538a490492 0x2792014c029006a 0x40c15340358216) (w 0x270436f8b0f17da 0x104438f87210efa 0x3c43f0425786ca 0x13fc700844a84bb)) (q (w 0xdd42a68db10666 0xc7407c8a7e854b 0x1ac40478221180a 0xe0c45582a50ebe) (w 0x24ac1bf8389071a 0x232c48e8d7504ae 0x238c12e848706ca 0x1eec1bc807284af)))))) (q (q (q (q (q (w 0x97627f821101f2 0x129c12e8d2b0eb1 0x95c411808f01da 0x113c455425786ca) (w 0x9760c08a7314fe 0x2f6c4958033122d 0x1d045dc84ff0a76 0x3e4486825d1046)) (q (w 0x200c34b825701c2 0x13cc1b284ef09d2 0x95e01485431252 0x8bc3f686790c55) (w 0x14dc1078141054b 0x3c071800f01f6 0x32642c984a71492 0x129c3548d1d001a))) (q (q (w 0x207c2cc8816854f 0xd94007844f05a7 0xa9c59982d2863b 0x150c25f800f063a) (w 0xcb2153c00d0b26 0x1fbc3f682a5043e 0x1f9c6ba844f100e 0xcc3fd42a5801e)) (q (w 0x14e42998807041e 0xa9c3fe82a50a76 0x129c5248c99001e 0x341b2859309fe) (w 0xf3c0f18692854b 0x13cc15242a78c4e 0x150c2c98c99054e 0x27447242a5801a)))) (q (q (q (w 0x326415382a5013b 0x3400785430b26 0xd61678034854b 0xa612b80290549) (w 0x341bf82651b65 0x98c170831684af 0x18b2132c00d1c12 0x2ee40d942a59696)) (q (w 0x3e4486825d1046 0x19344018c8701c2 0x83c37541b386ca 0x237447380fb0a6e) (w 0x13fc0078b331dbe 0x97476f881684bb 0x342c98c9909fe 0x242445e828484bb))) (q (q (w 0x1b2c0f58a150e42 0x54458e847b0d8a 0x23720f5c0671dae 0x14cc10781eb0dd6) (w 0x164c64c84ff0a72 0x974006800f06ca 0x13cc27784e90366 0x3b43e541eb8052)) (q (w 0x2ccc2278807115e 0x7a212ec4a706ca 0x305c61482858a66 0x34fc1e781e304ba) (w 0x129c2c98c991492 0x6cc0f5800d001e 0x1f6a0f5c02909e6 0x1f9212ec7fd01e2))))) (q (q (q (q (w 0x14e44b542098412 0x1f0c07887e685a7 0x78c1048b3305a6 0x9742ca8b7707b6) (w 0x3400785931932 0xa427981b303d6 0x7ae03b8c868367 0x2b7a104cc870051)) (q (w 0x22ac08082cf12e2 0x413c8bdb121a 0x13fc0f5892b0412 0x200c0d989290052) (w 0x2fec64341b3922e 0x6ce01489170366 0x7ae0d989930051 0x6cc0f580011351))) (q (q (w 0x19c05c41b38052 0x2f6a033c36311c6 0x129c0a38067064a 0xa40d98b5b02fe) (w 0x29240b98b5a80cf 0x19c3f08029094e 0x1a2475981e280cf 0x2e6006863f02ae)) (q (w 0x19c0078a430051 0x3c69f8c248367 0x19e03380290366 0x18fc34480b902c1) (w 0x46c45140b9894e 0x19c2cd802882c3 0x19e12d88fa8053 0xb4c15e85e31109)))) (q (q (q (w 0x241427f868f11f2 0x326405c86270d1e 0x3400780670b26 0x3c2ca80668367) (w 0xd445041b38366 0x23f43eb822f073a 0x1384316881b120a 0x79a0f5c4ff05a6)) (q (w 0x326405c81eb0b1e 0x3400780670b26 0x13e439381b301e2 0x19e0bf80290c9a) (w 0xbf2024c4d90091 0xd9402440b9854e 0x136440f404989fe 0x13fc1b280490066))) (q (q (w 0x149c294820f01c6 0x326405c85250a3e 0x1cfc00784b70b26 0xce0148067001a) (w 0x1b4039802f0195 0x6ec0cb80d102da 0x126049822b06f6 0x19e11780a71021)) (q (w 0x33d469f83cf01b1 0xcbc0ac80ff065a 0x3c2538c991492 0x94c10c82648127) (w 0x24a053cf0f0636 0xe445a940338066 0xb4c0f1881b120a 0x23ec2ca88f907b6)))))))) (q (q (q (q (q (q (w 0x92427f8335001e 0x24e00685931932 0x149428f820f120d 0x166c2c98c990b4e) (w 0x2e60068093001e 0x1cc2a9807118f5 0x164c524862901d2 0x2e40068213094e)) (q (w 0xce01480330126 0xb3c1c5839d19cd 0x330c455810109fe 0x1cc25787271c2a) (w 0x193467980ed09f2 0xcc253817f123a 0x5c09940938052 0x71200bccf30fda))) (q (q (w 0x238c171892b0126 0xcc0148901002a 0x2e61ed84388127 0x3e40768c9900e6) (w 0xafc05785c9121a 0x199c34880450f76 0x24a40148901094e 0x1aa2022c0330126)) (q (w 0x129c022892b1cbe 0x11601980291202 0xee40a5837302a1 0x24e38e86c50766) (w 0x14a449584d91045 0x200c1b184ff0a4e 0x22ac6c38328815f 0x22aa065c823061a)))) (q (q (q (w 0x32c40181e104ea 0x240402280af1006 0x1f42065c0330052 0x32c49584a7064a) (w 0xcc02280291202 0x184c335808e8053 0xcc0148045894e 0xce2cd8c248053)) (q (w 0x1aa2065c59b11f5 0x1ca068c5650556 0x3662538d2b03fa 0x38e28f852501bd) (w 0x3fe2538cc30d51 0x4ce25380f90e2d 0x5ec47185c902b5 0x1ac43ab879315c6))) (q (q (w 0x56e1b88d3d0d3e 0x2fec5cd85330099 0x5b652c8d3c809b 0x1eec52284891659) (w 0x2be4666419791c6 0xe1c08781050e46 0x2b8c22f8d910ebe 0x1dc06241b3890e)) (q (w 0x6cc471815b1252 0x232c48e802906c6 0x18439d40c58fc2 0xda40a8814d020a) (w 0x2be439184871b22 0xd42082cae30ebe 0x43e1c58af5021e 0x2474014810511c5))))) (q (q (q (q (w 0xe120a6c9011196 0x56e03b892b0d2a 0x17246fb82f50f25 0x4486815b1252) (w 0x314401814d0052 0x398a062c9010fc2 0x544147833f019e 0x110c0c383b91b22)) (q (w 0x2832067c3630766 0x14e404a823506ee 0x6ec5bf80490026 0xd945674013801a) (w 0x40c41180131252 0x92c34a86a5019a 0x1c8c465891d0cce 0x2b8c3ab895b0ebe))) (q (q (w 0x4e014890111c6 0x3429d80f901cd 0x1240b288228093 0xdc03080131256) (w 0x36441b481510202 0x1b740678803032e 0x1d7c3918af90d62 0x2404471848715c6)) (q (w 0x22ac014891d1196 0xde026808e8027 0x1dc494819b04fd 0xdc4118b191256) (w 0x24740148001121a 0x200a01bc7e11196 0x22ac009803704f2 0x4e48087e1018a)))) (q (q (q (w 0xecc2a484811805 0x2854390875f0886 0xd8c36286cb15f2 0x1524029854e806f) (w 0x2be44ad87210ebe 0x2e0a024c6c50d96 0x321c009404d8002 0x1d62009c013009a)) (q (w 0x13625380ed17d2 0x3fa029ce310ac1 0x34131406181c6 0x3160068376812b) (w 0x226a066c00d05dd 0x3450640e7801a 0x40e006878281ff 0xc120a6c00d1c11))) (q (q (w 0x34743415b801a 0x65e006886882cb 0x9da0d9c00d1be9 0x3405841e1801a) (w 0x78e00683488163 0x28020abc00d02ad 0x3401841eb801a 0x75e00681d68063)) (q (w 0x1392104c00d047d 0x341a1420f801a 0x866171892a801b 0x33cc0ac80af0991) (w 0x4a057c013094e 0x350a030c0af00c2 0x42c49b8631036e 0x5661c887e11a1e)))))) (q (q (w 0x22ac2578017122d 0x644775882302b2 0x326407686a918a6 0x2bc00984a719e6) (w 0x5e009821900c2 0x22ac72f8a9b02d9 0xa407181330d52 0x3a6400984a706ca)) (q (w 0x238c05780171252 0x5ca009c013002a 0x1c200bc4a71492 0x1f4486406181d2) (w 0x15f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136354811420792),(1,792724804889280552),(2,1491011),(3,1805979735667294212),(5,963857191877664901),(6,9408668240540165390376),(7,2040039),(8,1121520009051963416),(9,1117010915289399349),(10,15101255881),(11,15503909017),(12,279253417023741974),(13,136901613223976),(14,123155570753623),(16,4464589483685653487641),(17,1139537709519003701),(19,11363464595622852960301),(20,118205553811509),(21,16711606324),(22,421967749321867146498696024031951474458663),(24,1139532765945471175),(25,15436906537),(26,270246217769017369),(27,5699671567436211178228277093769245),(28,628950013665189350241674534965),(29,16979533911),(30,62569216823395208158838919),(31,125354526957592),(32,76473708391842318763622473),(34,136353871503480),(35,631419243951199351076136869928),(36,10367633172710677823541),(37,38386973801436834691276825),(38,118210990366877),(39,1139537714687353033),(40,1117018615159128116),(41,77380403053826600783192184),(44,109963377582134),(45,21103644608692306741771490870713098265),(47,21103644608692004916113428338297774105),(48,10268778536),(49,1097780),(50,391843407708020765),(51,5050778076881057437043735170301992),(52,126454038077464),(53,614066621905435571060833452081),(54,80274080735272),(55,1153045213557809297),(56,84122438541352),(57,9798992004),(58,110510113611816),(59,140204712845513),(60,1139536065151549513),(61,824257148368265256),(62,15369576601),(63,17114521721),(64,84122371432488),(65,38387195225429857884610585),(66,110510650499112),(67,110511187370024),(68,9298199445277173030952),(69,314470321249072618537153339414),(70,572025880273469493),(71,16644882552),(72,1013429776416292997),(73,125732196278464121302933529),(74,12483674284),(75,860288144343244824),(76,1818839),(77,4612235516959581986869),(78,138553901777020),(79,1031427681042202664),(80,1013431975908991121),(83,626466877892166867576260050984),(84,871606505633623524486425272349),(85,76775312972739580318597321),(86,1819512527667970077),(87,1117003218775113828),(88,8449622206186521821237),(89,38388007003776739223027765),(90,344406965955837021495238241820898942287992),(91,981899631423725713),(92,8449622213886727463047),(95,1026921330623299705),(96,435803256728010202786695315592),(97,572017631386066966),(98,139100905914525),(101,126458870366249),(102,139100905914420),(103,29233467447985926032251665867828923229452923805721),(104,1040457422433869981),(105,1148557008570163405),(106,16711860310),(107,554657590384801166672232849543),(108,69823915691447919261663272),(109,15975704617827302613017),(110,436896997912944662),(111,125908712874190),(112,1135043460908785784),(113,125909182701783),(115,7416415360485822627972),(117,7181353014),(119,1204276),(121,10268745780),(123,1253428),(125,1148544363515273416),(126,6267579042081335271672296522612789),(127,1153060605445677230),(129,1040453574142902404),(130,262472608174155981659031642137),(132,17614096554156082378927504965820112921),(135,792375321579613916219333353476),(138,15237582618668124790806),(139,9408979025202163204255),(140,12617996332615961337863),(141,16711606425),(142,75263528333258758529515572),(144,1040453574142926980),(145,87421443301508),(147,1697925785505513501),(148,6789226069126456344616),(149,14429528199),(150,8523427204578262851624),(151,828759099466383400),(156,125905154768936),(157,968374534258720808),(158,117658012811350),(159,69823399088004176815374468),(160,126459139506230),(161,1927609366165815349),(162,7416419880578057297960),(164,125909182521480),(166,105015642783903),(169,169333179768885),(170,125354795393052),(171,140204713124062),(173,1153060604506112052),(174,123709689569481),(176,1121521661809295414),(177,2150128559605231334346751075393563),(178,1153060609606402205),(179,123158724927584),(180,1396185707164614678),(182,4612235508163488964661),(183,109961632604188),(184,67103463518288104782012558),(186,819739251532431414),(187,66526292402201),(188,14161658060),(189,14020088505352818434077),(190,139653412798537),(192,118210990497949),(193,125909182521396),(194,15384854802590412783621),(196,136352864600167),(198,828753601908244520),(199,262463237929061735117839589380),(201,67102725648525156399825031),(202,7139670653093635900657790280368157),(203,1040453574142976132),(205,1072094159796620629451498299417),(207,548888),(208,136354878521464),(209,175930383720465),(212,127008761323727),(213,17047003262),(214,436899197472710678),(215,38387453493340096380002329),(216,77380587624843534990278776),(217,140200551743647),(220,1445725307763671102),(226,16644882505),(232,1139528363938881564),(233,16711606312),(234,4612235510914549719069),(235,14899929234),(236,572008833883742237),(237,140202162643094),(238,4686017988557764313119),(239,1139528365683712054),(240,12819341489),(241,114362699776052),(243,1139547610224033888),(244,14631420108),(245,968384434159108228),(246,1040457421293019176),(247,9335183041156771029112),(248,1121518367436030152),(249,95118829191208),(250,208915598762037),(251,125905692565544),(252,7708187255893969360900892949757981),(253,7564070381167729320071),(254,127008962027560),(255,127008962437172),(256,66524144721945),(257,229256563884085),(258,1031434824445239337),(259,572025879400980511),(260,472950223541218124266982146088),(261,792723703497818151),(262,1445725305884565583),(263,1040449724912951432),(264,53332622671889),(265,136901614051368),(266,8993013784),(267,8412152194057900466201),(269,3579091739246187487258),(270,126457260212248),(271,100616522227752),(272,127005875298344),(273,127004801294376),(274,2150158270771006118242926073159702),(275,140754199715880),(277,97318390079528),(278,1148541613997547677),(279,136901614297128),(280,1116994422614433833),(282,97318524297256),(283,34088551882781),(284,101717107744808),(285,101717106917416),(286,136903559782486),(288,828759099600830504),(289,695760084921420339375214444597),(290,828759099600601128),(291,1031448572635545640),(292,16711360552),(293,1819630179841818677),(294,905332389907210280),(295,9445746398264686805151),(296,311992928758686608703401328670),(298,1585320401323024415),(299,1000311169082473475808432742440),(300,8523427204579470811176),(302,126450682527768),(303,124830113842983000930181145),(304,436900847075950640),(308,7416415367633520762920),(309,8523224525002375233576),(310,14905446626106859233330),(311,36573769570976976991485977),(312,114859760166774358537576493),(313,109961766969374),(314,69822679785501),(321,828762947488784520),(322,1004420928229703839),(323,15301812327),(324,123159664394264),(325,7379409281793667956759),(326,684615321202122776),(328,563003286044237884),(330,563003283896442909),(332,4685909891718528278553),(333,31133418946815949248544841),(335,9371986446866886238354),(336,1040449724912705671),(337,140202430685341),(338,1135044003616849944),(339,76171514123199271870734533),(344,175930383654953),(345,4685968442362444505105),(349,136901614051380),(352,1022608294705032899583736995880),(353,1139511322648936488),(354,846777896962129972),(355,7416275740093831118864),(356,12416491572),(357,140204713124028),(361,1031446924644360351),(362,100615582834820),(363,12282388532),(364,1035953273653952553),(365,1148542163887808564),(366,110510717607976),(367,126458870366281),(369,17114603735),(370,1116994424628510773),(371,1148544913740521607),(372,126458871218272),(373,846777897297674292),(378,238052656472117),(379,136904231682144),(380,932355636938809479),(381,2150175605558739454826779469127705),(382,123158725066848),(383,136904230871136),(385,1139536614974136372),(387,2535563673064042631632361781190685),(388,15237402456538739040278),(389,68727597359157),(391,16711950460),(392,1589839394113216572),(393,8523188485757311442984),(399,9334737104521325355032),(400,1071983718397173800),(401,136354744500320),(403,1144052860529148088),(405,114362699776135),(408,55617340003327623834951720),(409,32039854985043497655418929),(411,126458199195721),(412,125358687707222),(413,11806943107062380134429),(414,1121496366397587480),(416,563000534983155753),(418,64987548150027427373047942),(419,68726724927505),(421,77075810226497888053133352),(422,9408663734191356371094),(423,210015244607574),(427,126458267246713),(428,208924121587765),(430,123709689569425),(431,7707625167344263710334683779022877),(439,1878069770600226845),(446,1059708713483270558811305730077),(455,139104060145843),(457,8523332621290378952839),(461,8523251546600273862791),(463,175930249445405),(471,3210003715043230998553),(474,454893802491289629),(477,572025876313989173),(478,125358687854678),(479,1540300898059345987),(480,122414069741461539647537158),(500,175930383761463),(504,12027736546106405347334),(514,963883583378350214),(519,69820152100728444130148407),(520,175930249560117),(538,69827377422389),(549,495455338007855152),(551,32989040255007),(561,124830114095222515898785879),(606,4685936918815998140441),(610,32988570263574),(620,572008833749524511),(622,124826092304153396034289690),(624,16980582625),(625,1794244),(638,1040455772226904199),(661,15369576612),(672,1445725305682976790),(691,1144032516342005863),(695,8412719718539650654308),(700,8449383495065305981060),(712,423386197419933721),(719,123323420585954960468361245),(720,1135017065582485545),(736,136354744303736),(738,572025879065452597),(741,69824827285535),(748,423386198627786759),(751,138554371571884),(765,139654017433774),(796,1819630178432155703),(807,1711437685778645084),(813,226505234243609),(820,125354929758238),(822,1540282755445891091),(831,10537189508),(847,1878069770264739893),(848,4612122918174146920501),(850,1823994134176776196),(852,1286278),(854,270245118056013846),(856,3547445),(867,10773348923201055662093),(869,3514649),(873,3318043),(878,3547421),(880,15369724105),(882,36573695783999581769146393),(883,3252517),(887,262472305979671133941301526556),(889,1783483730447679532),(890,14942340130748496445506),(892,1842030525603495980),(894,262474119257666047147497807878),(903,64987511328579828742283317),(905,3547447),(913,3547457),(914,3318087),(915,3318109),(917,9224385467181551575197),(918,13422616643),(920,1126021967331451037),(922,21475328017),(927,138555176222816),(929,3449175),(930,3514711),(934,1139532766213562525),(944,1148557008503054546),(946,1144041314113405126),(947,1089588),(948,4685909891718528278550),(951,619044981234806482370571747448),(952,138548934582325),(954,1117012568181407864),(958,3449113),(962,9150409303414520447096),(963,563016480384786461),(965,137454121574547),(966,4686035996358532849689),(971,4686035992508094652447),(994,8389361709),(999,9150490359409638965264),(1006,16711360564),(1033,109961364316184),(1034,270246217768968214),(1046,1387164214124494853),(1047,855785096552194183),(1048,9408979015306290380975),(1050,572025880273715260),(1051,238048294395957),(1056,1139537163924217958),(1058,139654017458353),(1064,1139536064412590180),(1066,819741999438700567),(1067,140752589545632),(1069,175930383761439),(1093,1286196),(1100,139654017433777),(1115,139653278580857),(1117,125356540370998),(1119,15302459513),(1121,138553766936697),(1122,8781690634858846077128),(1126,1116972980930379896),(1129,125908511088790),(1151,226505905651785),(1169,15089828501747556081668),(1175,175925887426591),(1183,1720444885033271358),(1187,1540300897656692758),(1191,3383639),(1192,3383607),(1195,279253417023709206),(1197,3416445),(1198,3121505),(1200,8523301086194899755143),(1203,1013420430231478408),(1207,51682885181459),(1208,1860056471401062422),(1211,3468379732013882744854),(1212,18791718937),(1214,391846156621488153),(1215,1153045213155156113),(1217,3383679),(1219,4686035995259021262879),(1224,140204713124076),(1228,68727597342768),(1230,1540282755446136851),(1233,1040445326866129032),(1235,17114833145),(1238,1040455223679312073),(1239,391846156621488159),(1242,175926021627933),(1245,4686035998008270037021),(1246,4686017983607143129113),(1248,3514721),(1250,176478126587984),(1251,2629941),(1255,138551887888505),(1256,14094541001),(1258,999917328266420359),(1264,140204712927420),(1272,3514653),(1283,10330721647072387473413),(1288,112713432350856),(1290,3416373),(1293,125354527105048),(1296,1445725306757038142),(1298,436900845800882217),(1303,8120664112),(1304,1720444883154198590),(1305,950360688727212182),(1308,563016477566214180),(1309,118210789040275),(1310,8301967165713808564359),(1312,10478313637150787346444),(1313,15436677161),(1320,139654017433791),(1325,55529364168745),(1326,14020097521897922011165),(1329,139654890201312),(1330,169333179736117),(1332,21475328041),(1334,14899929238),(1336,3121463),(1337,14430027926),(1338,4612077861835095908377),(1340,1396185707164614694),(1341,1585320401323089951),(1347,32988906012689),(1356,103374521194786397947920437),(1358,1153045213423935648),(1365,4612235510914415722556),(1367,1387141674270367780),(1372,175930383720496),(1374,1396149973036736550),(1378,127008760733831),(1381,1396185707164639270),(1382,38085074311363111414013982),(1383,1711437685778513980),(1386,4612172460519632535612),(1388,436900847075967036),(1389,1711436586065633340),(1390,563017030140674077),(1393,193520556802121),(1397,563017030878871612),(1404,3547417),(1406,193520556818449),(1407,1787965337157812228),(1410,3579091711206292111377),(1415,14610298737421724516418),(1419,9482747975546707083364),(1420,572010482547023901),(1429,328796859336409105),(1431,1139536614974136484),(1434,4612240021110173220910),(1435,15436677241),(1437,2629913),(1439,34088081891350),(1447,27649056790),(1456,4686035992508430155807),(1457,572025877991751711),(1458,8120680496),(1459,1135017067729715261),(1460,572025877991653407),(1465,193520556679197),(1467,125351036682264),(1469,15053020599039849799746),(1474,16644866089),(1475,7379517332449589927959),(1480,4686035998008136097852),(1486,14094708658021262041135),(1488,67102393575606632236327047),(1489,169328347848749),(1492,11437553330685045284889),(1494,1711437685778587708),(1495,138553901154425),(1496,968389382095757447),(1499,5030552625516973389041000359534712),(1502,1040453574143393993),(1503,23689633814),(1508,210023767433310),(1509,210015244607582),(1512,175930384293947),(1514,175930249535519),(1517,127008023060630),(1518,8301967182756440096913),(1522,269902968640626434001976442908),(1523,4686022485557973049373),(1525,572024230267813943),(1526,34088887197718),(1528,8228216240753963761694),(1533,127008492937417),(1534,1040449725382860936),(1538,169336803655733),(1542,1585335794821480477),(1550,37782510801553677655187481),(1554,126459138850857),(1563,4685909891718528237593),(1567,1720444885033402462),(1584,1711436586065690677),(1586,9445746389468392448153),(1587,139104932864184),(1588,140204444491960),(1595,828749752879423623),(1598,37782510954696409709248534),(1601,129757876101284),(1603,136352864600105),(1609,1720444882952806479),(1612,1761476),(1616,119996218165282677155110930),(1617,12617964804669589348377),(1619,15237433991081979469849),(1621,544969643463712790),(1625,14899929286),(1626,1135033015347060932),(1628,792313664997628419433094897693),(1634,1148554809277931677),(1635,140754468610253),(1637,1148544913740783817),(1639,21475344401),(1640,122060220211335),(1641,563017030140936221),(1650,37782510945678763282047012),(1651,279256165937201174),(1652,127008962584740),(1654,129757741654180),(1657,1761413),(1661,4612140935322240884789),(1670,127008023060575),(1671,69823015346229),(1672,17114800353),(1678,118211594215559),(1681,572025875844210717),(1685,8523395679382683246727),(1689,127008962281581),(1690,175930249289745),(1691,14430085321),(1692,126454038732824),(1694,169328817659957),(1695,15369691337),(1698,9372081032905092743328),(1703,66522131382280),(1706,125909249695949),(1708,1441221703773904944),(1710,138553766936679),(1712,15906668685),(1720,193520556818509),(1723,7895945109968381460552),(1725,138553901154345),(1727,14093884489946423287870),(1730,1035911483957256216),(1732,1441220604396478505),(1733,139653278580839),(1735,139651399532647),(1736,436899746758729750),(1741,572017632325910590),(1745,963883583378350217),(1747,130857387704455),(1753,1819524075560099884),(1756,1585320401457348681),(1758,1391682112234962997),(1759,115465033918169381509677135),(1763,314466089898014505589604278294),(1765,571990141716308016),(1770,1711437685778645052),(1771,4685968444013389733913),(1775,59847953106111429574983815),(1787,1711436585126035509),(1791,1253510),(1793,153937466613785),(1808,1013393487498772504),(1810,1000371018179327176932072439861),(1811,140200551833772),(1813,1144041314113142950),(1815,9150301217023463555192),(1816,9150598490336890331256),(1817,153937466810393),(1818,9150598493085333971064),(1825,1387177408264028189),(1832,125357748183112),(1833,9408956494009484279928),(1840,125356540223542),(1842,40136201150481),(1845,77078356169914583492591688),(1847,138551887888487),(1848,127004733988935),(1850,8276203673190378826876190141726749),(1857,1445703312832929799),(1860,963883583378350223),(1868,136354743648329),(1873,125359358943328),(1879,1040457420286337199),(1880,1071983718800367782),(1885,15436906617),(1893,66526292205593),(1901,1153060609606844625),(1910,1013431975439179921),(1915,4685936913316292501535),(1918,633900261816902501809832304760),(1920,9335174007567760212040),(1925,1153045214363123871),(1934,125354795540508)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2735175 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c2009c0450025 0x371a022c15f01ca 0x16643ed40e58a1e 0x40411781288267) (w 0x34740828d91114a 0x1ff425386a90256 0x2be44608723019e 0x1d7c35886dd090e)) (q (w 0x33e007891315c6 0x416354813711a5 0xa40098599019d 0x33e009800f0266) (w 0x290a095c3650d41 0x76c06f4159801e 0x33a06fc00f01f6 0x1fd2067c01302b2))) (q (q (w 0x234c08281010032 0xe2c40b858f11b6 0x178c0e9889d035e 0x1f4c009800f11ba) (w 0x6606788e7019e 0x194c0f884591669 0x1e4c5f883871bee 0xb3c17a803519ce)) (q (w 0x37c1178101113a 0x1f4c33388b10c5a 0x3c46e8e5106ca 0xa400c89a711ca) (w 0x3c52180cf0026 0x138416f40198026 0x33e00c8013001e 0x5b204cc5290131)))) (q (q (q (w 0x3c0be83650c66 0xd9404c806681bf 0x1a4c06f88a5115e 0x3c3168627045e) (w 0x344417e40678e7e 0xa400c80cf00ce 0x74c44e40678026 0x138447285c50133)) (q (w 0x33e473800f11ba 0x237411785c51139 0x344406740df801e 0x64009806711b2) (w 0x66009800f1486 0x23e2033c39901c9 0x92400940cf8b1e 0x6600981590032))) (q (q (w 0x19a072c36307d1 0x107440f810108f2 0x7ac03a8bb114e6 0x129c07c86a901da) (w 0xe2c11b87fd001e 0x4c00c800f1236 0x15bc40e40678052 0x1c3c3ec8031035e)) (q (w 0x129c2c789d11a7e 0x62018c0190bc6 0x19c01880670ace 0x163c69f81e68063) (w 0x64007803111f6 0xc60098a630026 0x74c4528d3f1cc1 0xc400c8013001e))))) (q (q (q (q (w 0x19e04289668063 0xc600c80150061 0x60465982a70969 0x3ee25389a71a22) (w 0x3c48c858f162d 0x4164d386270cce 0x1e4c1dc86071bed 0x299434f86b10e3a)) (q (w 0x3ec3b88d3f020a 0x640188029134e 0x74c45641058026 0x120c2a5415f934e) (w 0xcfc1288307033a 0x27c41dc8187056a 0xdbc0a1871d0eae 0x3ec00287ef052a))) (q (q (w 0x12dc075866703a6 0x3ee0af87c506ca 0x344407d81d31141 0x640188029020a) (w 0x3c6bd40298026 0x1a600780688063 0x241a07dc00f0065 0x34fc01941058b36)) (q (w 0x4c00c8029001e 0x6600c807d0053 0x3c48385a70491 0xa400c82490b36) (w 0x64c20240138026 0x1d9452885fb055a 0x38d200cc1a9118a 0xa62b0855b1aaa)))) (q (q (q (w 0x24a40afc023011d 0x390a0b6c01311e6 0x92a084c3650212 0x1bd43778109138e) (w 0x6630a80188213 0x1bc71881790e56 0x3bf439187350f76 0x31844018793037a)) (q (w 0x42421d844509ea 0x13fc26985071202 0x1a44319891d1196 0xd945b188230c9a) (w 0x4c47188f31256 0x121c4e2824a80df 0x302084c6f50212 0x1b40b880bd0176))) (q (q (w 0x16cc3dd837f1c62 0x1c8c4c18735127e 0x38d40de80ed1dfa 0x240440187930f12) (w 0x111427784f518c2 0x2d8c41186330876 0x4c47988e306ca 0xa62b2802880db)) (q (w 0x260c25d8e71187d 0x24345d68789129e 0x193434882210052 0x208c3c688ab037a) (w 0x3622014c92b16c6 0x4d418d837f0372 0xa411886a90452 0x13b426a89011006)))))) (q (q (q (q (q (w 0x22ac036810909d2 0x2474465806f0f1a 0x23cc1b28b631046 0x6843f0801311c6) (w 0x24ac0b6864d0d22 0x118c4bf89008053 0x22ac047806d8442 0x1c4c39a8ba90f76)) (q (w 0x2eb43c987890e46 0x1934070890d0b4e 0x24ac1b28b631046 0x1a44014801311e6) (w 0xa60b687e10c9a 0x23cc47183e71531 0x2b6c48680e10026 0x1e643cd895b0e86))) (q (q (w 0x179428b80fd187e 0x19341b286330052 0x24ac48e88cb02da 0x282014c01311e6) (w 0x15ec047406f9c6a 0xd7400c87308143 0x88406d88030aba 0x2ea4455864d0d22)) (q (w 0x2b8c48081c30e26 0x1cd43dd87911382 0x208c56787930e46 0x4c4798365130e) (w 0x238c2d988e31256 0x6429180528033 0x24040e1864d0d22 0x1e444e088e315c6)))) (q (q (q (w 0x1e4c39187350f76 0xd944c38823159e 0x66495801311e6 0x38448685a700d9) (w 0x14e326801311e6 0xa447180190389 0x23a00cc7e102da 0x1eec455801900a6)) (q (w 0x1c8c38987351752 0x261c3c987891046 0x19341b28acf0d22 0x23cc495802902da) (w 0x205200cc7e10026 0x44c011892906ca 0x4c47987e11156 0xe6c3544029811e))) (q (q (w 0xe9c341861900a7 0x1b627f85091046 0x1ac44118c050699 0x25dc3af8101021a) (w 0x200c110806d0a9a 0x4c47984f30b66 0x34ca036c365090e 0x339456a890d03ca)) (q (w 0x238c243806d19f6 0x150c34b80290032 0x23cc011892906ca 0x1aa2036c7e10026) (w 0xe9c341861509fa 0x23cc27f85091046 0x24a41b289768177 0x1aa205ec01311e6))))) (q (q (q (q (w 0x2f4086882312c2 0x200c05d82110f76 0x1a5c014801909e6 0x24a43f083650a86) (w 0x1b400988f30046 0x3b45db40bb922e 0x200c53d82af1046 0x1c8c06d89c10772)) (q (w 0x122c3c987910f76 0x2ec56a865508f2 0x24342d385c90442 0x24a41b2806d0002) (w 0x4c47989170046 0x52a011c0290fc2 0xd8c4bb406d8486 0x8e05080228177))) (q (q (w 0x23ca05ec15d0459 0x2b32060c01302be 0x1ab45f684c505a2 0xc04333891d01b7) (w 0x640cc892906ca 0x38606080290fc2 0x24c11285cf0405 0x8842c3409386ca)) (q (w 0x146404940fd8aca 0x208c465891d0a26 0x30449488e301c2 0x25dc00988f30fc2) (w 0xd9400987e111e6 0x7b2049c0c11252 0x6d405184050b66 0x39943dd81c317ba)))) (q (q (q (w 0x24a41b280130fc2 0xa41d388e30182 0x8c48080190a5e 0x40408688231d32) (w 0x1f8447988e30126 0x208a00cc9170026 0x19c70183cf00de 0x80c3dd86c50932)) (q (w 0x24342d385c9068e 0x1f8447980190002 0x24a401189010026 0x54200cc0a10182) (w 0x1942011c4f30092 0xa63198acf17ca 0x1bcc6d985eb0565 0x17602e8aff0d4a))) (q (q (w 0x17201ec3f70079 0x25746dc405780ae 0xa6a02ec4f314ba 0x19e24385470622) (w 0x200a037c9c501c9 0xe2c0ec409381e2 0x141c00c80930143 0x30600988f31256)) (q (w 0x1d5451282390581 0x121c28383630a9a 0x642cc89170126 0x238c06088ab1256) (w 0x4a2070c01311e6 0x8e4110831900f6 0x6944e8876e80f7 0xc6c51981ef034e))))))) (q (q (q (q (q (q (w 0x2334494821f007a 0xa0c40180e91376 0x24ac28380f101ea 0x21c11c801311e6) (w 0x22ac00c812501c2 0x2c64049403d8182 0x24ac00c803d1046 0x452d890c807b)) (q (w 0x24c01e80e106c6 0xd8c543403d8032 0x6ca060c8ab059e 0x28c06b81b50456) (w 0x150c01e8dff037e 0x6402084ff02fe 0x10647180c10f76 0x30627984870255))) (q (q (w 0x10647180411252 0x1b1c0b584eb0315 0x20b40c286e705e6 0xe0415c86a50de6) (w 0x267408c86d3070e 0x253c31c83b30772 0x1d5439186b10dba 0x121c2a6875f0eae)) (q (w 0x232c02082cf06c6 0x238c4558199123a 0x106643801311e6 0x49411c80f50695) (w 0xf402085b301af 0x3a62020c8e30032 0x38647181c5008e 0x1944558239007a)))) (q (q (q (w 0x4c47980411046 0x208c2848a250032 0x23cc47183630082 0x10600c80930026) (w 0xb3c074c6f504d9 0x426282850106c6 0x2dcc08cc8370ebd 0x23cc48e88cb0212)) (q (w 0x4261b188ab0026 0x1534275847d01d1 0xd8c167854916e6 0x3a41b1811881d3) (w 0x22ac48e88cb0212 0x37fa074c0190126 0x2e1406b410998ee 0x10401e80190002))) (q (q (w 0x23cc284882301d2 0x9f41c741198026 0x87c19883190502 0x1e140068dff0456) (w 0x73a006c23901ea 0xa0c06b800d01e2 0x1372006c0870472 0x2dec0b186350946)) (q (w 0x152c1c686f90906 0x27044da8bd504aa 0x1e4c3c487910e46 0x4ae279817b0f8a) (w 0x24a0afc0f50f09 0x23cc48e88cb0256 0x35c41181190026 0x3a400689290b92))))) (q (q (q (q (w 0x243400c8543007a 0x24342d380410002 0x37fa000c0410002 0x2114122400d828a) (w 0x38c424e403d883a 0x1062b08857198e 0x3c2c02083bb1251 0x200c03288230382)) (q (w 0x24041c5801311e6 0x1a42020c0190002 0x23cc47180410072 0x10649580010026) (w 0x3c2c6328a9d0ee9 0x28c05a40938382 0x372c15782bf0f76 0x24c34880f51bfe))) (q (q (w 0x19441181c106c6 0x6400988f31006 0x21c49580011202 0x10645580190082) (w 0x208c29781c10ab5 0x240400988f300ca 0x82a049c0190002 0x6cc55e822b03ee)) (q (w 0x1eec05181b506fe 0x28544a8871d1a6a 0x22ac6ff8a650dfe 0x704297868b1252) (w 0x448080f51c5e 0x170400c80610032 0x200c03288230126 0x10400988f31156)))) (q (q (q (w 0x34d4101871c8127 0x24342e48eed0f76 0x64000890100fa 0x102c73589290a5e) (w 0x19441181c10126 0x4c47988ab1006 0x6400080411202 0x5a2020c01901e2)) (q (w 0x3ac2049cbad14e2 0x18414140b58bde 0xe206bc2390382 0x38400988f30002) (w 0x10400988e30472 0x38449540398032 0xafc01c892916c2 0x23cc14181cb0f76))) (q (q (w 0x200c1b180130472 0x10400c80d71046 0x6403080011202 0xa0c08f80708073) (w 0x240401c81c7008a 0x6402082390002 0x57c11c800c8003 0x600c80410002)) (q (w 0x2ba006c8e30b66 0x3400080190b4e 0xdc42798aaa8003 0x660b787fc801b) (w 0x166408a8b870fa5 0x1066c7891a8073 0x23dc3fb805d11ad 0x2b641e08256808b)))))) (q (q (q (q (q (w 0x16c11784f1006e 0x3c4608913144a 0x41c080859906c6 0xde28380bb0222) (w 0x163c1bf80a711b5 0x178c2cd822f1b36 0x2ec080803711ba 0x3c10e8507001e)) (q (w 0x246c03388e680b7 0x641b884f31376 0x40078013008a 0x235c243800c80bb) (w 0x3628386330fee 0xde00780370265 0x112030c59b03a5 0x3647b88f5001a))) (q (q (w 0x3c283805d0139 0x104009800d0002 0x2272006c001001e 0xdc45240458236) (w 0x15343af8af91c66 0x3c2cc8487063e 0x400980d50a0e 0xde000800f0032)) (q (w 0x1f4c01c865b1139 0x2c6402d88168073 0x6401b88dd0072 0x4007801301aa) (w 0xde000800f0082 0xba201cc2f70001 0x34000800f006e 0x36000800f05d2)))) (q (q (q (w 0x121c037811b1149 0x141c000800f0b32 0x640be8013027a 0x11201bc001001e) (w 0x6401b88e704ea 0x4f400e8001001e 0x1ff2006c013001a 0x269c00040198b32)) (q (w 0x13fc5124037801a 0x3c06089188083 0x422022c0010b32 0xdc022405b8426) (w 0x3c0098336808b 0x11400c405d8002 0x7e200cc001001e 0x66c38e87570f26))) (q (q (w 0x199c280850506de 0x11627988df1162 0xbc40c58025000d 0x5ac35886dd0da2) (w 0x18dc0838111021a 0x31f410d875f0c1e 0x114606829103aa 0x4c46b88b10fa6)) (q (w 0x922003c4f306e2 0x9600788dd0b36 0x23943fa80070002 0xe401b800d0032) (w 0x400980d4800f 0x249400282fa801b 0x1f46c54019915e 0x141c48d80190fca))))) (q (q (q (q (w 0x6600785010a0a 0x260c3af8bc90329 0x255c3618af90526 0x38cc1ad836d0b22) (w 0x1b0a01bc97d0226 0x5e201cc14b022a 0x107c25a8495091e 0x2142c788a307aa)) (q (w 0xd8c108859b0f56 0x3c0028037114a 0x28448d40378002 0x1efa022c001001e) (w 0x16e3f2882700b6 0x178c1c58a2101c9 0x4032821100b6 0x1142cd8363008a))) (q (q (w 0x5d2022c0010032 0x11445287cd0b1e 0xdc000840b001e 0x1c00680010032) (w 0x25f44d388ac8033 0xa9201bc00106c6 0x1f44874045934e 0x1141da89a70fc6)) (q (w 0x169c0ba405b8002 0xdc022805b0f9a 0x1c00c840b0002 0x74c0004019801a) (w 0x248c57f8e74806f 0x16e5b98111020e 0x1df4179823302a1 0x29a438e871f142a)))) (q (q (q (w 0x241a01bc03706c6 0x166c033c7db00fa 0x1c6007806f8b4e 0xde000803703a6) (w 0x22ba00cc0070032 0x13cc1b88a751722 0x1f9469187cc810b 0x13cc1b88340813b)) (q (w 0x214349809d044e 0x7c02d40858c9a 0x27c445380db1482 0x1240118e030eae) (w 0xdc41b7814314ea 0x107a00fc00509e6 0x8e23c848b058e 0x1e4c282835f02f5))) (q (q (w 0x1d5c1c386b10a96 0xdc41b7829514ca 0xfc1ea802309e6 0x18b410987cd0fb6) (w 0x7c0008005001e 0x199c00f80710cce 0x3400c8007010a 0xdc00340198002)) (q (w 0x1b440240198032 0x44c25e8807134e 0x1ff43ff87f10fde 0x3c3fe8061001e) (w 0x1f0403e8154803f 0x7c000800f0ffa 0x4c3fb80070002 0x18447d40078032)))))))) (q (q (q (q (q (q (q (w 0xd8c4be88a1001e 0x4009828911d2 0x235a003c0070ff2 0x1f5200cc01300ba) (w 0x25f4452401f827a 0x16644be889c8047 0x4007800d0046 0x290c0e9400d86c6)) (q (w 0x36000800f001a 0x3c3ed821318cd 0x3c39f8a430b32 0x246a01bc5430002) (w 0x84c63480499a46 0x166400787db114a 0x400780371486 0x92201bc00d000e))) (q (q (w 0x401b87d302b2 0x46c3ed4037801a 0xa0a02dc001001e 0x16a02ec1cb0102) (w 0x46c3e9405b8b32 0x202dc00100b6 0x16c01b406182b2 0xc3c000400d801a)) (q (w 0x1244524037800e 0x16e0a380b08093 0x1c645185c51221 0x12402d80818b1e) (w 0x1f342e28e208093 0x44033807100fa 0x102c0078d110092 0xdc0068001000e)))) (q (q (q (w 0x241a024c00103a6 0x169c007806700b6 0x1c000800d0b36 0x1714403400d8092) (w 0x1ff40e98d110fde 0x1c01b8001001e 0x343fe859b001a 0x7a2003c001001e)) (q (w 0xf02006c4e305f2 0x2be44a7824b0cda 0x15343af87550e46 0xde24385070bb2) (w 0x269c08987691235 0x12600781d3114a 0x12402dc2490fb5 0x12600788fb1232))) (q (q (w 0x205c05381350d51 0x178c6cd837f0722 0x166425e889d0a0e 0x2274117858f11b6) (w 0x1240b384bd0b32 0x8d406280fe810b 0x3542cc8048813b 0x31a050c0130002)) (q (w 0x2740528d611db6 0x1ec41bf81170376 0xd41088ce7102e 0x44c0b2835309fe) (w 0xb2c0ab8991059e 0x239c44e863f0d12 0x35400380850142 0x3c0204ec0130002))))) (q (q (q (q (w 0x21404e822f0142 0x4003801301aa 0x406a804902ce 0x3540248e6f0026) (w 0x542042c0130002 0xd841aa8af900ae 0x15e57e82110ebe 0x7ec00683d51cc1)) (q (w 0xe408380570f56 0x1425e8507114e 0x6ac2958d8a80af 0x15c42a8038813b) (w 0x1aa44d381d3013a 0x107450880b68073 0x328c0d183e50f6a 0x25443a687450e36))) (q (q (w 0x206c27f80c30e22 0x3bdc04181131752 0xe448288a10bc6 0x3544d386a900ea) (w 0xe600081d30026 0x15e25a861b1969 0x3574041c3d5083e 0x21401c86a900ea)) (q (w 0x1c00980d50092 0x9243e940398002 0x27601c8001010b 0x7ec00683d5007d) (w 0x1e7c3918ccf0f42 0x3bdc1c587c31afe 0xcf412487e50bc6 0x27402281d30d52)))) (q (q (q (w 0x1c06a80490b32 0x4c01c82890002 0x55c1a98040801b 0x230401b891b0596) (w 0x309201cc00f1226 0x237401fc0f9040a 0x1c2cd800f0072 0x34000801301aa)) (q (w 0x10601880008073 0x102022c0f90409 0x3c065800d0072 0x97201cc00d0002) (w 0x5fc0008041801e 0xe4006859b000e 0x20a006c001061e 0x25f201cc0ed05ba))) (q (q (w 0x4d4039404986ca 0x20e07680f90696 0x124452809d845e 0x4007891b103e) (w 0x141c284800d000e 0x27444e40a18032 0x3400380010092 0x166440b850711ce)) (q (w 0x27600c80a10a12 0x207c11780f90695 0x44c086891b114a 0x23744bb80370202) (w 0x400788c11226 0xd9404e8019000e 0x37c1934037801a 0x1a04ec64d0cce)))))) (q (q (q (q (q (w 0x20e000822f0106 0x2274041828b00d9 0x237c04e88e70092 0x6401b872d0b32) (w 0x6600681470002 0x3c009833911d9 0xd9401140378002 0x8c0248e608047)) (q (w 0x640e98039006e 0x19340038001001e 0x3c16f8019801a 0x8e00c88d90002) (w 0x23ec0118039019d 0x1934003800f0032 0x18400cc001001a 0x166c007803e8047))) (q (q (w 0x6400380010046 0x8e0bf80408033 0x16a01bc17f16ed 0x40428599001e) (w 0x163c01b403f8032 0xfc011864d0072 0x3400080070032 0x40078a430047)) (q (w 0xfc0378022807f 0x6600c8001001e 0x23dc66280351031 0x3c00988ed0b8a) (w 0xd9400380190002 0x29c40144013801a 0x1e3428885171752 0x244c40f8cc51236)))) (q (q (q (w 0xd942a1817f001e 0x1664011c301000a 0x239a01ac365075e 0x171401a8817198a) (w 0x4c1b283af0046 0x3400080070032 0x3c0e988a48047 0x26400080230b32)) (q (w 0x872011c0010046 0x4007802301e2 0x40078a43000e 0x241c049891a8047) (w 0xb3c00981130102 0xe46888365001e 0x6401181d30c9a 0x5040068001000e))) (q (q (w 0x1c00781d30072 0x8c000800d0c9a 0x4c02280328027 0x1c0008023001e) (w 0xe468880708027 0x19c326800703a6 0x3420580190022 0x400780130046)) (q (w 0x340228036801b 0x8c20580130022 0x600380190002 0xd3c55c8b9d0059) (w 0x1c8c14c838b1596 0x1ddc4c187810e26 0x2003c0010c4a 0x210448c400d8b5e))))) (q (q (q (q (w 0x4e0e888048023 0x660008a07021d 0x8e00086e50ff9 0x8c64186e50ff5) (w 0x79456d86510b8e 0xd9417682f30c1e 0xe9c02940238002 0x380c176881d059a)) (q (w 0x2e84354403386ca 0xd60e4852f074e 0x1ca010c0210001 0x1fc45740379a56) (w 0x1fc4764039913e 0x1fc413403f9236 0x1fc48240419032 0x1fc492404591d2))) (q (q (w 0x77c456405391de 0xd840138d5880b7 0xe2c0168aca804f 0x26b40ae8bfc805b) (w 0x244403f88ea80c3 0x1b60fe867e80cf 0xfe451d82dd041d 0x1446088b1116a)) (q (w 0x3469f88dc80df 0x2272038c0011d76 0x1c8c00c88bf01a2 0x18943c08af90e26) (w 0xd5441b40198002 0x43128781000e 0x6600c87f4800f 0x64040c97917b5)))) (q (q (q (w 0x2be4006806f0042 0x1c400086250f02 0x237c6868bca8033 0x1ddc4c180191226) (w 0x66000800d0c4a 0x403f808111cd 0x18943c08af9001a 0x6600c8001007e)) (q (w 0x1c62b284fd00d9 0x8444f87f7077a 0x23b4477806f000e 0x400c800d11ae) (w 0xb740a483bc800f 0x1bc01087f701da 0x400688d711de 0x1e00c800711d2))) (q (q (w 0x15940278ccb03d1 0x10415185a300ce 0x23bc01087f70402 0x1ca020c00111ee) (w 0x15940fe84fd0f16 0x23dc31f85a300ce 0x13c0208038809f 0x23b446b88f5000e)) (q (w 0x34000806f0032 0x661378000800f 0x12dc000808900b5 0x13e15180bc8083) (w 0xec00880190081 0x1e0008007096e 0x1ac45d18361145d 0x1c00086250f02))))))) (q (q (q (q (q (q (w 0x662d88000800f 0x125405b4007800e 0x2062cb80008083 0x5445a4007800e) (w 0x2162bd8bae8107 0x2262ad8a9d049d 0xa12049cbdb06ad 0xefc03740998a72)) (q (w 0x256c4a781f50166 0x3431287790eee 0x239a04ec001000e 0x1fda050c8d700fe) (w 0x53a052c80700fe 0x1542088a07031e 0x99c097872315f2 0x28bc0f28781055e))) (q (q (w 0xc0451c862505ca 0x1c1b280010c46 0x2be2d18066814f 0x294053803900e2) (w 0x1bc01f80530142 0x40038787001a 0x54c1284053813a 0x9c41478ecb0092)) (q (w 0xd9420881f5145e 0x1de439186b112b6 0x27402986250f02 0x1260408001000e) (w 0x2029c091032d 0x1a44044406f8b46 0x204402787ee813b 0x3b2c00040a7915e)))) (q (q (q (w 0x12ec08883f08167 0x109428884a3128e 0x173c392872709ee 0x2eb46ea8e250dca) (w 0x1e043918365106a 0x7d43bb8983129e 0x4312877912b6 0x241c0198910816f)) (q (w 0x171c2e481e519da 0x29c10182f30046 0x1de44ad86b115f2 0x41b286250f02) (w 0x227401a87b08067 0xcc47388170fea 0x18943c087230e6a 0xce00080b306ca))) (q (q (w 0x1ac4019817f0045 0x18943bc895b0f02 0x1aa43fc40238002 0x22843da802112c2) (w 0x23ec46c88b91036 0x256c0fa80b70046 0x1e0439187350ef2 0x2cc1b280010c4a)) (q (w 0x1ac453280010b2e 0x3400086250f02 0x22c2011c0070092 0x6f46a240338106) (w 0x235c40b87f50a52 0x256c0198028806b 0x1c742db85150a3a 0xd9442d820709b2))))) (q (q (q (q (w 0x20640de809c8053 0x193431180150fee 0x188c01480350cce 0xa6333864d0002) (w 0xd9468780eb0041 0x8c01980490052 0x2282014c007001a 0x1fe43588a65009a)) (q (w 0x23a431280210f02 0xa447e88d91172 0x1c0248001001a 0x2c403340218046) (w 0x284024804500de 0x8c000800d0042 0xce2cb803e8053 0x19a014c17f0051))) (q (q (w 0x113c01c807100de 0x41b2804f1032 0x4019801511ee 0x2840228029014a) (w 0x3402480230042 0x36fa003c0070002 0x1a010c5171926 0x2aa003c0010b62)) (q (w 0x2043ec87db0aca 0x129c00687d300de 0x1c3ea800100fe 0x26b41fc80528047) (w 0x1b405840298a52 0xf54370815d0656 0x286c00680070fa6 0x1f5c69c80070002)))) (q (q (q (w 0xe4a019c0070002 0x5ec3e0806d00ea 0xf542b98cb50b8e 0x18943bc895b0aca) (w 0x1f4c32680010066 0x1c50d800d000e 0x40038d390002 0x40038023051a)) (q (w 0x2003c0010b62 0x38c0904023917e 0x21c030403383fa 0x1c45f8ea311d6) (w 0x235a01ac0010b46 0x1c00085af00fa 0xcc46c403f806a 0x16bc01a803f04b2))) (q (q (w 0x2cda019c0070002 0x168c483800700fa 0x11a019c0330002 0x15ac04d40358472) (w 0x22fa01fc365103a 0x199c31186910112 0x11e00381c10002 0x1edc40e82bf16d1)) (q (w 0x168c11c805d01ae 0x7400080071176 0xec46180070066 0x2aba024c0010066) (w 0xd940238dbd007e 0x1c00e86330f2e 0xe2c00080330076 0x401d80491186)))))) (q (q (q (q (q (w 0xbc073403f8066 0x22fc05f808704d2 0xbe11080070002 0xcea023c8bb0001) (w 0xff450a8ddf0e3a 0x48c6ff8d3d0446 0x168c0278f1d01ea 0x445f808706ca)) (q (w 0x3c478e4049800e 0x22dc024881d00ca 0x11c01d88c30b46 0xfc0008007005e) (w 0xbe0038033003a 0x11c46d18eaf0489 0x88407e81ed1c56 0x16201fc5650472))) (q (q (w 0x126000800700fa 0xfc0248435139d 0x1f4000803b096e 0x199c0038033005e) (w 0xd601a803e8093 0xfe00082bf1331 0xd4026c0590001 0xcc25b802f00fa)) (q (w 0x19dc0da404f800e 0x369c2c4855b1d12 0x3c46ff8a3d0446 0x48c473852f0382) (w 0x14c4d7881680a7 0x159425b8365001a 0xbc02481fd00fa 0x13c0198007003a)))) (q (q (q (w 0x1f4000803b139e 0xbe0038033005e 0x8e402e803f0f71 0x1c00e84b70022) (w 0x760008033005e 0x1ac400e8a651149 0xbc00886250f02 0x7601984b70002)) (q (w 0x4fa017c3bd0001 0xfe4150824d07ae 0x1c0178033810e 0x2064092807a807f) (w 0x51c0cf889f03ba 0x12600080eb000e 0xd201fc03f0045 0x1c0008039025a))) (q (q (w 0xe400b80488073 0x74003803f00fa 0xd400340178af6 0x8c00b84b7009a) (w 0x5c03e8046802f 0x3d40734023800e 0x8c11c82210252 0x5e00b8007010e)) (q (w 0x273c011c30b0001 0xd6000803b002e 0x401a800d0141 0x40788012801b) (w 0x19bc27f8a6d000e 0xbb41aa802d052e 0x3940138a79069e 0x1c8c38986b11306))))) (q (q (q (q (w 0x32ac3c087770202 0x4167857b0c4a 0x23400680170716 0x5c006838b0002) (w 0x74006838b081e 0x3600b80010af6 0x34019807d005d 0x67c054400d800e)) (q (w 0x1dfc4e087810e46 0x256c1ac8007028e 0x15ec00e86250ef2 0x4006803b002e) (w 0x4c07888048027 0x4006803b0046 0x2cdc006c007002e 0x3475d40138002))) (q (q (w 0x4003801300fa 0x1e07b80018032 0x2eba006c0010fb9 0x23d403f80ef053e) (w 0x273a009c9cf0002 0x4e4042801119d2 0x16c40008013096e 0x88c56280028027)) (q (w 0xfec03a841a8007 0x5e00083d500c6 0x4c01d87d51026 0x3bc06c4019800e) (w 0x762b2857705a6 0x23644de8817166e 0x5c01d80a10272 0x38c0eb40238002)))) (q (q (q (w 0x4c000802301de 0x407740198032 0x662d780188047 0x9e000813b00c5) (w 0x6600b801900b2 0x15a4016c5971aed 0x4c01d80190272 0x444540138002)) (q (w 0x4e2d780128033 0x129c1f082d3006d 0x4e2d88012805f 0x4019c01b0c59) (w 0x246469f85a0806b 0x4c4948035001e 0x1c01a87e0806f 0x5c0d040398026))) (q (q (w 0x7401fc013006a 0x4e41c5804b1046 0xe424380271156 0x4c00b803511c6) (w 0xb9c466401d8002 0xb6c5978023012a 0x24ac01f856503fa 0xdc2538013003a)) (q (w 0x7600080350272 0x326407780b91199 0xd400e890119e6 0x7600084a70026) (w 0x740098051190d 0x34fc52140378002 0x7600e8037001e 0xde00080510311))))))))) (q (q (q (q (q (q (q (w 0x7fc455825f11fd 0x238c2838037122e 0x68201cc00100a2 0x11e000803f80a2) (w 0x15e446680a300d5 0x4e444580ef167e 0x70c2b2830303fa 0x22ac1c58b2b0f76)) (q (w 0x402888e303fe 0x22ac08985cb1046 0xe4480804703fe 0x7447980070fc2) (w 0xe600080131252 0x364436584f106f9 0x6b4023c1131c66 0x7fc455811301ba))) (q (q (w 0x200c2438037122e 0x238c465891d0032 0x23cc00387e100a2 0xde0008013003a) (w 0x33472988310389 0xdc48089e101a6 0x14447180391256 0x16cc00080131252)) (q (w 0x4009805111c6 0xce00080330027 0xc601980310025 0x4c00380690069) (w 0x44c58287b8806f 0xac27188a50082 0x166c46e83d503c6 0x32c000800f0a0e)))) (q (q (q (w 0xcc2d984e1001e 0x4c00e80d5006e 0x166c01a401d8062 0xcc4d3891a8067) (w 0x4c018801d001e 0x7600081828027 0x4e43e98ce91a71 0x1c3f085af0002)) (q (w 0xc600387e10b62 0x9cc12380ef005d 0x236446e89bd0aca 0x15a42cb8d77002e) (w 0xb2017c0010272 0x15a401780a1002e 0xc42d780010272 0x2faa00bc03102ee))) (q (q (w 0xe2c5b38aeb0bfa 0x28444586330c9a 0x16bc000801d0026 0x5e018801702ee) (w 0x3bc13d80031199 0x7f412384510bbe 0x19340e285651906 0x14447181390026)) (q (w 0x16c4001c001002e 0x173c27a864e802f 0x238c2d98002805b 0xe000801700a2) (w 0x4c00c81270fdd 0xc4508625000a 0xc00e8058802f 0x7844174017802e))))) (q (q (q (q (w 0x87c11d8241031a 0x8c3b380730002 0x16c40008139013e 0x7fc01f4017802e) (w 0x400b80031156 0x78a00bc0350007 0x4c32683d500ae 0xc0078a430002)) (q (w 0x41624003802e 0x5e00087668027 0xb5a00ec0010591 0x4175402f8002) (w 0xce00082168063 0x85201bc00102b5 0x401540398002 0xfe00082ba8057))) (q (q (w 0x47200dc0010035 0x411d40418002 0x13600081f28093 0xb0a027c00101e5) (w 0x9447140018002 0x1cfc49440258fa6 0x116022890080a3 0x1cc16e801d0625)) (q (w 0x26f4494401d8046 0x772029c825115a 0x15e00289bd114e 0x26400b89d500e5) (w 0x1ca02ccd370046 0x186011805d802e 0x18e00380031435 0x22fa032c0030cd1)))) (q (q (q (w 0x172033c0030126 0x19c03281370262 0x1f8202bc06300ae 0x2b74401405d800e) (w 0x6c402980190c66 0x238c3e7808f1346 0x68c3dd80330716 0x25c438d892f06a6)) (q (w 0x208c455810b0a1e 0x121c02540538006 0x22ac1c5882300a6 0x12c02c85c08097) (w 0x199c34a805700ba 0xef4479404b8006 0xc8c001804b00a7 0x2e14013404b8006))) (q (q (w 0x14c001804b00af 0xc45f404b8006 0x19601a804a80b3 0xfc0198d850fb1) (w 0xc032804b001e 0x3c16c804b0c5a 0xce00180650096 0x2c3a01fc21f00c1)) (q (w 0x982025cd711942 0x141c15b836700be 0x19631d8be680bf 0x1df44e08a310095) (w 0x1c7c390820d1306 0x19437982b10e36 0x12e02f850712de 0x24a202fc28d0fc1)))))) (q (q (q (q (q (w 0x16c45540658c4a 0xcc003805e80b7 0x30dc0458dd680bf 0xe2c01985070226) (w 0x243a034c05f00cf 0x1ae001890d10a2 0x165c3bb82c10021 0x12425b892900ca)) (q (w 0x238c3e780c88023 0xdc14e84870552 0x15340e687bb08f2 0xc543aa814d15fa) (w 0x42c789170582 0x4401d8019007e 0x141c024805f028e 0x1ac01786670d2a))) (q (q (w 0xcc25b806900b6 0x40018b848003 0x334c00c87fa8003 0x4600186330a0e) (w 0x168c66980191005 0x18cc01985070022 0x343ec40018002 0xd400040118006)) (q (w 0x42d38010806f 0x1f62008c067006e 0x1f6a01dc00302c2 0x169c01d403f8b1e) (w 0x2cec650403b806a 0x1041bf804b076e 0x1ff415e896f002e 0x166c45289131182)))) (q (q (q (w 0x51c0078507096e 0x4401b803b0032 0x412000c0010066 0x475140118006) (w 0xbfc48040178006 0xc00088f9002e 0x9aa00bc0150003 0x353c5b28055055e)) (q (w 0xc541bf83190202 0xce01780490442 0x2ef40818cd10689 0x23ac2d1801e806f) (w 0x560018001002a 0xc02c8e990049 0x360068015802a 0x3c006803f0fb1))) (q (q (w 0x22fa006c003002a 0x68a00ac003002e 0xdc3e784ff0a82 0x244411841d0216) (w 0xfe44d6802902ba 0x163c2d2891711c6 0x243400681470002 0x2e1400180151156)) (q (w 0x3600180570006 0x169c0084015806a 0x36006800f002a 0x23ac11e800300a6) (w 0x1aa006c003001a 0x188c00684b70b46 0x2b3c27683328023 0x841b5839f005a))))) (q (q (q (q (w 0x253c4c187fb17a2 0x1ddc00c872312b6 0x242431287810ef2 0xc008800d117a) (w 0x3c08240118b46 0xd40018011121a 0x3e0018011121a 0x107423588990039)) (q (w 0x2433383fd0642 0x238c030808f00ea 0x3425b801b00f2 0x2600180010022) (w 0x88c1fe803d0641 0x23c00ac0750cce 0x319c03c88e300c2 0x3425b80010012))) (q (q (w 0x2baa004c0030022 0xe2c00c880306d6 0x18cc00d800d9156 0x4400480510b92) (w 0x5e00780010a86 0x1442e486330019 0x42a180110012 0x169c00b862d001e)) (q (w 0x1bf41844001801e 0x36008808e8013 0x4024801500c1 0xc008800d0b82) (w 0x2006c003170a 0x2432000c00d0056 0x362c78003050e 0xe2007c36b1839)))) (q (q (q (w 0x12404b8315043e 0xc2003c007005e 0x10c713804d0412 0x18410f8319062a) (w 0x2ba008c049005e 0x22ea00ac0030002 0xc031801502ee 0x24aa00bc05d002b)) (q (w 0x400a88f300ee 0xc00a89290b82 0x2b8c5fd88e28037 0x208c3c8853b1382) (w 0x24ac279800f0caa 0x200c1b5890d0b92 0x112007c0010006 0x6400d800f05c6))) (q (q (w 0x22ac49588f3002e 0x40068015122e 0x44c6538b4e801f 0x760898bbe8037) (w 0x1be419983670989 0x742a6859f08fa 0x6b400d83870702 0x11a00dc4f10226)) (q (w 0x6b400d85450a0a 0x742a4401b8226 0x8600e854e803f 0x32e438d8e830011) (w 0x44c0d680210906 0x1312004c01f0a0a 0x2dcc37a8333015a 0x241c38381003a))))))) (q (q (q (w 0x6b400d801f0a0a 0x3448e80191006 0x22ac00780170226 0x3a62002c015000a) (w 0x160018005002a 0xafc2e4836b0895 0x12643b087bb1252 0x10742f0817908f2)) (q (w 0x1d419080b51422 0x200c030822307fa 0x245c495890d0032 0x540028901001a) (w 0x542e080010006 0x13c16a40058006 0x4008891a8013 0x1400680070066))) (q (q (w 0x1cc0218208800f 0x12401780230026 0x13400480270016 0xc6418a8e27074e) (w 0x1c49589170442 0x34002802f0092 0x2e12000c0350002 0x1800101f6)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h16 h28 h32 h44 h52 h56 h58 h59 h64 h74 h96 h106 h108 h110 h120 h122 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2735175 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3956,(R u1 Z3 1),(R u1 Z3 1)⟩,Z928,Z1810,(R u56 (R u52 Z2866 52) 56)⟩,⟨⟨Z184,Z4036,Z184,Z184⟩,(R u85 Z1109 85),Z2022,(R Z3259 u123 123)⟩,⟨⟨Z512,Z4138,Z512,Z512⟩,Z1341,Z2383,Z3564⟩,⟨Z681,(R u32 Z1554 32),Z2636,Z3864⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3975,(R u1 Z38 1),(R u1 Z38 1)⟩,Z971,(R u37 Z1873 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R Z326 u5 5),Z4056,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1159 85),Z2064,Z3322⟩,⟨⟨Z542,Z4158,Z542,Z542⟩,Z1423,Z2411,Z3618⟩,⟨(R Z747 u16 16),Z1595,(R u52 Z2657 52),Z3895⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3997,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1037 u116 116),(R u37 Z1909 37),(R u121 Z3137 121)⟩,⟨⟨Z400,Z4089,Z400,Z400⟩,Z1214,(R (R Z2195 u44 44) u59 59),Z3424⟩,⟨Z561,(R u21 Z1467 21),Z2432,Z3716⟩,⟨Z810,(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2742 85) 101),Z3918⟩⟩,⟨⟨⟨Z156,Z4016,Z156,Z156⟩,(R u85 Z1073 85),(R u37 Z1962 37),(R (R Z3207 u110 110) u122 122)⟩,⟨⟨(R u65 Z447 65),Z4109,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1274 121),(R u101 Z2317 101),Z3465⟩,⟨Z618,(R u32 Z1511 32),(R (R Z2487 u108 108) u110 110),Z3776⟩,⟨(R u85 (R u65 Z873 65) 85),(R u106 Z1758 106),Z2806,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3961,(R u65 Z19 65),(R u65 Z19 65)⟩,Z934,Z1817,(R u56 (R u52 Z2878 52) 56)⟩,⟨⟨Z189,Z4041,Z189,Z189⟩,Z1128,Z2029,Z3291⟩,⟨⟨Z517,Z4142,Z517,Z517⟩,(R (R Z1366 u28 28) u59 59),Z2389,Z3570⟩,⟨(R Z695 u16 16),(R u32 Z1559 32),(R (R Z2644 u116 116) u123 123),Z3873⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3981,(R u65 Z64 65),(R u65 Z64 65)⟩,Z982,(R u37 (R Z1888 u5 5) 37),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z343,Z4060,Z343,Z343⟩,(R u85 Z1169 85),(R u121 (R u106 Z2096 106) 121),Z3328⟩,⟨⟨Z546,Z4165,Z546,Z546⟩,Z1430,Z2415,Z3647⟩,⟨Z766,Z1599,(R u52 Z2661 52),Z3901⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4001,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1041 u116 116),Z1931,(R u121 Z3150 121)⟩,⟨⟨Z404,Z4093,Z404,Z404⟩,(R (R Z1233 u96 96) u120 120),(R (R Z2219 u108 108) u123 123),Z3436⟩,⟨(R (R (R Z586 u10 10) u16 16) u28 28),(R u85 Z1484 85),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3733⟩,⟨Z818,(R u101 (R u65 Z1703 65) 101),(R u56 Z2764 56),Z3922⟩⟩,⟨⟨⟨Z164,Z4021,Z164,Z164⟩,(R u21 Z1078 21),(R u101 Z1986 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u106 (R u74 Z489 74) 106),Z4124,(R u106 (R u74 Z489 74) 106),(R u106 (R u74 Z489 74) 106)⟩,Z1288,Z2332,Z3500⟩,⟨(R Z643 u5 5),(R u32 Z1515 32),Z2541,Z3829⟩,⟨Z897,Z1773,Z2823,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3965,(R u65 Z25 65),(R u65 Z25 65)⟩,Z945,Z1845,(R u57 Z2928 57)⟩,⟨⟨Z284,Z4045,Z284,Z284⟩,(R u21 Z1133 21),Z2046,(R (R Z3312 u96 96) u120 120)⟩,⟨⟨Z521,Z4147,Z521,Z521⟩,Z1375,Z2394,Z3578⟩,⟨(R u74 Z703 74),(R u32 Z1563 32),(R u52 Z2649 52),Z3878⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3985,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z989,(R u101 Z1894 101),Z3105⟩,⟨⟨(R Z352 u69 69),Z4079,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u32 Z1187 32),(R u121 Z2109 121),Z3339⟩,⟨Z551,Z1440,Z2420,Z3656⟩,⟨Z773,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u56 (R u52 Z2665 52) 56),Z3906⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4006,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1937 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u1 Z423 1),Z4100,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u57 Z1242 57),Z2276,Z3446⟩,⟨(R (R (R (R Z591 u10 10) u16 16) u28 28) u44 44),Z1496,Z2469,Z3749⟩,⟨(R Z829 u96 96),Z1750,(R u56 Z2768 56),Z3927⟩⟩,⟨⟨⟨Z175,Z4026,Z175,Z175⟩,(R u21 Z1085 21),(R u101 Z1996 101),Z3239⟩,⟨⟨(R u106 (R u74 Z498 74) 106),Z4128,(R u106 (R u74 Z498 74) 106),(R u106 (R u74 Z498 74) 106)⟩,(R (R Z1313 u10 10) u58 58),Z2344,Z3519⟩,⟨Z648,Z1519,Z2586,Z3835⟩,⟨Z906,Z1788,Z2850,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3971,(R u65 Z32 65),(R u65 Z32 65)⟩,Z967,(R Z1867 u116 116),(R u121 Z2941 121)⟩,⟨⟨(R Z295 u69 69),Z4051,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u21 Z1143 21),Z2055,Z3317⟩,⟨⟨Z532,Z4152,Z532,Z532⟩,(R Z1391 u123 123),Z2400,Z3613⟩,⟨Z724,Z1572,(R u56 (R u52 Z2653 52) 56),Z3882⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3991,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1023,(R u101 (R Z1904 u69 69) 101),(R u57 Z3117 57)⟩,⟨⟨(R Z379 u16 16),Z4085,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u56 (R u32 Z1197 32) 56),Z2188,Z3378⟩,⟨Z557,(R Z1446 u96 96),Z2426,Z3666⟩,⟨Z804,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u37 (R u21 Z2716 21) 37),Z3911⟩⟩,⟨⟨⟨Z149,Z4012,Z149,Z149⟩,(R u85 Z1064 85),Z1958,Z3188⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4105,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,Z1256,(R u37 Z2291 37),Z3454⟩,⟨(R u74 Z602 74),(R u32 Z1504 32),(R (R Z2483 u108 108) u110 110),Z3760⟩,⟨(R u21 (R u1 Z847 1) 21),Z1754,Z2799,Z3932⟩⟩,⟨⟨⟨Z180,Z4031,Z180,Z180⟩,(R u85 Z1105 85),Z2011,Z3247⟩,⟨⟨(R u106 (R u74 Z503 74) 106),Z4133,(R u106 (R u74 Z503 74) 106),(R u106 (R u74 Z503 74) 106)⟩,(R u74 Z1322 74),(R Z2352 u42 42),Z3525⟩,⟨Z657,Z1544,(R (R Z2593 u116 116) u122 122),Z3859⟩,⟨Z923,Z1799,(R Z2855 u120 120),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3958,(R u1 Z5 1),(R u1 Z5 1)⟩,Z929,Z1811,(R u56 Z2869 56)⟩,⟨⟨Z185,Z4037,Z185,Z185⟩,(R u85 Z1110 85),(R u56 Z2025 56),(R Z3260 u123 123)⟩,⟨⟨Z513,Z4139,Z513,Z513⟩,(R (R Z1363 u28 28) u59 59),Z2385,Z3566⟩,⟨Z691,(R u32 Z1556 32),Z2639,Z3866⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3978,(R u1 Z39 1),(R u1 Z39 1)⟩,Z972,(R u37 Z1875 37),Z3052⟩,⟨⟨Z331,Z4057,Z331,Z331⟩,(R u85 Z1166 85),(R u57 Z2076 57),Z3323⟩,⟨⟨Z543,Z4159,Z543,Z543⟩,Z1424,Z2412,Z3619⟩,⟨(R Z749 u16 16),Z1596,(R u56 (R u52 Z2658 52) 56),Z3896⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3998,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1038 u116 116),(R u37 Z1910 37),(R u121 Z3138 121)⟩,⟨⟨Z401,Z4090,Z401,Z401⟩,Z1220,(R Z2196 u59 59),Z3432⟩,⟨Z562,Z1470,Z2435,Z3719⟩,⟨Z812,(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2745 85) 101),Z3919⟩⟩,⟨⟨⟨Z158,Z4017,Z158,Z158⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1970 37),(R (R Z3209 u110 110) u122 122)⟩,⟨⟨(R u65 Z449 65),Z4111,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1277 121),(R u101 Z2320 101),Z3467⟩,⟨Z621,(R u32 Z1512 32),Z2488,Z3780⟩,⟨(R u85 (R u65 Z875 65) 85),Z1761,(R u56 Z2811 56),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3962,(R u65 Z21 65),(R u65 Z21 65)⟩,Z936,Z1818,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z247,Z4042,Z247,Z247⟩,Z1129,(R u56 Z2031 56),Z3293⟩,⟨⟨Z518,Z4143,Z518,Z518⟩,Z1368,Z2390,Z3572⟩,⟨(R (R Z697 u10 10) u16 16),(R u32 Z1560 32),(R (R Z2645 u116 116) u123 123),Z3874⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3982,(R u65 Z65 65),(R u65 Z65 65)⟩,Z983,(R u101 Z1889 101),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z344,Z4062,Z344,Z344⟩,(R u85 Z1170 85),(R u121 (R u106 Z2100 106) 121),Z3331⟩,⟨⟨Z547,Z4166,Z547,Z547⟩,Z1434,Z2416,Z3649⟩,⟨Z770,(R Z1600 u96 96),(R u52 Z2662 52),Z3902⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4002,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1044 21),(R u101 Z1932 101),Z3155⟩,⟨⟨Z405,Z4097,Z405,Z405⟩,(R (R Z1234 u96 96) u120 120),(R (R Z2220 u108 108) u123 123),Z3437⟩,⟨(R (R (R (R Z588 u10 10) u16 16) u28 28) u44 44),(R u85 Z1487 85),(R (R Z2459 u16 16) u64 64),Z3742⟩,⟨Z821,(R u101 (R u65 Z1704 65) 101),(R u56 Z2765 56),Z3923⟩⟩,⟨⟨⟨Z172,Z4022,Z172,Z172⟩,(R u21 Z1079 21),(R u101 Z1987 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u74 Z491 74),Z4125,(R u74 Z491 74),(R u74 Z491 74)⟩,(R (R Z1310 u28 28) u58 58),Z2333,Z3501⟩,⟨(R Z644 u5 5),(R u32 Z1516 32),(R u52 Z2554 52),Z3830⟩,⟨Z898,Z1774,Z2824,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3967,(R u65 Z26 65),(R u65 Z26 65)⟩,Z954,Z1848,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z287,Z4047,Z287,Z287⟩,(R u21 Z1140 21),Z2048,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨Z522,Z4148,Z522,Z522⟩,Z1384,Z2395,Z3579⟩,⟨(R u74 Z708 74),Z1566,(R u52 Z2650 52),Z3879⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3986,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u52 Z1005 52),(R u101 Z1895 101),(R u57 Z3106 57)⟩,⟨⟨Z353,Z4080,Z353,Z353⟩,(R u32 Z1190 32),(R u106 (R u74 Z2152 74) 106),Z3341⟩,⟨Z554,(R Z1441 u96 96),Z2421,Z3658⟩,⟨Z774,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R u56 (R u52 Z2666 52) 56),Z3908⟩⟩,⟨⟨⟨Z139,Z4007,Z139,Z139⟩,(R u85 Z1060 85),(R u101 Z1938 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R Z429 u10 10),Z4101,(R Z429 u10 10),(R Z429 u10 10)⟩,(R u57 Z1245 57),(R u37 Z2278 37),Z3447⟩,⟨(R u74 Z592 74),Z1500,Z2471,Z3756⟩,⟨Z830,Z1751,Z2796,Z3928⟩⟩,⟨⟨⟨Z176,Z4027,Z176,Z176⟩,Z1102,(R u101 Z1997 101),Z3240⟩,⟨⟨(R u74 Z499 74),Z4130,(R u74 Z499 74),(R u74 Z499 74)⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),Z2345,Z3521⟩,⟨Z651,Z1520,(R (R Z2588 u116 116) u122 122),Z3840⟩,⟨Z920,Z1796,Z2851,Z3948⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3972,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z968,(R (R Z1868 u108 108) u116 116),(R u121 Z2942 121)⟩,⟨⟨(R Z298 u69 69),Z4052,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1156 85),(R Z2058 u120 120),Z3318⟩,⟨⟨Z538,Z4153,Z538,Z538⟩,(R Z1392 u123 123),Z2401,Z3614⟩,⟨Z736,Z1579,(R u56 (R u52 Z2654 52) 56),Z3883⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3992,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1026,Z1905,(R u57 Z3118 57)⟩,⟨⟨Z383,Z4086,Z383,Z383⟩,(R u32 Z1199 32),(R (R Z2191 u44 44) u59 59),Z3388⟩,⟨Z558,Z1447,Z2427,Z3668⟩,⟨Z805,Z1659,(R u37 (R u21 Z2719 21) 37),Z3915⟩⟩,⟨⟨⟨Z150,Z4013,Z150,Z150⟩,(R u85 Z1065 85),(R u37 Z1959 37),Z3199⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4106,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,(R u121 Z1265 121),(R u37 Z2296 37),Z3456⟩,⟨(R u74 Z603 74),Z1506,(R (R Z2484 u108 108) u110 110),Z3762⟩,⟨(R u21 (R u1 Z849 1) 21),(R u106 Z1755 106),(R Z2800 u120 120),Z3933⟩⟩,⟨⟨⟨Z181,Z4032,Z181,Z181⟩,(R u85 Z1106 85),Z2016,Z3252⟩,⟨⟨(R u106 (R u74 Z504 74) 106),Z4134,(R u106 (R u74 Z504 74) 106),(R u106 (R u74 Z504 74) 106)⟩,(R u74 Z1326 74),(R Z2354 u42 42),Z3530⟩,⟨(R Z665 u69 69),Z1546,Z2594,Z3860⟩,⟨Z924,Z1800,(R Z2856 u120 120),Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3959,(R u1 Z16 1),(R u1 Z16 1)⟩,Z930,Z1813,(R u56 (R u52 Z2871 52) 56)⟩,⟨⟨Z186,Z4038,Z186,Z186⟩,(R u85 Z1111 85),Z2026,(R Z3262 u123 123)⟩,⟨⟨Z515,Z4140,Z515,Z515⟩,(R (R Z1364 u28 28) u59 59),Z2387,Z3568⟩,⟨(R (R Z692 u10 10) u16 16),(R u32 Z1557 32),(R (R Z2641 u116 116) u123 123),Z3868⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3979,(R u1 Z41 1),(R u1 Z41 1)⟩,Z980,(R u37 Z1879 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z334,Z4058,Z334,Z334⟩,(R u85 Z1167 85),(R u57 Z2080 57),Z3325⟩,⟨⟨Z544,Z4160,Z544,Z544⟩,Z1428,Z2413,Z3620⟩,⟨Z753,Z1597,(R u56 (R u52 Z2659 52) 56),Z3899⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3999,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1039 u116 116),(R u37 Z1913 37),(R u121 Z3143 121)⟩,⟨⟨Z402,Z4091,Z402,Z402⟩,(R (R Z1230 u96 96) u120 120),Z2207,Z3433⟩,⟨Z563,(R u85 Z1475 85),Z2437,Z3722⟩,⟨Z814,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2746 85) 101),Z3920⟩⟩,⟨⟨⟨Z159,Z4018,Z159,Z159⟩,Z1076,(R u37 Z1972 37),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨(R u74 Z486 74),Z4112,(R u74 Z486 74),(R u74 Z486 74)⟩,(R u121 Z1280 121),(R u101 Z2322 101),Z3488⟩,⟨Z622,(R u32 Z1513 32),(R u121 Z2516 121),Z3823⟩,⟨Z883,Z1765,(R u56 Z2814 56),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3963,(R u65 Z22 65),(R u65 Z22 65)⟩,Z941,Z1825,(R u57 Z2924 57)⟩,⟨⟨Z264,Z4043,Z264,Z264⟩,(R u21 Z1130 21),Z2042,Z3296⟩,⟨⟨Z519,Z4145,Z519,Z519⟩,Z1369,Z2391,Z3574⟩,⟨(R u74 Z698 74),(R u32 Z1561 32),(R Z2646 u123 123),Z3875⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3983,(R u65 Z68 65),(R u65 Z68 65)⟩,Z985,(R u101 Z1890 101),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z346,Z4063,Z346,Z346⟩,(R u85 Z1171 85),(R u121 Z2102 121),Z3333⟩,⟨⟨Z548,Z4167,Z548,Z548⟩,Z1435,Z2417,Z3652⟩,⟨Z771,(R Z1601 u96 96),(R u52 Z2663 52),Z3904⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4003,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1046 21),(R u101 Z1934 101),Z3158⟩,⟨⟨Z406,Z4098,Z406,Z406⟩,Z1235,(R (R Z2221 u108 108) u123 123),Z3439⟩,⟨(R (R (R Z589 u10 10) u28 28) u44 44),(R u85 Z1490 85),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3746⟩,⟨(R Z826 u96 96),Z1712,(R u56 Z2766 56),Z3924⟩⟩,⟨⟨⟨Z173,Z4024,Z173,Z173⟩,(R u21 Z1080 21),(R u101 Z1988 101),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u106 (R u74 Z492 74) 106),Z4126,(R u106 (R u74 Z492 74) 106),(R u106 (R u74 Z492 74) 106)⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),Z2339,Z3505⟩,⟨Z645,Z1517,(R Z2566 u58 58),Z3832⟩,⟨Z901,Z1782,Z2832,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3968,(R u65 Z27 65),(R u65 Z27 65)⟩,Z956,(R (R Z1865 u108 108) u116 116),(R u121 Z2939 121)⟩,⟨⟨Z288,Z4048,Z288,Z288⟩,(R u21 Z1141 21),Z2050,(R (R Z3315 u96 96) u120 120)⟩,⟨⟨Z528,Z4149,Z528,Z528⟩,(R Z1389 u123 123),Z2398,Z3593⟩,⟨(R u74 Z709 74),Z1569,(R u52 Z2651 52),Z3880⟩⟩,⟨⟨⟨Z88,Z3989,Z88,Z88⟩,Z1017,(R u101 Z1896 101),(R u57 Z3111 57)⟩,⟨⟨Z372,Z4083,Z372,Z372⟩,(R u56 (R u32 Z1191 32) 56),(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3351⟩,⟨Z555,(R Z1442 u96 96),Z2424,Z3661⟩,⟨Z775,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R u52 Z2667 52),Z3909⟩⟩,⟨⟨⟨Z141,Z4008,Z141,Z141⟩,(R u85 Z1061 85),(R u101 Z1941 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4102,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,(R u57 Z1248 57),(R u37 Z2281 37),Z3449⟩,⟨(R u74 Z594 74),(R u32 Z1501 32),Z2481,Z3758⟩,⟨(R u21 (R u1 Z836 1) 21),(R u106 Z1752 106),Z2797,Z3930⟩⟩,⟨⟨⟨Z177,Z4028,Z177,Z177⟩,(R u85 Z1103 85),(R u101 Z1998 101),Z3245⟩,⟨⟨(R u106 (R u74 Z500 74) 106),Z4131,(R u106 (R u74 Z500 74) 106),(R u106 (R u74 Z500 74) 106)⟩,Z1316,Z2349,Z3522⟩,⟨Z654,Z1533,(R (R Z2589 u116 116) u122 122),Z3854⟩,⟨Z921,Z1797,Z2852,Z3949⟩⟩⟩,⟨⟨⟨⟨Z35,Z3973,Z35,Z35⟩,Z969,(R (R Z1869 u108 108) u116 116),(R u121 Z2943 121)⟩,⟨⟨Z300,Z4053,Z300,Z300⟩,(R u85 Z1157 85),(R Z2060 u120 120),Z3320⟩,⟨⟨Z539,Z4156,Z539,Z539⟩,(R Z1393 u123 123),Z2402,Z3615⟩,⟨Z740,Z1591,(R u52 Z2655 52),Z3885⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3993,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1029,(R u37 Z1907 37),Z3129⟩,⟨⟨Z389,Z4087,Z389,Z389⟩,(R u56 (R u32 Z1200 32) 56),(R (R Z2193 u44 44) u59 59),Z3395⟩,⟨Z559,(R u21 Z1449 21),Z2428,Z3670⟩,⟨Z807,(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2720 21) 37),Z3916⟩⟩,⟨⟨⟨Z152,Z4014,Z152,Z152⟩,(R u85 Z1066 85),(R u37 Z1960 37),(R (R Z3205 u110 110) u122 122)⟩,⟨⟨(R u65 Z443 65),Z4107,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1268 121),Z2299,Z3458⟩,⟨(R u74 Z605 74),Z1507,(R Z2485 u110 110),Z3763⟩,⟨(R u85 (R u65 Z862 65) 85),(R u106 Z1756 106),(R Z2802 u120 120),Z3934⟩⟩,⟨⟨⟨Z182,Z4033,Z182,Z182⟩,(R u85 Z1107 85),(R u56 Z2019 56),Z3257⟩,⟨⟨(R u106 (R u74 Z505 74) 106),Z4135,(R u106 (R u74 Z505 74) 106),(R u106 (R u74 Z505 74) 106)⟩,(R u74 Z1328 74),(R Z2355 u42 42),Z3560⟩,⟨(R Z669 u69 69),(R Z1547 u96 96),Z2613,Z3861⟩,⟨Z925,Z1801,(R u56 (R u52 Z2860 52) 56),Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3960,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z933,Z1814,(R u56 (R u52 Z2872 52) 56)⟩,⟨⟨Z187,Z4040,Z187,Z187⟩,(R u85 Z1112 85),(R u56 Z2028 56),(R Z3263 u123 123)⟩,⟨⟨Z516,Z4141,Z516,Z516⟩,(R (R Z1365 u28 28) u59 59),Z2388,Z3569⟩,⟨(R (R Z694 u10 10) u16 16),(R u32 Z1558 32),(R (R Z2642 u116 116) u123 123),Z3870⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3980,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z981,(R u37 Z1882 37),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z335,Z4059,Z335,Z335⟩,(R u85 Z1168 85),(R u121 (R u106 Z2093 106) 121),Z3327⟩,⟨⟨Z545,Z4161,Z545,Z545⟩,Z1429,Z2414,Z3645⟩,⟨Z760,Z1598,(R u56 (R u52 Z2660 52) 56),Z3900⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4000,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1040 u116 116),(R u37 Z1914 37),(R u121 Z3144 121)⟩,⟨⟨Z403,Z4092,Z403,Z403⟩,(R (R Z1232 u96 96) u120 120),(R (R Z2217 u108 108) u123 123),Z3434⟩,⟨Z565,(R u85 Z1481 85),(R (R Z2456 u44 44) u64 64),Z3724⟩,⟨Z816,(R u101 (R u65 Z1698 65) 101),Z2753,Z3921⟩⟩,⟨⟨⟨Z161,Z4020,Z161,Z161⟩,(R u21 Z1077 21),(R u101 Z1985 101),Z3211⟩,⟨⟨(R u74 Z488 74),Z4113,(R u74 Z488 74),(R u74 Z488 74)⟩,Z1282,(R Z2325 u110 110),Z3491⟩,⟨(R Z642 u5 5),(R u32 Z1514 32),Z2537,Z3825⟩,⟨Z894,Z1770,(R u56 Z2815 56),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3964,(R u65 Z23 65),(R u65 Z23 65)⟩,Z944,(R Z1840 u44 44),(R u57 Z2925 57)⟩,⟨⟨(R Z270 u5 5),Z4044,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1131 21),Z2044,Z3302⟩,⟨⟨Z520,Z4146,Z520,Z520⟩,Z1372,Z2392,Z3575⟩,⟨(R u74 Z702 74),(R u32 Z1562 32),(R u56 (R u52 Z2648 52) 56),Z3876⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3984,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z988,(R u101 Z1891 101),(R (R (R Z3104 u108 108) u116 116) u122 122)⟩,⟨⟨(R Z349 u69 69),Z4064,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1182,(R u121 Z2106 121),Z3337⟩,⟨Z550,Z1436,Z2418,Z3654⟩,⟨Z772,(R u32 Z1608 32),(R u56 (R u52 Z2664 52) 56),Z3905⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4004,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1057 21),(R u101 Z1935 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4099,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u57 Z1239 57),(R Z2222 u123 123),Z3441⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u85 Z1493 85),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3747⟩,⟨(R Z827 u96 96),(R u106 Z1749 106),(R u56 Z2767 56),Z3926⟩⟩,⟨⟨⟨Z174,Z4025,Z174,Z174⟩,(R u21 Z1081 21),(R u101 Z1995 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u106 (R u74 Z495 74) 106),Z4127,(R u106 (R u74 Z495 74) 106),(R u106 (R u74 Z495 74) 106)⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),Z2343,Z3517⟩,⟨Z647,Z1518,Z2574,Z3833⟩,⟨Z903,Z1785,Z2849,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3969,(R u65 Z31 65),(R u65 Z31 65)⟩,Z959,(R Z1866 u108 108),(R u121 Z2940 121)⟩,⟨⟨Z289,Z4049,Z289,Z289⟩,(R u21 Z1142 21),Z2052,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨Z531,Z4151,Z531,Z531⟩,(R Z1390 u123 123),Z2399,Z3610⟩,⟨(R Z721 u110 110),Z1571,(R u56 (R u52 Z2652 52) 56),Z3881⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3990,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1020,(R u101 Z1898 101),(R u57 Z3112 57)⟩,⟨⟨(R Z377 u16 16),Z4084,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u32 Z1193 32),Z2170,Z3372⟩,⟨Z556,(R Z1443 u96 96),Z2425,Z3665⟩,⟨Z776,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u37 (R u21 Z2710 21) 37),Z3910⟩⟩,⟨⟨⟨Z146,Z4011,Z146,Z146⟩,(R u85 Z1062 85),(R Z1957 u110 110),Z3186⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4104,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,(R u57 Z1251 57),(R u37 Z2285 37),Z3452⟩,⟨Z599,(R u32 Z1503 32),(R (R Z2482 u108 108) u110 110),Z3759⟩,⟨(R u21 (R u1 Z842 1) 21),(R u106 Z1753 106),Z2798,Z3931⟩⟩,⟨⟨⟨Z179,Z4029,Z179,Z179⟩,(R u85 Z1104 85),(R u101 Z2000 101),Z3246⟩,⟨⟨(R u106 (R u74 Z501 74) 106),Z4132,(R u106 (R u74 Z501 74) 106),(R u106 (R u74 Z501 74) 106)⟩,(R u74 Z1317 74),(R Z2351 u42 42),Z3524⟩,⟨Z656,Z1536,(R (R Z2591 u116 116) u122 122),Z3858⟩,⟨Z922,Z1798,(R Z2853 u120 120),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3974,(R u1 Z36 1),(R u1 Z36 1)⟩,Z970,(R (R Z1870 u108 108) u116 116),(R u121 Z2944 121)⟩,⟨⟨(R Z323 u5 5),Z4055,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1158 85),(R Z2061 u120 120),Z3321⟩,⟨⟨Z541,Z4157,Z541,Z541⟩,Z1422,Z2409,Z3616⟩,⟨Z743,Z1592,(R u52 Z2656 52),Z3886⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3994,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1036,(R u37 Z1908 37),(R u121 Z3132 121)⟩,⟨⟨Z395,Z4088,Z395,Z395⟩,(R u56 (R u32 Z1202 32) 56),(R (R Z2194 u44 44) u59 59),Z3403⟩,⟨Z560,(R u21 Z1461 21),Z2429,Z3677⟩,⟨Z808,(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2736 85) 101),Z3917⟩⟩,⟨⟨⟨Z155,Z4015,Z155,Z155⟩,(R u85 Z1068 85),(R u37 Z1961 37),(R Z3206 u122 122)⟩,⟨⟨(R u65 Z446 65),Z4108,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 Z1271 121),(R u101 Z2316 101),Z3460⟩,⟨(R Z616 u108 108),Z1510,(R Z2486 u108 108),Z3764⟩,⟨(R u85 (R u65 Z868 65) 85),Z1757,(R Z2803 u120 120),Z3935⟩⟩,⟨⟨⟨Z183,Z4034,Z183,Z183⟩,(R u85 Z1108 85),(R u56 Z2021 56),(R Z3258 u123 123)⟩,⟨⟨(R u74 Z506 74),Z4136,(R u74 Z506 74),(R u74 Z506 74)⟩,(R Z1336 u122 122),Z2382,Z3563⟩,⟨Z671,Z1553,Z2632,Z3863⟩,⟨Z927,Z1808,(R u56 Z2863 56),Z3955⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
