import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s2730340 : Store4 := (node (node (node (node (node (lf 155655) (lf 1053944579064430754) (lf 12396576851988690042896) (lf 3408183)) (node (lf 7379382255801213173892) (lf 6863008549520194945170) (lf 1843297) (lf 3408255)) (node (lf 14429642887) (lf 16845889723) (lf 9372022478413690945710) (lf 125355600674856)) (node (lf 319523) (lf 1876169) (lf 17249067201) (lf 16644833376))) (node (node (lf 1122437) (lf 1433647) (lf 14899929286) (lf 3342663)) (node (lf 13892968591) (lf 11437260579116744491030) (lf 15906676901) (lf 10201096216)) (node (lf 828750302635278472) (lf 139100905971885) (lf 2056419) (lf 139650057355316)) (node (lf 99517145063557) (lf 127007083520135) (lf 3293443) (lf 16913358972))) (node (node (lf 11208417415) (lf 35737416622097) (lf 1794205) (lf 3375457)) (node (lf 97866870866067) (lf 101717107974313) (lf 6778593321) (lf 117658213859356)) (node (lf 10805813403) (lf 140200686117051) (lf 16980599003) (lf 125357211287616)) (node (lf 100617059377319) (lf 1794255) (lf 3277079) (lf 100617059377319))) (node (node (lf 84122371432583) (lf 12953460905) (lf 140202833862875) (lf 3482023)) (node (lf 47832446984199) (lf 136902151184553) (lf 139104127590573) (lf 15033720928)) (node (lf 10805813393) (lf 175926223028272) (lf 2089087) (lf 125357748158536)) (node (lf 101716168335525) (lf 16040730831) (lf 3227943) (lf 101716168335525)))) (node (node (node (lf 1335429) (lf 7315267629) (lf 14027448465) (lf 3522871)) (node (lf 9887797121270329483268) (lf 1387137825643986964) (lf 193520556818512) (lf 98965710602256)) (node (lf 13745439023113) (lf 106115557187765) (lf 17248919729) (lf 138549740404776)) (node (lf 1466531) (lf 1630279) (lf 17249050849) (lf 15772450916))) (node (node (lf 1105927) (lf 7449468967) (lf 122060220711062) (lf 3293515)) (node (lf 10035389090457605750792) (lf 1396149973036613654) (lf 13208364209366475784230) (lf 125354526933016)) (node (lf 10537361555) (lf 9298023808193998979228) (lf 2097401) (lf 117659958689846)) (node (lf 125906229436549) (lf 127008023044231) (lf 3449251) (lf 17047683198))) (node (node (lf 1122313) (lf 11215841098488869093392) (lf 2072733) (lf 3514795)) (node (lf 15944596496389) (lf 106115288719513) (lf 1941739) (lf 16644276252)) (node (lf 12819112087) (lf 12953575599) (lf 16846119099) (lf 16644571200)) (node (lf 127005875314855) (lf 5436448781) (lf 3490073) (lf 127005875314855))) (node (node (lf 110511187370119) (lf 1466419) (lf 15101321431) (lf 3252619)) (node (lf 100615582834835) (lf 9150449853405433594024) (lf 69826438291503) (lf 2031779)) (node (lf 15100813465) (lf 21475369008) (lf 1720444884026638398) (lf 138551887888456)) (node (lf 828759099802173604) (lf 13893165199) (lf 3244331) (lf 828759099802173604)))) (node (node (node (lf 89070240841860) (lf 11879686285) (lf 6107619411) (lf 3408193)) (node (lf 95118293082253) (lf 103915996995749) (lf 1153045214564843680) (lf 16644177936)) (node (lf 153933305790472) (lf 139100906021045) (lf 130857723101360) (lf 12080144436)) (node (lf 29139809902597) (lf 56630687948871) (lf 141303956119745) (lf 15435915366))) (node (node (lf 2617368583) (lf 12819226791) (lf 1827035) (lf 3211601)) (node (lf 7674638256168252850316) (lf 101717107859607) (lf 130857387704518) (lf 16644243480)) (node (lf 12550627475) (lf 35738356211759) (lf 17181909176) (lf 15772074038)) (node (lf 8412526040113556504708) (lf 5436416071) (lf 3178761) (lf 8412526040113556504708))) (node (node (lf 13745036271621) (lf 12953460911) (lf 69825498701915) (lf 3359079)) (node (lf 10182728842672787832836) (lf 136901614297241) (lf 1941613) (lf 12080021539)) (node (lf 10403111055) (lf 140200551866551) (lf 208915598884972) (lf 14362001475)) (node (lf 127005875298439) (lf 5436465223) (lf 3391773) (lf 127005875298439))) (node (node (lf 110510650499205) (lf 3959873587) (lf 140202699612375) (lf 3375485)) (node (lf 14429659287) (lf 4228341787) (lf 16040911055) (lf 17046986878)) (node (lf 88521223381137) (lf 9445602264933595545776) (lf 1153061709118423230) (lf 126458199326806)) (node (lf 828759099802157192) (lf 8781650092566125265038) (lf 3178801) (lf 828759099802157192)))) (node (node (node (lf 2483101701) (lf 15906218149) (lf 1540282755446358038) (lf 3522881)) (node (lf 96216999387271) (lf 103366241173668) (lf 1053968771944571042) (lf 92369177608216)) (node (lf 828750302635278472) (lf 106115557073053) (lf 1007667) (lf 125356405981236)) (node (lf 88255274378863047984037892) (lf 127007486189767) (lf 3195139) (lf 139653412798566))) (node (node (lf 11208302727) (lf 16040452239) (lf 14967070875) (lf 3539287)) (node (lf 1543675923) (lf 828762948696850582) (lf 1071983720075411622) (lf 92369446043676)) (node (lf 1286173) (lf 69823216672815) (lf 8389615675) (lf 12885450816)) (node (lf 56628540153895) (lf 13490512009) (lf 3457297) (lf 56628540153895))) (node (node (lf 40133852274697) (lf 11879686313) (lf 69825364451415) (lf 3211631)) (node (lf 30238247673863) (lf 101716973658265) (lf 13429720636300764741676) (lf 12885426211)) (node (lf 999903581619568782) (lf 17114325175) (lf 17249050875) (lf 16912449603)) (node (lf 26940786663461) (lf 7449731143) (lf 3178789) (lf 26940786663461))) (node (node (lf 92919001391241) (lf 12148170899) (lf 14967038159) (lf 3506557)) (node (lf 12282159251) (lf 12685107355) (lf 16040714415) (lf 11274838056)) (node (lf 123708011454617) (lf 9445602263833815416992) (lf 17249067261) (lf 139652339056726)) (node (lf 1925293) (lf 53331750395977) (lf 3424565) (lf 1925293))))) (node (node (node (node (lf 9518817198302440767492) (lf 1417261) (lf 14027448521) (lf 3424567)) (node (lf 7379454317793297612932) (lf 1482805) (lf 193520556818512) (lf 3441023)) (node (lf 14429905047) (lf 12550824091) (lf 17248936173) (lf 126455112319016)) (node (lf 417827) (lf 1646725) (lf 17249050873) (lf 138553498501216))) (node (node (lf 11074117765) (lf 4228259887) (lf 14899929238) (lf 3162443)) (node (lf 927837190414786694) (lf 1396149973036711974) (lf 129757741858980) (lf 109961363914776)) (node (lf 101165808427144) (lf 9298023808194401697964) (lf 2056371) (lf 105565330604086)) (node (lf 125906229469349) (lf 127008023109831) (lf 3326211) (lf 17046683755))) (node (node (lf 13355901063) (lf 35737416605737) (lf 16980336797) (lf 3408225)) (node (lf 15944596496403) (lf 101717107974297) (lf 893035) (lf 123155772080156)) (node (lf 10537361549) (lf 106115691372719) (lf 16980598971) (lf 126456722931776)) (node (lf 96218610196615) (lf 1925327) (lf 3375385) (lf 96218610196615))) (node (node (lf 92918464454791) (lf 11879653521) (lf 15101321435) (lf 3359091)) (node (lf 10256777027746147745798) (lf 136902151184537) (lf 1135037413930598572) (lf 15302156388)) (node (lf 12953329821) (lf 21475369022) (lf 1720444884832075870) (lf 126457259802696)) (node (lf 101716705222823) (lf 14027448463) (lf 3309863) (lf 101716705222823)))) (node (node (node (lf 1204359) (lf 7315234853) (lf 15101206729) (lf 3522875)) (node (lf 9887797121271134789636) (lf 169328347742228) (lf 23623114832) (lf 100065222246416)) (node (lf 1261021641035644936) (lf 106115557187741) (lf 17248690353) (lf 139649252048936)) (node (lf 1859747) (lf 47834058006599) (lf 17249050817) (lf 16644866148))) (node (node (lf 1543577607) (lf 7449600047) (lf 1794139) (lf 3342667)) (node (lf 6493974569610265067656) (lf 11437260579116744491030) (lf 131407143526599) (lf 126454038577176)) (node (lf 12550643867) (lf 1564735) (lf 17181909176) (lf 123157516910646)) (node (lf 6641602578041397330052) (lf 963883583378350214) (lf 3514795) (lf 139654889193596))) (node (node (lf 13745036271623) (lf 106114751783081) (lf 138553499271324) (lf 3539297)) (node (lf 29139004497941) (lf 136902151184567) (lf 1958123) (lf 138548935098396)) (node (lf 14966595735) (lf 140200686117039) (lf 9372081034554964132026) (lf 138551351017536)) (node (lf 127004935774343) (lf 7315496973) (lf 3522841) (lf 127004935774343))) (node (node (lf 110512261111943) (lf 3691421747) (lf 140202833862863) (lf 3449251)) (node (lf 118207768879251) (lf 9150418326558640242840) (lf 13503516619794991923246) (lf 16912449571)) (node (lf 12953329809) (lf 106115557171377) (lf 141304358985919) (lf 139651399532616)) (node (lf 792726454291169416) (lf 16040845519) (lf 3260715) (lf 792726454291169416)))) (node (node (node (lf 1089541) (lf 15906250925) (lf 5839151123) (lf 3440961)) (node (lf 94568470126724) (lf 846777897163571364) (lf 1859683) (lf 138548129792016)) (node (lf 153933305774088) (lf 106115557138605) (lf 140753461969072) (lf 109963242962996)) (node (lf 55528894308389) (lf 56630687883271) (lf 17248821441) (lf 15772467302))) (node (node (lf 2617434119) (lf 11745419407) (lf 2056411) (lf 3359063)) (node (lf 7674638256168252850312) (lf 105015642742935) (lf 130857387704486) (lf 138548666662936)) (node (lf 14698111123) (lf 69823350956087) (lf 2056315) (lf 16644489270)) (node (lf 1368103) (lf 4899528713) (lf 3211529) (lf 1368103))) (node (node (lf 22541666164741) (lf 11879702673) (lf 53332690001999) (lf 3457383)) (node (lf 1237015) (lf 106115288703145) (lf 68726792429645) (lf 12080930868)) (node (lf 855771900466610318) (lf 17114325179) (lf 25502392442) (lf 15033172035)) (node (lf 6715398561535624495238) (lf 6376005711) (lf 3440925) (lf 6715398561535624495238))) (node (node (lf 92919001325701) (lf 3691405331) (lf 14967070935) (lf 3391869)) (node (lf 100615582834823) (lf 8254873627) (lf 16040911023) (lf 98967321215016)) (node (lf 106113677893777) (lf 9445602264933595545760) (lf 1153061708313116862) (lf 15772336214)) (node (lf 10994736881380318609442) (lf 1712209) (lf 3211569) (lf 10994736881380318609442)))) (node (node (node (lf 2483200005) (lf 12684992653) (lf 1540278906820018198) (lf 3547567)) (node (lf 11745239183) (lf 103366442524836) (lf 1876069) (lf 98966247473176)) (node (lf 87971199107208) (lf 139101174472877) (lf 811091) (lf 15772057652)) (node (lf 99517413531813) (lf 113812943986823) (lf 3227907) (lf 2031723))) (node (node (lf 13355786375) (lf 8781505959783715618958) (lf 16846119067) (lf 3490139)) (node (lf 1812127763) (lf 855785096552431766) (lf 6913040457) (lf 100066027552796)) (node (lf 156132597514260) (lf 11732696719070832541742) (lf 8523833435) (lf 109964048269376)) (node (lf 56628540203047) (lf 14027399305) (lf 3178773) (lf 56628540203047))) (node (node (lf 40134926016521) (lf 12953460909) (lf 69825364418639) (lf 3244399)) (node (lf 47830433718279) (lf 136901614280873) (lf 16980484325) (lf 12886237248)) (node (lf 999903581619536014) (lf 17114325167) (lf 17249050813) (lf 17046683715)) (node (lf 3288670247) (lf 7449862223) (lf 3227941) (lf 3288670247))) (node (node (lf 110511187435657) (lf 12550856883) (lf 17114587351) (lf 3539325)) (node (lf 14429642899) (lf 16845873339) (lf 140203773452495) (lf 109962437656616)) (node (lf 123708011454609) (lf 581699) (lf 17249067257) (lf 125359358771296)) (node (lf 1532079) (lf 44535388905489) (lf 3506485) (lf 1532079))))) (node (node (node (node (lf 1106053) (lf 3288703013) (lf 114912858284177) (lf 3473719)) (node (lf 1155085) (lf 169328347856932) (lf 23623114846) (lf 3506559)) (node (lf 118209782145159) (lf 16845856923) (lf 17248936145) (lf 15771959336)) (node (lf 1351843) (lf 1876101) (lf 141304224751841) (lf 139653010145376))) (node (node (lf 1155205) (lf 7449485359) (lf 14430027926) (lf 3195211)) (node (lf 44533509398537) (lf 1396149973036711958) (lf 1892455) (lf 117657945423896)) (node (lf 1269787) (lf 9298023808194401697948) (lf 1859763) (lf 12214362166)) (node (lf 125905424130181) (lf 118211393151111) (lf 3350935) (lf 17047576702))) (node (node (lf 13356032135) (lf 35737416605713) (lf 2072801) (lf 3440993)) (node (lf 29138736029715) (lf 136901614297269) (lf 909419) (lf 126454307012636)) (node (lf 12819112091) (lf 12953575607) (lf 17114816731) (lf 12885778496)) (node (lf 127005338443943) (lf 15705260238) (lf 3408153) (lf 127005338443943))) (node (node (lf 110510650499207) (lf 12953460881) (lf 123710025162959) (lf 3391859)) (node (lf 10256777044238822162438) (lf 136901614182553) (lf 1957999) (lf 1925283)) (node (lf 10805780625) (lf 175926223028272) (lf 1720444884832075838) (lf 15772221512)) (node (lf 101716168335497) (lf 14966972615) (lf 3162411) (lf 101716168335497)))) (node (node (node (lf 1335431) (lf 11879686309) (lf 14027399313) (lf 3277119)) (node (lf 86321394720901) (lf 103916265447603) (lf 15101321377) (lf 117657408552976)) (node (lf 153933305790484) (lf 139101174472891) (lf 140753462198480) (lf 100067638165556)) (node (lf 1351717) (lf 56630687899719) (lf 17249018081) (lf 138553766936676))) (node (node (lf 2617319431) (lf 11879702695) (lf 8255135771) (lf 3391821)) (node (lf 7674566190327676371080) (lf 101717107957927) (lf 127008828350631) (lf 10201423896)) (node (lf 14698127515) (lf 35738356244535) (lf 17181909176) (lf 125356540198966)) (node (lf 8412490009117514285188) (lf 1035941177416278150) (lf 3547567) (lf 8412490009117514285188))) (node (node (lf 22541666164743) (lf 11879702697) (lf 1826911) (lf 3391845)) (node (lf 29138736029701) (lf 101717107875993) (lf 1925347) (lf 139648446742556)) (node (lf 12819112079) (lf 17114341567) (lf 2072701) (lf 139650862661696)) (node (lf 100617059360903) (lf 1495254455284244492) (lf 3277083) (lf 100617059360903))) (node (node (lf 84122371432581) (lf 3959857203) (lf 15101321423) (lf 3187075)) (node (lf 10268893319) (lf 9150449853405433495704) (lf 13503584176538449985582) (lf 16912769148)) (node (lf 15100813457) (lf 141300197728441) (lf 1153061709118554334) (lf 123159664394326)) (node (lf 828755251310133384) (lf 14966972559) (lf 3309867) (lf 828755251310133384)))) (node (node (node (lf 872488965) (lf 12684992677) (lf 1761367) (lf 3473729)) (node (lf 1171471) (lf 103366442524850) (lf 6913040483) (lf 139647641436176)) (node (lf 101715094462601) (lf 106115557138589) (lf 140753327751344) (lf 117659824472116)) (node (lf 55528894341157) (lf 98531217785703672605851654) (lf 3162371) (lf 16644882534))) (node (node (lf 4765048839) (lf 16040452263) (lf 1794203) (lf 3424599)) (node (lf 7674638256168252833928) (lf 855785096552530086) (lf 127008761233574) (lf 139648178307096)) (node (lf 14698373275) (lf 69823350956079) (lf 8523849851) (lf 138550679928886)) (node (lf 30239724216359) (lf 5436416009) (lf 3178765) (lf 30239724216359))) (node (node (lf 40133852209157) (lf 106114751766697) (lf 69825498701911) (lf 3178861)) (node (lf 30238247673875) (lf 106115288703129) (lf 68726792429613) (lf 12214255651)) (node (lf 999887088542466190) (lf 12819292335) (lf 208915598884972) (lf 15435874371)) (node (lf 8486322024707295297670) (lf 7449747535) (lf 3490077) (lf 8486322024707295297670))) (node (node (lf 110511187370117) (lf 12282405043) (lf 17114587355) (lf 3416479)) (node (lf 118207768879239) (lf 11585104751532957909018) (lf 17114718415) (lf 100066832859176)) (node (lf 123708011454621) (lf 9445602264933595480224) (lf 1148555359906676926) (lf 16644751446)) (node (lf 1433773) (lf 53331750412361) (lf 3375413) (lf 1433773)))) (node (node (node (lf 9463472261) (lf 15906349229) (lf 1540282755446259734) (lf 3227975)) (node (lf 13892722831) (lf 1499191) (lf 1603340847750594596) (lf 100065759117336)) (node (lf 101165808427158) (lf 139101174472861) (lf 679987) (lf 16644472884)) (node (lf 95119098552453) (lf 127008023060679) (lf 3252619) (lf 2031851))) (node (node (lf 11208351879) (lf 1450033) (lf 1843419) (lf 3211615)) (node (lf 12013723795) (lf 855784546461073558) (lf 6913040425) (lf 105563585773596)) (node (lf 156132597514252) (lf 106115691405495) (lf 8523833403) (lf 117660629778496)) (node (lf 56628540137479) (lf 114362699792520) (lf 3227925) (lf 56628540137479))) (node (node (lf 40134926082057) (lf 11879686289) (lf 12913288357382577635406) (lf 3285391)) (node (lf 47832447000599) (lf 136901614280857) (lf 15906676909) (lf 13423108168)) (node (lf 999903581216882830) (lf 9371810785588751548590) (lf 16980484285) (lf 117661166649416)) (node (lf 3288670245) (lf 14027448519) (lf 3309861) (lf 3288670245))) (node (node (lf 110512261177481) (lf 12282388627) (lf 17114587343) (lf 3359103)) (node (lf 118209782145171) (lf 12819325107) (lf 140203773452463) (lf 117659019165736)) (node (lf 8265006124671490523280) (lf 680003) (lf 141304358969537) (lf 126458870415456)) (node (lf 1925295) (lf 53331750395921) (lf 3522869) (lf 1925295))))) (node (node (node (node (lf 1204357) (lf 3288702989) (lf 15101206735) (lf 3506487)) (node (lf 42333143965709) (lf 169328347856916) (lf 193520556818512) (lf 3539327)) (node (lf 1253401) (lf 9224227824150620029082) (lf 17248936113) (lf 16644374568)) (node (lf 1368227) (lf 15302459524) (lf 141304224751809) (lf 126459138850916))) (node (node (lf 1351813) (lf 4228243495) (lf 122060220711062) (lf 3244363)) (node (lf 10035244958226898321416) (lf 1396146124410372118) (lf 61029808136231) (lf 123155503644696)) (node (lf 1270064576834265106) (lf 9298023808194401632412) (lf 16779067570) (lf 109963377180726)) (node (lf 125906229502117) (lf 127007486173319) (lf 3416479) (lf 16913465468))) (node (node (lf 7305658333200028598407) (lf 35737416572945) (lf 1843357) (lf 3490145)) (node (lf 29139004465171) (lf 106115288719529) (lf 1007723) (lf 15771861020)) (node (lf 10805764239) (lf 140200686117047) (lf 17114816699) (lf 15772155968)) (node (lf 100616656707719) (lf 7315529805) (lf 3424537) (lf 100616656707719))) (node (node (lf 92919001325703) (lf 7084346957107568115856) (lf 140202833862871) (lf 3506547)) (node (lf 10268893331) (lf 7084382990303170461848) (lf 69826438291535) (lf 2031651)) (node (lf 12953329817) (lf 175926223028272) (lf 1720444884831944766) (lf 16644636744)) (node (lf 6789194545579406164104) (lf 16040714439) (lf 3195179) (lf 6789194545579406164104)))) (node (node (node (lf 1335443) (lf 12685025453) (lf 15101206673) (lf 3375425)) (node (lf 95117487743109) (lf 101716973740197) (lf 17248821457) (lf 123154966773776)) (node (lf 1261021641035644936) (lf 103916399665309) (lf 140753462198448) (lf 105565196386356)) (node (lf 29140078370853) (lf 47833655336967) (lf 17249018049) (lf 139653278580836))) (node (node (lf 4764803079) (lf 12819243183) (lf 12765696389844703002650) (lf 3178833)) (node (lf 7674638247921714299016) (lf 105015777091751) (lf 131407143297191) (lf 15771828248)) (node (lf 120407060603027) (lf 69823350956091) (lf 2039992) (lf 126456051843126)) (node (lf 8412526037914533249156) (lf 1646665) (lf 3383707) (lf 8412526037914533249156))) (node (node (lf 40133852209159) (lf 106114751783057) (lf 53332690034775) (lf 3424613)) (node (lf 29139004465157) (lf 136901614297257) (lf 2056427) (lf 11275624488)) (node (lf 14966595727) (lf 12819325111) (lf 208915598884972) (lf 13422362691)) (node (lf 127005875364007) (lf 1695823) (lf 3293467) (lf 127005875364007))) (node (node (lf 92918464454789) (lf 3557187603) (lf 17114603743) (lf 3219847)) (node (lf 12282175639) (lf 9150449853405299277976) (lf 17114718439) (lf 17046683683)) (node (lf 15101075617) (lf 7121298999747529801888) (lf 1153061709118554302) (lf 125358687682646)) (node (lf 828759099802173576) (lf 16040714383) (lf 3326251) (lf 828759099802173576)))) (node (node (node (lf 1409359877) (lf 11611185293) (lf 1540282755446358086) (lf 3506497)) (node (lf 9731956871) (lf 101167217918116) (lf 15504023779) (lf 85772107743256)) (node (lf 101715631349897) (lf 139101174472885) (lf 1007699) (lf 123157382692916)) (node (lf 55528894275589) (lf 118211393167559) (lf 3187075) (lf 138553901154406))) (node (node (lf 10134560903) (lf 16040583343) (lf 16846151899) (lf 3490135)) (node (lf 1204243) (lf 855785096552530070) (lf 130857387475110) (lf 10940022812)) (node (lf 981886983818403986) (lf 69823216705591) (lf 8389615707) (lf 139650191573046)) (node (lf 30239321546759) (lf 14027399367) (lf 3293453) (lf 30239321546759))) (node (node (lf 22541666230281) (lf 97318390276241) (lf 69825498701903) (lf 3309933)) (node (lf 47830433718291) (lf 136902151184565) (lf 68726792233005) (lf 12215148598)) (node (lf 999903581619568790) (lf 140200551833775) (lf 25502392428) (lf 2031683)) (node (lf 1384489) (lf 6375989319) (lf 3522845) (lf 1384489))) (node (node (lf 110512261111941) (lf 12550840499) (lf 140202699579599) (lf 3441021)) (node (lf 118209782161559) (lf 12819341499) (lf 17114718383) (lf 105564391079976)) (node (lf 123705863905425) (lf 9445602264933327044768) (lf 141304359002361) (lf 138552827412566)) (node (lf 1532077) (lf 53331750412305) (lf 3391797) (lf 1532077)))) (node (node (node (lf 11074084997) (lf 8707709976289488437388) (lf 12617996332616565440534) (lf 3293511)) (node (lf 11745222791) (lf 34638307581975) (lf 15369789605) (lf 105563317338136)) (node (lf 101165338640520) (lf 103915996946589) (lf 1666398938913718322) (lf 138550545711156)) (node (lf 125905692598437) (lf 118210990497927) (lf 3260675) (lf 16912449643))) (node (node (lf 13355835527) (lf 35737416622121) (lf 2072795) (lf 3318163)) (node (lf 12013756563) (lf 106115288719541) (lf 6912811049) (lf 109961632350236)) (node (lf 156132597465100) (lf 12953575611) (lf 17114833147) (lf 123158187999296)) (node (lf 88859811084653856798556166) (lf 12175328519692063703106) (lf 3293461) (lf 88859811084653856798556166))) (node (node (lf 79791760605864921497911300) (lf 106114751733905) (lf 123710025195735) (lf 3342703)) (node (lf 47832446984211) (lf 106115288604825) (lf 16980484269) (lf 14362632278)) (node (lf 10805813401) (lf 1581121) (lf 1153060609606910140) (lf 123158724870216)) (node (lf 3288670217) (lf 14966989007) (lf 3211559) (lf 3288670217))) (node (node (lf 110512261243017) (lf 12550824083) (lf 9371954918371161194702) (lf 3383707)) (node (lf 12282159239) (lf 12819325083) (lf 131407143362735) (lf 123156577386536)) (node (lf 303139) (lf 811075) (lf 17249067233) (lf 15772418144)) (node (lf 1532067) (lf 53331750363153) (lf 3359031) (lf 1532067))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19123d6c38d082d 0x12143d7c5c70cd6 0x1ece13a82b68f63 0x8023dac5350acd) (w 0x159a1a0c3410696 0x19d432647b78a2e 0x16bc319841c8c9b 0x1eee08887b98b86)) (q (w 0x18ca3dec4770841 0x19fc2ff47bf8cfe 0xa943e1c5c30f83 0x19ca3e2c26b021a) (w 0x1f2632187c78cea 0x1f3624287cb8a9e 0x6d415147cf89a6 0x17a40cc81f30672))) (q (q (w 0x166c2cb859d0bb2 0x28a3e8c0030b2a 0x149425947d38472 0x10643df85c28fab) (w 0x159c28c82a48faf 0x16a42d586830c0e 0x10623ecc6350c6e 0x3c421147db8a3a)) (q (w 0x1f7e33f867c8fbb 0x3b400847e18ce2 0xe5c21347e381ce 0x32c14347e588ca) (w 0x1bda3f4c51d0fcf 0x8023f5c74905ca 0x17423f6c33f0692 0x1fc632187ef8cea)))) (q (q (q (w 0x1fce3c0816f0e91 0x174e2fc866b0ba5 0x17443fac6750c21 0x1fde17187ea8ba3) (w 0x18923fcc2e10a61 0xb7c38347fb8cde 0x19023f5c7eb0fee 0x1ff633e87f78cfe)) (q (w 0x198c28f47ff8912 0xb7438346638b5e 0xd6c10042d985b2 0x200e2bb85289003) (w 0x108a2fcc66b0bf1 0xd6415d480588f6 0x20261ac82b6900f 0x105c3fbc7f70c65))) (q (q (w 0x203632486469017 0x2046244880f8c2e 0x1fd42fb436586ca 0x10b417981269027) (w 0x1d34404872285e7 0x20561ce8424885b 0x1a6434f82e10d61 0x11a421148178fd6)) (q (w 0x206e28b85629033 0xb6437982e50e39 0x207629f855e85b3 0x159a40fc39f084d) (w 0x19fc30748218666 0x20963e0860e9047 0xa8a413c2550401 0x148c2af48298bfe))))) (q (q (q (q (w 0x17562d585d49057 0xefc2f6863f0c51 0x9e414a482d83e6 0x20c61cf8010905f) (w 0x20ce0b3834d06ed 0x17be0f985a50bdd 0xf1241ac7b7082d 0x83410048378882)) (q (w 0x20ee33a85f69073 0x17ea41ec6e90021 0xe7c212483f8c92 0xd461a882009083) (w 0xda2421c8230cf9 0x19fc32848459026 0x211e29d85668ca3 0x12422f6c5ed03e5))) (q (q (w 0x1402424c16908de 0x10c41e2450187ce 0x21363db84189097 0x61c0c482b90dad) (w 0x214613081ee909f 0x214e1d183990eb9 0xb5c0e981fb0501 0xaa242ac18705c2)) (q (w 0x16bc3b585ff0666 0xa1c17e85f50aea 0x1c9c38982810196 0x20941b142fd84d2) (w 0x1dac19982a7104b 0xb6c0e982310aea 0x2f442a873b05fa 0x10cc35f852704d2)))) (q (q (q (w 0x6cc0c383c50882 0xac439380d30eca 0x16bc2ff82a685fb 0x14bc17e84228d7f) (w 0x17e62fc867685fb 0x215e0658553050e 0x212a42cc5f90aa5 0x1141d582fd0eca)) (q (w 0x154a17ec4ad095e 0x10cc293485b8a6a 0x441e2827910bb 0x138c288485f8706) (w 0xedc1e2843f10c3 0x1ec08d43b78702 0x20dc219844a90c7 0x3ac140852710cb))) (q (q (w 0x441c2886090cf 0x212a435c0fb10d3 0x1f04338486d83fa 0xccc2a982a110df) (w 0x21942ba86b50a6a 0x1acc436842301a6 0x108a150c1fd0902 0x21bc15148659096)) (q (w 0x21b629a83330aa6 0x1a72437c57b0d69 0x1c32438c69b058a 0x21c643882d105ba) (w 0xa04439c5590a4d 0x7f443ac86501d6 0xd8a43bc1d303f6 0x209415148798c1e)))))) (q (q (q (q (q (w 0x21bc43ec33310f7 0xb6c34e869b04d6 0x205c0d986990392 0x1fd4339487f8a5e) (w 0x11fa440c3630feb 0x56c0a983e50872 0x12bc1cc83b688ff 0x220e1c086a8876f)) (q (w 0x152429348858326 0x154c2d6867a910f 0x222e42c82849113 0x222c2be85350d69) (w 0xa740eb888505ce 0x217a442c69b04d6 0xcac43d485f830e 0x205c43686b50aea))) (q (q (w 0x212c21f86b3110a 0x9a4294852f0d5e 0x149c156869d0a4e 0x14bc42f83c50866) (w 0x12bc02281b30732 0x14a243dc6af095a 0xf0422588858b06 0x11424084150756)) (q (w 0x2f4432488d8272 0x215615682e710aa 0xf140eb84330a4e 0x223435283a310fe) (w 0x21ec35784ad008a 0x152a43dc5290a5e 0xb9c0e9857d03f6 0x21b4437457d830e)))) (q (q (q (w 0x9ac2be81d7102e 0x1acc35781b30d3a 0xc140ae487f8d36 0xac4157857b0a96) (w 0xfa41f2844910fe 0x1abc02288370782 0x21ec34b85290a5e 0xefc3fd865890ff)) (q (w 0xab4293488d89d6 0xb9a447c35f05ce 0x75c294852f0b1e 0xb2c447869e9123) (w 0x14bc25681d71122 0x18dc41a487f90fe 0x181c2d485ab0d06 0xccc22a82a30c06))) (q (q (w 0x1a74135886f0b57 0x21fc40b86990392 0x1a5c41b83a30d4a 0x6cc1c4869b10f6) (w 0x1a5e294852f0d5e 0x18d234dc57b0a51 0x105c34186358cd6 0x16ac28c851d1042)) (q (w 0x10cc2a545ab88aa 0x160c15082690a4e 0x1ad42d586a50746 0x74c0fd82310d36) (w 0xb6c16288710d3e 0x14a434b828305ae 0x6cc0c383890a5e 0x1abc25684af008a))))) (q (q (q (q (w 0x1a5e29f856c8543 0x180e341866b0c05 0x166a41ac5670546 0x21be00185e90cd2) (w 0x80243dc54b0a4d 0x152a43fc3110642 0x19cc2a9488f860a 0x1f242a948918b4e)) (q (w 0xa1244ac48b1127 0x9d414b489784d6 0x226e22a84169133 0x159a44ec26b0545) (w 0xbfc1ae489f8ffa 0x168a1aec15b02aa 0x9e406045a38b4a 0xd3c10a82008b4b))) (q (q (w 0x9d43d98297052a 0x228e32184849143 0x181c31bc6490c6d 0x229e13d8200914b) (w 0x122a454c5410a4d 0xcf41b947c98f92 0x22b633885529157 0x22be242880f06c5)) (q (w 0x154a405c80b0909 0x204c1b148b19102 0xf1245ac2871167 0x121245bc51307ba) (w 0x84c28648b99126 0x1fdc24242138a26 0x143410984e29177 0x8b40f181d2917b)))) (q (q (q (w 0x23062a38200917f 0x21f2461c7f50aa1 0x229415348c584d6 0x374135841d118f) (w 0x149a465c4551193 0x16b42e5488f911e 0xddc18c87ec8b97 0xa466c16306f2)) (q (w 0x20a22cdc59d0b36 0x1ec4089459d8b5e 0x233e271850e9053 0x442468c12b02ad) (w 0x134428848d380ae 0x144246bc3f311ab 0x229c15b48d987e6 0xa4a46dc187039e))) (q (q (w 0x16b430448dd84ea 0x237e0e282008c13 0x7ca2d6c5ad0bf9 0x17a40f9486f90de) (w 0x189e31383be8bd3 0x802470c3090401 0x155a18fc31f061e 0x15ec3d248e38fea)) (q (w 0x15ec2c187aa91cb 0x17dc33a85c491cf 0x23ae10a829491d3 0x122a05fc0bf0501) (w 0x23b608982818f5e 0x442477c5190acd 0x165400147c38f86 0x231c20d45958b2e))))))) (q (q (q (q (q (q (w 0x10722cbc0dd04d6 0x133c46048f181a6 0x151423a85749183 0x169c22688a291e7) (w 0x23d606c81109147 0x184c47bc66b0b8d 0x226a47dc10d11f3 0x15ba45dc4551176)) (q (w 0x61c45f48fd8a7e 0x23fe28c8562917f 0x18ca480c0550225 0x232c39e48239046) (w 0x217a481c7230e1e 0x217e25680450732 0x74c482c2c50a5d 0x242616d852e920f))) (q (q (w 0xa9a485c6410909 0x1c2a486c41b0a3a 0xe2437e85ab0af6 0x9a443e870a921f) (w 0xf1421985270aea 0x12bc0d983a31096 0x8c44878705095a 0xb5c0e986f50dee)) (q (w 0x6cc294852f058a 0x243e4848187008a 0x12bc2a5857b0ae5 0xeac1f283c1110a) (w 0x12b41468527008a 0x7f442f823103f6 0x21a613c8868851b 0x24461d583dd052e)))) (q (q (q (w 0x149a430c1a910c1 0x217c14689110522 0x22140fa81fd045a 0x61c02284af095a) (w 0x244628e841a8523 0x24362ff86331219 0x14ac148857b0a95 0xf040fd8885051a)) (q (w 0x1140fe885f0756 0x14bc16b8326851b 0x221414683a3106e 0xa360fe81fb03ea) (w 0x191424583f310d5 0x34c08885c70b52 0x212c17e842300ba 0x221415084af0746))) (q (q (w 0x7d44878187008a 0xa460fe885f045a 0x6b417ec4a10a21 0x12bc434829910c2) (w 0x7d44428909030e 0xeac1ee828d045a 0x1140fe885f0522 0xda447c8110851b)) (q (w 0x128602e81108523 0x61c484828d120d 0x222430c428d808a 0x14d419988b08b53) (w 0x19161ac85748b8f 0x235a42fc0cd0225 0xda42448551047a 0x218630786410ce2))))) (q (q (q (q (w 0x1af2434c8251139 0x163c435c747106e 0x235e2c7874a9113 0x2226135888910ae) (w 0x215429384330af9 0x1cc4391857d85c2 0x108a444c0451112 0x12140698907889a)) (q (w 0x244e321810d121f 0x154c33985a70b8a 0x1cc441b86bb0196 0x6cc44488c50e6a) (w 0xb8443e874a9113 0x149c3d0873510aa 0x222428c85330a6a 0x1140d983a30a5e))) (q (q (w 0xa3444282a1095a 0x1ddc465873490ab 0x23142c7873c9113 0x6cc15088551196) (w 0x2fc29348cb8712 0xf940ae812b0a96 0x1aec41b83c107d2 0x1474069832b10ae)) (q (w 0x19f444d841d0f6a 0x240c43085af0c66 0x1cc439484550b1e 0x215444485351196) (w 0x6cc0c383890ac2 0x221415084ad095e 0x244058467d851a 0xa1c28c85528d77)))) (q (q (q (w 0x169c2fb867310ab 0xd8a444c64310c3 0x15d42d3832b0c22 0x215c14385330bee) (w 0x228c2fb48cb8196 0x228e06582871196 0x232e33e857b0e6d 0x2352472c8e5106d)) (q (w 0xda42a888d5847a 0x24342d7860f0ce2 0x1de42cb80dd0a2e 0x23941ee83a30af6) (w 0x19f425781b30712 0x1b32472c2a11196 0x2396472867d0af6 0x17fc321890f054d))) (q (q (w 0x165c2d785a70ef2 0xa1c28b85f50bee 0x239406588a310ae 0x19f425781b30712) (w 0x165e15088cb04d6 0x17fe2e4883f050d 0x165e33e859711cd 0x19f42cb857b0e99)) (q (w 0x1fdc24445978b1e 0x1fbc2e2467d883a 0x147445d47ef8276 0x14ba41fc53510ae) (w 0x22ee2cb88a38596 0x226a465c25d0161 0x572472c4890fee 0xac4157847f0282)))))) (q (q (q (q (q (w 0x20dc29783e907ca 0x12041c4883f0d7a 0x1d342cb87470542 0x5062bd88bb0e7a) (w 0x149c2e285331121 0x17415680cb0226 0xe8c39d852f10d6 0x22ec37b8141073a)) (q (w 0x165c0e482a1095a 0x504451874a8283 0x5720a0c597110a 0x14bc15782ad111e) (w 0x239c22a87bb01a6 0xf943b4805d0af6 0xe241e083e90732 0x1c243d082a1095a))) (q (q (w 0x22143bb85970392 0x17dc3f4889a855f 0x17142d785a70c66 0x77c1b445af8b86) (w 0x17dc2d386110c67 0xe043c681930516 0x32c47385af0226 0xabc41b83ab0d96)) (q (w 0x50402283890eee 0x72438487a10542 0xf12157c8850b2e 0xab429385af8866) (w 0x1e8415783a30a5e 0xabe2cb8885095a 0x149c2d7c4cf0b5d 0x12b41d1852f055a)))) (q (q (q (w 0x17435c48378b2e 0x20fe29985528d73 0x14442a581f709c5 0xe14447c4cf0af6) (w 0xda411e80f90022 0x20fc33985a70c22 0xc140608010907f 0x15ec447854b070a)) (q (w 0x8f4447c523099e 0x19cc2d3861106d2 0xf041ee883f0aa6 0x1140c385330b5e) (w 0xabc2cb8885095e 0x13043b745a78282 0x1bf422a870a8b5f 0x214c22a876a907f))) (q (q (w 0x9a429348bb8732 0x7744478903850a 0x22ec02e811101a6 0x19ec30d85fd107e) (w 0x15ec28884d10aae 0x190c1b48485047a 0x1140c386110b8a 0xf0444284af095a)) (q (w 0xabc15083a307ba 0x17f6260878e83bb 0x223e385883f8ed6 0xa140c6857b0946) (w 0x155c28c853509a2 0x19d42fb86730aa6 0xabc1cc84ad03ba 0x17de13e852683bb))))) (q (q (q (q (w 0x1154339c5351171 0x243e09480c09177 0x1c7c2bd88bb0e41 0xa3444281dd0e2a) (w 0x163c38741dd8746 0x50614681dd0282 0x1c820eec3530ae9 0x1c3c2d589158af6)) (q (w 0x1c54386858f122f 0x6cc0a081c90b2e 0x14a41d1828d0712 0xeac15888648283) (w 0x245248cc71b008a 0x1c3a48dc71f0b8e 0x2464386891b0afa 0xeac29788370e36))) (q (q (w 0x14a41468885095a 0x24520a0c0450282 0x1904242857d88aa 0x1c5406e890d0cfe) (w 0xe240d985970e1a 0xe74294828d0542 0x14d42aa42a18282 0x15ec288872109a2)) (q (w 0x8f41238689081a 0x192430b867906d2 0x1c3c2be84850c8e 0xa3425787150de6) (w 0xb2c167839d0a52 0x5060a0852f0542 0x155633c85fb10a9 0xab425685a70a4d)))) (q (q (q (w 0x50429785290542 0x504157871e8283 0x506442828d0a52 0x16ac38a83a310e9) (w 0x1c3c2bb81fb0e42 0xb8c38f871b03a6 0xb4443882dd05ca 0x61c0d9852f0a52)) (q (w 0x41c25680450712 0x203c245428d8282 0xabe03680ac8543 0x5042bbc2d10a5d) (w 0x14a417288768afb 0x1140c383a30a5e 0xa341418141095a 0xb9429745978afa))) (q (q (w 0x144a2d5c1410b4f 0x16ac0e9822d0b06 0xf742be84af030e 0x165e02285970756) (w 0x74c0fa81fd076d 0x165c29782e5117e 0x15f40a08045030e 0x16ae171852e8b2f)) (q (w 0x6cc2d588c50e95 0xa340a088e70e6a 0xa36294857d0b2e 0x149a2cbc8b30509) (w 0x57405f887b0876 0x7ec0fe82330462 0x61c29782e503a6 0x212a05fc283008a)))))))) (q (q (q (q (q (q (q (w 0x169c0e9443b87ca 0x2fc21d81fd0c8f 0x12b402281870afa 0x2fe146854d0282) (w 0x1f8a21dc3a310c9 0x14442718187070a 0x22fc2a683ab07ba 0xe8c433457d808a)) (q (w 0x7d40fd83b70afa 0xb4417288bf03a6 0x12b402281870a5e 0x15340a08481095e) (w 0xa3605f8283051a 0xc0e18283030a4d 0xa340fe80ef0c8d 0x5040228187017e))) (q (q (w 0xa361fc8482817f 0x11741df87fb0c79 0xabe04682ae860b 0x28a0eec54703b9) (w 0x91c1b443b78466 0xaac452841a88bb 0x2fe2bd80be8557 0x10ea256c2dd0a5d)) (q (w 0x504256871b01e2 0x245c38a443b817e 0x6cc43882dd05c6 0x2fc0a081070712) (w 0xc4c47040bf8876 0x85610a83268283 0xca205fc0bf0a5d 0x14a2192c32503ee)))) (q (q (q (w 0xb1429540bf817e 0x2fc2c687848653 0x23ec1b4443b8a52 0x14a42bd843a8afb) (w 0x18f604d80b28877 0x1092323c4970969 0x3f441e467f81fa 0x1f8e069810a8d13)) (q (w 0xc2e18583190401 0x20b2216c0d30859 0x12ca274c4e709d2 0x9441bb47fb892e) (w 0xde41a1830a906f 0xc2c455484b86ee 0x212c12d82510402 0x193e335864e9097))) (q (q (w 0xdcc1bc825b0fd9 0x194e33086528cd7 0x215620384650921 0x852432c58d0a61) (w 0x85614b829505ee 0xcf41a1825b0401 0x157a433c37306f2 0x8bc41c487189b6)) (q (w 0x21d601d84b49073 0xa5a43bc5210add 0x168c001487b8a4a 0x22ae01180b48b47) (w 0xd42459c0970165 0x7ec193435186ae 0x1ecc11882b891c3 0x23ac14b48fb84ea))))) (q (q (q (q (w 0x186630d861891d7 0x1eca450c8fb1141 0x2741f847b3868e 0x2436460856e91f7) (w 0x24560b787ed06ed 0x245e0c28189052d 0x246618d830d0401 0x159248dc4970961)) (q (w 0x13dc460491d8a6a 0x202248fc5730ae2 0x247a490c27501de 0x200627781dd1002) (w 0xde6189825b06f1 0xeda3e9c3ef0fa5 0x133c2a5403d807a 0x74e0c381d2876f))) (q (q (w 0x138a0eac18703a9 0x6140d644e38992 0x6ae0c281aa835b 0x6c20d7c185035d) (w 0x132c28041b1830a 0x152e15f87b28a03 0x20e23d9c2c31241 0x130c26c4839830a)) (q (w 0x6fe0c081be89b3 0x13b21cac37b0729 0x131427544ed898a 0x6660bf819889d7) (w 0x14ba0b8c171055d 0x7e445b42af859e 0x10b606e842c916f 0x1f42274c4c509d1)))) (q (q (q (w 0x168400147d182fe 0x16662cc80028b43 0x7ca001c59f0005 0x179c0f9459f8bca) (w 0x7ce2f581f28bcb 0xefa17ac60b05e9 0x18941df45e78c46 0x182e31483be8bd7)) (q (w 0xf321dfc62b077d 0x18ec21743cd8c5a 0x188e332851e885f 0xf3228fc6670a3d) (w 0x19d431143cd8cea 0x16e633085b88c47 0x10ba2e4c6490b91 0x186c2eb442f8c92))) (q (q (w 0xbd630d82f48baf 0x179a2cfc66d0b3d 0x19bc2cc45e78cda 0x179633785e48b33) (w 0x16f22f5c66f0bd5 0x19a42ed45bd8cd2 0x178633485e08bb7 0xa30dc6690c39)) (q (w 0x19740f940038cba 0x16de31f85b683e7 0x173a2dfc63f0b7d 0x18fc30f45cf8c7e) (w 0x168631f85a08c3b 0xf12305c63f0c15 0x62c24c461f8dca 0x18960c580108933)))))) (q (q (q (q (q (w 0x42314c6cf0021 0x1bb4008462b8db6 0x18ee37880108c5b 0x4231fc6df0021) (w 0x1b8400846498dae 0x198635b80108cbb 0x21ba332c8db0575 0xf12333c26f04da)) (q (w 0x3a441e46698f3a 0x182415240e981e6 0x11ac1e240f38d0e 0xc9c14a466d88c2) (w 0x19be291854711d6 0x166a33ac351056d 0x106420e8413071e 0x21c1fd83cc8d6f))) (q (q (w 0x72425943cd89a6 0xd0c1bb43fb89de 0x1b9629f85708db7 0x166a437c2770529) (w 0x114442348db81aa 0x24860648112908f 0x9e4491c0fb0181 0xc2e049258252)) (q (w 0x9cc15240e581ca 0xada494c0d5124f 0x1cda495c103068a 0x19a2496c345069a) (w 0x1474152492f88e2 0x24ce1cb87bc9263 0x19a249ac43f0cd1 0x108c49bc47908e6)))) (q (q (q (w 0x168249dc1031273 0x6dc153493d8186 0x25063d283c4927f 0x250e04680710169) (w 0xdd2459c0651165 0x36446d4945869a 0x207e080881e91b7 0x21024a3c4c70a9d)) (q (w 0x11e421348418202 0x252e29c85529293 0x22ce4a188b31079 0x253607d81011079) (w 0x1592344c1050d11 0x25124a7c223044a 0x16044a2495182c6 0x10042f3862e928b))) (q (q (w 0x254e1ce84208c5f 0x1b9234bc5790d2d 0x40c21146e586b2 0xdc4189891e92ab) (w 0x255e2c082bf068e 0x144a4a3c4c3128d 0x137c3f6495989de 0x2576277857292b7)) (q (w 0x115c24483d50ac5 0x257e013801087ab 0x23d24b0c05d0225 0x8242ab48f5809a) (w 0x2596277857492c7 0x257a4b3c4ef096d 0x1d1c1e2495f830a 0x196e32d84ea92d3))))) (q (q (q (q (w 0xc8440ec4df1039 0x22e04580a692d7 0x29e04e84090161 0x102427883a307e1) (w 0xdd24b6c479013a 0xd340b1891f04b6 0x195c26c496f8b02 0x197c27549718c16)) (q (w 0x12143d7811092e7 0xdd44ad851492eb 0x25de27784b292b7 0x25e611f82430bd9) (w 0x25ee27981cf0965 0x247a4bec57912d5 0x16041a3895704b6 0xafc1a2837092af))) (q (q (w 0x183c3ef856692ff 0x22ce0b088b29303 0x15d219dc60d0675 0x1f1c42d460d8a42) (w 0x10924c2c6111307 0x10824c3c39f020a 0xe7e1cf8933125e 0xd8a497c61906c5)) (q (w 0x11dc33449819302 0x184c1b1498988e2 0x13043b3498b91ee 0x109a4c7c78b131b) (w 0x247a4c8c94d126e 0x24324c9c5810682 0x160412d82510682 0x1f0e3e182a8921b)))) (q (q (q (w 0xdd24cac4bd0f29 0x256a4cbc26502d6 0x162c132840d02d6 0x2d40a380ae92b7) (w 0x12f44a98794815f 0x1dd44c7878b028f 0x266e27886689333 0x19a24cec39d0779)) (q (w 0x24dc4cc499f8806 0x1c1c349998eea 0x112c0b080ac9343 0x268e1e0809d0812) (w 0x1daa440c88110b5 0x2696294857b0b8e 0x1da24d3c5430abd 0x266439389a5110a))) (q (q (w 0x1cec4cc890500ba 0x241439349a580ba 0x26ae27984b69353 0x24144d6c4c10e59) (w 0x1daa4d4c9991352 0x76c1b349af8982 0x26bc0edc3330552 0x23dc30985c30f82)) (q (w 0x26c621180d30222 0x1f044d881db0f1d 0x44447b86130b86 0x76e34d842301a6) (w 0x13bc2b685210965 0x148425849b18af6 0x13bc05f89b38ada 0xd8a4d8c57b1362))))))) (q (q (q (q (q (q (w 0x114430548c39186 0x114431349b588ae 0x76c4cc49b788ae 0x1d04260873a83b7) (w 0x76e4d489a503b6 0x214e2788853096d 0x269623984790789 0x26923b2c4c10eca)) (q (w 0x76e0ed87650f12 0x25a23b2c80f0909 0x15d24d2c47308f2 0xff424549a987ce) (w 0x96c12882009373 0x6240c2829284b7 0x25ae4b583409377 0x12224dec2d70a5d))) (q (q (w 0x76a4dfc1130f5e 0xf120edc999137a 0x1f0415249c1872e 0xd8c28c89c38c1e) (w 0xda24e3c8b1138b 0x1fd41b449c991c6 0x272e23c84208feb 0x10e44e049cd872e)) (q (w 0x3ec0608423084a 0x210432449cf84f2 0x27463988383139e 0x187a4e9c0650779) (w 0x198633080110882 0x1b1e49286c7139d 0x1b1c4e683830cc1 0x18ec2e3862c8cc3)))) (q (q (q (w 0x10e4225462d8c56 0x9e407d80c10846 0x4e41c184810c5a 0x187a21cc8410cc2) (w 0x189400881891152 0x273c26688728c3f 0x210421c861f04f2 0x74a21cc383139a)) (q (w 0x8d625a84b1046a 0x187e032840d0779 0xef224cc4cd0931 0x15ec21c46258042) (w 0x26640ed82c513a2 0x266429489990a5e 0x10e621983b683b7 0x18b624287fd0ac5))) (q (q (w 0x76e4cc89bd03b5 0x22f2330c5350ac5 0xc7c14a46c789ea 0x266448287289153) (w 0x25c05548bd83b6 0x274634d8998939f 0x22f24eac4bd0ee1 0x1de40ed873d0b8e)) (q (w 0x76e0ed877713a2 0x76e0ed88851331 0x76c45ec2d70a55 0x26640ed858f1332) (w 0x26660e581ea83b7 0x274619881bb0545 0x236c4ebc1bd054d 0x27662f685e90b42))))) (q (q (q (q (w 0x276e059801d0161 0x10824eec24506d1 0x10ec25949df88e2 0x278e2b084b113c3) (w 0xeda4f2c3e70759 0x6b22b5c56b0602 0x163c29849e78702 0x27ae1ff848893d3)) (q (w 0x2c4059801d0125 0x27b63118680803b 0xc3448c825b0db5 0x13bc48646db90ce) (w 0x21d601c887490cf 0x1062486c5170831 0x1a023fbc4850fee 0x27be3da85351122))) (q (q (w 0x14b236dc58b0db5 0x160c29649f18b0e 0x108c1f283ac93e7 0x3b409049f5884a) (w 0xdca090c06102ca 0x48a4fbc3790682 0x1fda4fcc11d006e 0x279a4fdc8b90a2e)) (q (w 0x160441949e78706 0x1f263e485569067 0x27f626e81a70945 0x27fe25880bf0965) (w 0x1072500c4970945 0x227c2424a03871a 0x281624b89fe913f 0x1adc06b80db0b45)))) (q (q (q (w 0x1fda503c627077e 0xda23fbc44f0822 0x102c2484a0992c6 0x283606e841a9417) (w 0x257a507c4970a4d 0x284614d829504f2 0x284e22a83330fb1 0x15ca50ac4e51409)) (q (w 0x198c43c4a1789ee 0x286e2da80889433 0x13ec50ec3990961 0x2886277856c943f) (w 0xdf413586631159 0x11ac2b9466386fe 0x15fc42448ad89ea 0x288e0b3811c9093))) (q (q (w 0x289627a847d0ae5 0x37444d84550fb1 0x14c2513c37d06f6 0xf942124a2985c6) (w 0x5944314a2b8846 0xa1c2e9813a90c7 0x28b634d875a8ba7 0xd9a517c9c306c5)) (q (w 0x14d44104a31848e 0x27b629a89ed1043 0x147a519c58d0a51 0x14d41bf837d04d6) (w 0x108402184228a3f 0x4041d28426946b 0x28e616b8710946f 0x1d6251dc58f0a51)))))) (q (q (q (q (q (w 0x1042124a3d910a 0x29060808428947f 0x1c42521c4db0945 0x161c16b87590a3e) (w 0x20842c18758948b 0x18dc3428a450e72 0xdec44d84550a5e 0x16343a94a4586fa)) (q (w 0x1a6c294875b148a 0x1640884a458e4a 0x147c51c8738948f 0x283451386370666) (w 0x283228fc37d06f6 0x2082513c37d06f6 0x9ac1434a3988aa 0x207e234881e9493))) (q (q (w 0x14324d3c4db134d 0x14d43314a4b89de 0x29360bc84908cc7 0xa92527ca330ead) (w 0x374528c26b0666 0x198e331875a94a7 0x14b22c2c5850a51 0x1efc20b452d85ba)) (q (w 0x1ffe3ff856894ab 0xb6c37c838103b5 0x1d4c256852f0d42 0x198a52bc415149e) (w 0x160c3ac86638af6 0x1c9452b87110a52 0xdf422a89ec94af 0x9ac527875306fe)))) (q (q (q (w 0x295c3a88a2d0e4a 0x289c25686a093db 0x115441086830c6a 0x27b4388869b0eb6) (w 0x295c3a88a4f0ea6 0x14c231aca3d0e4a 0x293c3a987250a3e 0x1ce42c78a570ea2)) (q (w 0x28f434d875b0c6a 0x147c51486a08a3f 0x147e31a87390b1e 0x1c9425686630e21) (w 0x18d629485830eb2 0x163c31a82e70a5d 0x159450a87548cc7 0x147c3a78687097e))) (q (q (w 0x14d42c787390666 0x15ec3ad85830eb2 0x75c294866303b6 0x1a845228a4f0ea6) (w 0xccc49787250c6a 0x163c2bd87390eb6 0x286228fc7250a52 0x1c44199853504d6)) (q (w 0xb6c39c87590eb6 0x14bc2c785830af6 0x1c941bf837d0a52 0x144a1bfc51f0df2) (w 0xf84287451f8806 0xdfc3ab46358a2a 0x198e1d6842086ff 0x1a0e3ab857706fd))))) (q (q (q (q (w 0xa1a37cc021023d 0x85c0d5471184d2 0x4be09780c0842f 0xc1a392c3590579) (w 0x101c36343078262 0x1f6c15346c78afe 0x1d4612588268e9f 0x14c20d5c0270355)) (q (w 0x101447d4753859e 0x3743ed82a4880b 0xa1a3acc7bf0f82 0x24fc0cc46678cce) (w 0x17a42d085db01c2 0x82c2ab48278bda 0x23ee3e3883b050a 0xc8e0fa81fb0645))) (q (q (w 0xa124f6c3d10729 0x1fea0bfc17f0306 0x241437347fb839e 0x103c0bb80b2942b) (w 0x206e40d84189433 0x2802513c0570225 0x13bc47e4a2989b6 0x1a6c43e86ee91fb)) (q (w 0x285436a81830302 0x60629782d70db2 0x60e29a84550ac5 0x26aa36ac3ff0915) (w 0x34c21446d9838a 0x160427788ce9357 0x5041a08836942b 0x1b9a4fbc9f706f2)))) (q (q (q (w 0xf9c1d541818302 0xb844f44a2d8966 0x147e27a851e93d3 0x19ec34d885b0ddd) (w 0x1b44373817f0b5a 0x13bc4f1417f8302 0x5fc44286ea8303 0x1b4603f811a82ff)) (q (w 0x226a0bfc17f0dcd 0xf461ea83d10a2e 0x16b41eac67b10b5 0x1bae07588148dcf) (w 0x23f2341c6830d41 0x14fc33746a18af2 0xf0e1e186c68cdf 0x25aa363c58113ed))) (q (q (w 0x1f434846ef8b02 0x32449e48fd8e0e 0x65c144493d82fe 0x1f043df874e92d7) (w 0x104c06b841a8e9f 0x28f606e810e93ef 0xa9a522c38d0835 0x48a139c0df04e6)) (q (w 0x13f42ba4a4f82f2 0xd1416382ba94af 0x270e4e1836094b3 0x38a52dc33304d6) (w 0x38e15282a30066 0x13a2151c6210729 0x5fc2ca44e982fe 0xe0bf80028b2b))))))))) (q (q (q (q (q (q (q (q (w 0x168a2ccc17f0b31 0x5fc2cd45a382fe 0x16860bf85a08b37 0x17ba2f6c17f0bd9) (w 0x5fc2f445ef82fe 0x167e0bf859e8bd3 0x7ca2f2c17f0bc9 0x5fc35b41f382fe)) (q (w 0x3960bf80e48c43 0x25e235bc17f1059 0x5fc46d482d82fe 0x25e60bf89d891b7) (w 0x199a4ecc17f140d 0x5fc413466782fe 0x209e2c1875282ff 0x178e2d085e3037d))) (q (q (w 0x281e31782450d6d 0x29763b781930df9 0x1442497c92f0d0d 0x16c252fc219041a) (w 0x17722d8c05f0b2a 0x15a2530c1990b42 0x1dfc1e24a6388aa 0x299e2d183be94cb)) (q (w 0xd8c1b4832d1059 0x29a625e86aa905b 0x7e0f7801f03d1 0x298246fc18711bd) (w 0x298614282870036 0x29ae229844f0c4d 0xaec15b81c1114d 0x37415248a7859e)))) (q (q (q (w 0xec1d54a6d84d6 0x27e64fc8a1094df 0x29c625980450961 0x2902539c4cd0996) (w 0x22f40d54a418752 0x13240fc858f0946 0x22f63c4879d099a 0x22f453ac4bd0e09)) (q (w 0xb2c45f48bd84c2 0x27fc3bf85910a62 0x133426584b314e6 0x1d3a165c8bd0f26) (w 0x37420e48bd81ba 0xa8e2d182a294e7 0x23c615e838911e1 0x2832165c2cb0f39))) (q (q (w 0x128a53bc2a70a3a 0x13240fc81ab8356 0x104c3114a79899a 0x29ee06f84188c47) (w 0x1dfc2c6840f0a19 0x133426484cb13fe 0x7f40fc82670f3a 0x284c20e41f98596)) (q (w 0xb0c14b41fd88aa 0x27fc3ce426784ea 0x29f626684cb0efe 0x2192498c9311419) (w 0x132c3ce84b303c6 0x78e53e81f9099a 0x1eb20fcc69b0f39 0x28363df87df0f6e))))) (q (q (q (q (w 0x206422684850efd 0x37440687730846 0xd8452d861701a6 0x1cc4199823d0e36) (w 0x1dfa165c2cb0e8e 0x242416547738b1a 0x1e740fc87a5055e 0x7e42d386ae83f3)) (q (w 0xabc39841f98f3a 0x12f43c442cb8666 0x78e38281e30f26 0x14bc357c28f0a4d) (w 0x133c0f184a314f2 0x1e740fc84cd0992 0xcac06982bc83c7 0x1c160228a3e83f3))) (q (q (w 0x128a3bfc2d10a55 0x143a40cc4cd0992 0x78e26584c903c6 0x78a264c82514d9) (w 0x160c0f14a3f8b1e 0x1f6c079856894b7 0x115406e83331426 0x29f63df8a4494db)) (q (w 0x7f43ed84a71069 0xccc53684551426 0x15ec0f1483581ba 0x29d61678a7494db) (w 0x14bc53a85c70e61 0x27fc3c987470f42 0x29b452d87a5099a 0x1aba265c4cb147e)))) (q (q (q (w 0x2064266852f099e 0x165a266c4cb0f12 0xb3c39882cb04d6 0x634266871b14f2) (w 0x1d1c26587891032 0x29b43d2852f147e 0x120a0f1c1e30ee6 0x1d941b442cb88aa)) (q (w 0x1f643ed80f28997 0xccc06e882101e7 0x133e0c98284899b 0x29ca357c03f0759) (w 0x167c32a471b88aa 0x9f407c890e8cab 0x17a40db859a8e63 0x35c06d85a28e8f))) (q (q (w 0xbc0168a768ee7 0x17942ef478981ba 0x1e8619583628f27 0x17b23c9c793037d) (w 0x166a3d2c335065e 0xcb42f447d981c2 0x16542dd80d09033 0x22740ec82848b2b)) (q (w 0x186430485ad06c2 0x38c00185c083b3 0x16ee13e890e81c7 0x15ca0f1c1e30f39) (w 0x13bc23783590afe 0x1e7626a85508b83 0x247a51fc1930515 0xa2a4b7c96f0632)))))) (q (q (q (q (q (w 0xd1c15b4a5b832a 0x74425a4a6d8592 0x29d60c7828a94e7 0x1f4253cc53b077d) (w 0x1f460c9826b031e 0x85a53fc4ef1235 0x13bc2b740238046 0x2a0624b8976842f)) (q (w 0xe52493c0df124d 0x78c1a043958372 0x8060f182008683 0x19923f6c1e30fd9) (w 0x78c450466583c6 0x23360f188cc9143 0xc7a467c1e3119d 0x78c0a0431f83c6))) (q (q (w 0xc2e0f1830a8283 0x2002335c1e30cd5 0x78c41c480183c6 0xd460f183509073) (w 0x246248ac1e31229 0x78c43f491983c6 0x19d60f1867490ff 0x19b21e2c1e30789)) (q (w 0x78c4ad466d83c6 0x264e0f1899292b7 0x96a454c1e31151 0x78c363425b83c6) (w 0x1bbe0f186ee8d8f 0x1b6a433c1e310cd 0x78c42546db83c6 0x27060f189c09097)))) (q (q (q (w 0x28523a8c1e30ea1 0x78c4534a1583c6 0x78e0f188de914f 0x17b246fc0ff0575) (w 0x13942894a838662 0x67c26e84a2950b 0x2a261ad8a16950f 0xa12545c35b0401)) (q (w 0x8141b04a8d8a32 0x154a547c28514c2 0xd6c52b4a8d951a 0x2a46025811094af) (w 0x8022ecc5d90331 0xa12549c355069e 0x24b415b4a95832a 0x143a216c0d3085a))) (q (q (w 0x802496c4ef04b2 0x89c0df433d867a 0x89e1398927037f 0xa1219ec3430679) (w 0x164c425420b8416 0xd864a783608687 0x5a607781690239 0x212e07f80f91079)) (q (w 0x20f24a7ca2d0969 0x12ca516c0e701da 0x3740864a9789e6 0x2a6e23686689533) (w 0x20f254ec4750cd1 0x1efc20f4a9f8072 0x2a8618f829a883f 0x1592551c3910cf9))))) (q (q (q (q (w 0x11f454e4aa58452 0xc6427b88ce953b 0x78c54b4aa78616 0xcd41b041e38402) (w 0x2aa6027810e86c3 0x2a3a555c4e5096d 0x229a547c6190b5a 0x39c31d48a79526)) (q (w 0x203c1b44aad81da 0x23a40864aaf8916 0x195632a84d89563 0x19a2468c35311a1) (w 0x1f8451c4ab3880e 0xd5415e47e190b6 0xe4c1c88a669473 0x2aae1c48aaa956b))) (q (q (w 0x12e255bc09d0165 0xcb454144b98756 0x115437287a89507 0x6443e84ab9889a) (w 0x231e46384188fa3 0xd7201fc03f0755 0xd7627f83eb07de 0xfbe132840d1509)) (q (w 0xa2227fc4f1096d 0x137c1a04a858fa2 0x2af6474810e9577 0x80255fc4f10a25) (w 0xf3c3344ac1813e 0x1a8455d850e9587 0x1e2a55dc86709de 0x10425a4ac58982)))) (q (q (q (w 0x2b261cc84b6958f 0x96a565c8e90515 0xe6427f49a7934e 0x24b626f892c89ff) (w 0x18b255fc403157d 0x13c44a0462d89ca 0xd4c1004acd89de 0x137c107850e959f)) (q (w 0x18f6129863c95a3 0x143250ec4f11439 0x210c47744f989f2 0xccc43e83630a1b) (w 0x2b4e54e86e491df 0x8360d5820d0945 0x2a2a555c1b31555 0x12f43cc435386a6))) (q (q (w 0x2b56549815a9517 0x122256bca930cc9 0x1340884ad987ee 0x28e60e78a38809b) (w 0xa1227ec4fd0ff5 0x143445a47fb831e 0x2b6e030883c8a1b 0x28404f82390971)) (q (w 0x2861bd82a2813f 0x22820bac1750685 0x13ec1ae4239922e 0xd0e1bd8ab48547) (w 0x25ba04fc233013d 0xa74216435d869a 0x60008226885b 0xd72113c581154d))))))) (q (q (q (q (q (q (w 0x1584216435d8b02 0x89e18e8226885b 0x44a18ec05d1479 0x148c15e44b980b2) (w 0x118e2318a9a9143 0x1c1a4b7c0690779 0x13ec202496192c2 0x1afc2e1440588fa)) (q (w 0x4b609681568d7f 0xd8a36dc2c90db5 0x8c4540450d8a1a 0x13ec4f14a3d8d42) (w 0x1e2408849e3892e 0x184c3e087bf11ee 0x2b442af4a9b8c1e 0x1a84277835109be))) (q (q (w 0xada2afc53f0af2 0x24b41a84aa78a4a 0xfea350c5790d42 0x15a21fdc6a10316) (w 0x149427282bd0656 0xe2406984b5096e 0x1efc3ef889b0832 0x3fc31d46a188aa)) (q (w 0x62c4bb86f0925b 0x239c2944977830e 0x1e02568c7a9156b 0x27b42444add910a) (w 0x17ec3d2880d0c3a 0x2b5c286828b0406 0x1c74383878b0326 0xd7c252879b05de)))) (q (q (q (w 0x18ce31987068c3b 0x18642e58113110a 0x221430e46398c72 0x106444d80d301b6) (w 0x121230ec4550c72 0xa2431cc5fb101a 0x1c74383878b0326 0x115430e851d110a)) (q (w 0xd8c0fc810c8c3b 0x2b441d7861c83f3 0x44a30ec54d0abe 0x20ec2e486110c66) (w 0x1e2c0c9828b0bf6 0x2b742c2871d0e0e 0x2214374461d8c3a 0x27b644286b08c67))) (q (q (w 0xa2a30ec6330c3a 0x1d840c984550c72 0x1c62319c7130df6 0x2392379c6f30982) (w 0xece22a83b3076a 0x192c44d83b10911 0x44c2e185cb0f7e 0x1ae21d8c4550766)) (q (w 0x172c2d681130fd2 0xecc32584848767 0x115437983b10892 0xec62af888f0c66) (w 0x1d9a1d9c98f0e0d 0x20ec14546338a52 0x1c1c3c585c50326 0x1c7235cc52912c2))))) (q (q (q (q (w 0x18cc35c86f38a52 0x160c2c487808c67 0xec630e83b10c66 0x1b3c37184c10db9) (w 0x1a8a1d8c61d0762 0xec434c86a90982 0xb9c4f943b18c3a 0xec61af83b10e66)) (q (w 0xa222c4c7d70219 0x187613780d71562 0x162620980d70b11 0x199a319c7b90219) (w 0x199e52d828b032e 0x121234cc7a506c5 0x1b3e32586b988aa 0x1ea402e81130b96))) (q (q (w 0xe043b386e90abe 0x11143c0455f8e66 0xec4442855f0dbb 0xec444287068763) (w 0x23fc14443b193da 0x192c32085ad0fbe 0x1b8e2a085f68abf 0x1a42389c4c10e81)) (q (w 0x122402b855f07de 0x144a1f7c193137e 0x256c132891909e6 0xfcc5658a270d22) (w 0x1d9c55d87a907de 0x13040c98ab90dd2 0x143c21f899a87df 0x83624b84db041a)))) (q (q (q (w 0x1c7410683ef0f15 0x1d242c587070d62 0x1b7444287330762 0x26c48c420d910a) (w 0xfbe27d85748763 0xcac1ac83630e99 0xf461e884888a1f 0x11b42afc09d02b5)) (q (w 0x56c1ef80b28e33 0x1d4c55c47b9813a 0x1ea428783ee8faf 0x143e38882bc87df) (w 0xd643d484550a19 0x724069850f0656 0x1b3c3d4450f8e92 0x7ce0f9833a8d9f))) (q (q (w 0x4342e583fb0d9d 0xcee10688270a1e 0x1212117c22f0401 0x11541f743fb8fae) (w 0x156449a8485089a 0x203430883fb055e 0x83419d85fb1076 0xcec15787808677)) (q (w 0xabc38e433b841a 0x1cca19dc20d0676 0x12da19dc33b110a 0x111419d43ef8756) (w 0xfee2c387528677 0x212c13d8751003d 0xb1c1a28a59056a 0x7e1fd86e90392)))))) (q (q (q (q (q (w 0x7c39982e113e1 0x7e200fc20d0676 0x1f5447841f98e22 0x158c19584e5096e) (w 0x115435085170f6e 0xa1a19dc7df0f7e 0xabc35843fb84da 0x7e106801f0d3a)) (q (w 0x206a106c4130bc5 0x1c6c3a7850f9556 0x106419c820c8ab3 0xdfc3df87590e9e) (w 0xda2106c0dd053a 0x29222c3c28b040a 0x1a8654c85c51076 0x1f7c2ac46cf803e))) (q (q (w 0x156622a80dd0f7e 0x170c2ac88030e41 0x1c742c28717021a 0x7e00f80dd0d9e) (w 0x2a122c2c30d04b5 0x115419b84190826 0xa9c0db829d06fe 0x7c35841b784d6)) (q (w 0xd601a841c803f 0x7c2c18529003d 0x1b3e22486c8803f 0x105a00fc01f0196) (w 0x196a1bdc37b06fa 0x107440d862107b2 0x13c1c787ba86fb 0xbe01780a0882f)))) (q (q (q (w 0x105a026c0db0099 0x8ac3db40a181b6 0xdf61be881b0832 0x5fa00fc01f0e39) (w 0x8320bfc193031e 0x1efc06e874f006a 0x63e22a890a806b 0x294450986031099)) (q (w 0xdf2106c4550666 0x7a1bec7bf0fbe 0x9ac0bf401f910a 0xba0bfc29d06fe) (w 0xbe20c841b08a6 0x105e22c84110831 0x29ea2cac6830b29 0x7c35846038826))) (q (q (w 0x25c056401f910a 0xf861f084b08cb7 0x25ca388c0e1127d 0xcf433247518bde) (w 0x19960b386da867b 0xaf236dc8850db9 0x9ac267475384fa 0x1ad4171874c8f6f)) (q (w 0x1eee067896a85c7 0x17fe06585ff0219 0xa1a3ebc26b01ba 0x170c41d87bf0fb6) (w 0x12fc3b348278b8a 0x223e25e878a909b 0x32c413c8270219 0x239606e88d29137))))) (q (q (q (q (w 0x23c634880590ecd 0x1f043df81b70eb1 0x6de2e285c31076 0x32c47fcacb0225) (w 0x17fe13585fe927f 0x37422a81b70639 0x1c0625d8700836f 0x2a22230c4611441)) (q (w 0xd34512496188fa 0x1efc1c4893092d7 0x6cc2e184b70f82 0x1f0e06e87c30222) (w 0x24c65128961159d 0x25ce24283f914d5 0xd9a4c7c3f90915 0x27400e4367847e))) (q (q (w 0xd9e19a83669337 0x76058821b0039 0x562058c2530401 0x26ec369421b813a) (w 0x26ee16a89f884a7 0xf42490c0531241 0xda21e8c7df0f7e 0x8ac27549ed8486)) (q (w 0xb0c11c45638ac6 0x27ce1fc83be93e3 0x1f624fcc01b0b29 0x3142d147d981be) (w 0x3e449645a3819a 0x7e606581f881f3 0x275a496c0ff0579 0x2a0c2f485a10fb2)))) (q (q (q (w 0xe4c20e49d7865a 0x24042d04a5981b6 0x7444964901927a 0x165605c8594925b) (w 0x29ee2c1858b0e91 0x832542c4bf0e4d 0x167c2f84a8981ba 0x1e1a54cc2490be3)) (q (w 0x1e2a555c4bf0982 0x3740fe4ab18976 0x20d4509890c83fb 0x1ada41ac45501ba) (w 0x22141d9490d865e 0xda440984ce8767 0x9144228a949027 0xcdc2b3484584d6))) (q (q (w 0x22dc1004ab98a7a 0x15142a3897b0962 0x13bc433856f0a42 0x108a55dc3470b02) (w 0x210c2b24acb88ce 0x56c1d88996959f 0x13c448d43b1868a 0x2b5e312801095a3)) (q (w 0x1f3256ec44d12a9 0x1e7a263c4c70986 0x1e6c56e84c7110a 0x1d1e0da8746898f) (w 0xa123e6c58d0f05 0x9ac30485ad02fe 0x2261e5808895bb 0x286417f825d0401)))))))) (q (q (q (q (q (q (q (w 0x18f438c809d02aa 0xa9a17fc177080e 0x314066874711b6 0x1140e943cb84d6) (w 0x96a50cc4b30962 0xde433589150612 0x6240c5852686f3 0x245602282bc8313)) (q (w 0x12c256fc4bb0ecd 0x42570c4fb0746 0x43207ec10501fa 0x299a00bc111002e) (w 0x5c08889b9005a 0x203449482a908a6 0x185c3e0875911ee 0x1fdc1b1860f0c26))) (q (q (w 0x252c2f44ae381ba 0x2a0c4e14ae59412 0xc6e18d87ec95cf 0xc1e2a1830d060d) (w 0xc3653f80451501 0xc9a098c131064d 0x113433042f985f2 0x1efc3f48a448a87)) (q (w 0x4342e285c31076 0x76c37e4ae98196 0x61c0c584b495d7 0x2b5a576c6df073a) (w 0x1bae1ce86eb0e0a 0x1c1613581b910f9 0x62c0c3800d129d 0x62c0c284a2929f)))) (q (q (q (w 0x14fc2bc88708317 0x47436882e88a7f 0x21c61fc86b68da3 0x245a1d6c3dd0759) (w 0x94a48bc6d305aa 0x1e92129c6d3062e 0xe2c20e46d3936a 0x16462c88528936b)) (q (w 0x28ba234c46912a9 0x145c20d495584d6 0x7d41a5832695af 0x3142cc434b85ee) (w 0x20ec3e38a8c95df 0x2bc625f876a951b 0x229a579c4ad0e41 0x1c82453c6f101f2))) (q (q (w 0x2b4257ac7a91212 0x28d431d4af78746 0x112c1e2892508f2 0x14a429388730866) (w 0x1de40ed81a9093e 0x86a0d4c4810e16 0xffc226869502c2 0x4ac325848b090a)) (q (w 0x112c2b583c50b96 0x1742198111076e 0x279c24f876b0a4e 0x69c06e84810e16) (w 0x114c503421b8352 0x252c242848b09a6 0x19343e3864b093a 0xa442e285cb047e))))) (q (q (q (q (w 0x127e06e87f70222 0x103452f84ab0779 0x127c02480570d2a 0x10e429384930932) (w 0x6b41c381f7075e 0x6343ad87a3004e 0x86c3c787ab0e16 0xb1439b82d70e9a)) (q (w 0x6a6294828f0352 0x1ad40d4854d1569 0x2bd4297872115e6 0x28cc3c241a98f52) (w 0x6a63d481a90437 0x22216bca3b0e99 0xe042da81af0026 0xd8c11f82f10b3e))) (q (q (w 0x155c22e836913da 0xa0c3d1852911ce 0x19ec41d86110e16 0x175409f813b0b5a) (w 0x32c0c6828b0bf6 0x3e2044c6b50d9a 0x58404e815b1286 0x14bc1738485089a)) (q (w 0xcac34a823d081a 0x190c1b1845d06d2 0x1eac4a08a8d0c22 0xd7c04484490882) (w 0x1c2c141818d05ae 0x2502044ca330f0a 0x1104212842307ca 0x24fc08886cd01a6)))) (q (q (q (w 0x1eaa07cc05d0b8a 0x24fc3668449151a 0x1740c680f90927 0x1ad4044876b0e16) (w 0x63424940f98f52 0x2243b5870b00ba 0x122a249c7a90d6a 0x36c2cd849f92e6)) (q (w 0x44c088885f018a 0x1de424985c50c86 0x1743ad87a301f2 0x1ad4044876b0e16) (w 0x2263d48a330f0a 0x2aa07cc4bf0f31 0x5ce0b980b507c6 0x4421f1ca8d0c85))) (q (q (w 0x124e06e889711d2 0x46a2b5c83b112d 0x1ec57845b582ca 0x117406986950b6a) (w 0x20ec3e08611054e 0x1c2c0dc88970bea 0x108a326c26b0e9a 0xf14537885f88e6)) (q (w 0x45c43a82a3046a 0x222a08bc381092e 0x15ac30842a38a66 0x45c2da869508ba) (w 0xb4439b874d0e16 0x19343cc8aad140a 0x16ac141818d035e 0x45e29782d10e6e)))))) (q (q (q (q (q (w 0x6be1ff82a108b9 0x45e10d8027022d 0x222150c5770e6d 0x2a0a044c7a9022e) (w 0x169c3d44117848a 0x2b5c2a742d18112 0x17d42d687bf0cf6 0x114c1fa867c8ad7)) (q (w 0x6f435f81108c9b 0x89425446bf809e 0x18144e1851b0ca6 0x6ec4e883310556) (w 0xb5c3d441bb81ba 0xb5e07d885e8557 0x16c228dc2af0e6d 0x3144eb84bb108a))) (q (q (w 0x124c08680170f12 0x1e8c28d826b01ba 0x1efc3e081d70eb6 0x1e2406285e28c0b) (w 0x124c08682a7002e 0x181428d826b01ba 0x1f040eb875b0ef2 0x40431d44938f7e)) (q (w 0x27ac3b5460581f6 0x18142118815089a 0x80c2f285f30492 0x1222329c7a30362) (w 0x1094226850111b2 0x194c0fa82190846 0xcb401381b10c0a 0x63424982af0e6e)))) (q (q (q (w 0x8f43c781d70506 0x18441b183690446 0x17ec41d85c9101a 0xaac10d86b50bea) (w 0x1ea40d4808905a2 0x63444b851a8363 0x1ea40d480890362 0x154428b8a448363)) (q (w 0x277410488e700be 0x178c2cc89d70b66 0xda402fc0c50f12 0xa9c0868111002e) (w 0x1efc2e486110cf6 0x17ec41d85ad0f82 0x132419888970bea 0x1e8c06986050ef2))) (q (q (w 0x86613586b50eb6 0x434088801700bd 0x1f0413580dd054e 0x17ec2e485f50f7e) (w 0xda411185ad0cf6 0x17e41d861106c6 0x108c21884791281 0x1e8c02f88968437)) (q (w 0x1de202fc6b50eb6 0x63410c805f0436 0xb44155852903ae 0x6940cf88a70e6e) (w 0x1ea40d480890362 0x10c41f283c480bf 0x1082044c423084a 0x8d20d2c4b107d6))))) (q (q (q (q (w 0x11041e241a9958e 0x866065828a8363 0x86e124832d0be1 0x17cc06d8a910491) (w 0x88c2f685e50b42 0x7ca124c36906c6 0xaae1b483630446 0x246a168c4730789)) (q (w 0x22d2249c49713c2 0x2562280c26b0196 0x3ac212451b8afe 0x16ce1e0844a8b33) (w 0x101c2f8c43d0789 0x194e4e288c28be7 0x1c7a11bc2370401 0xa0425c471f910a))) (q (q (w 0x3ec008428187fe 0x8da080c4230202 0xbdc28a8513043a 0x1d6e4498482846f) (w 0xd723c4c87713fd 0x163c379435d88f6 0x13cc46746f38e3a 0x1ed2422c30b0632)) (q (w 0x94418540f381e6 0x23340b188738cd6 0x115406e80f290eb 0x94448c89a690ef) (w 0x22405e852684a3 0x166a219c4970866 0xeaa449c055009e 0x1ef2453ca7f061a)))) (q (q (q (w 0xccc2b247bd87ba 0x40c2e3870c8acb 0x11e41e2470d8846 0x162c12848d988e6) (w 0x5ac04d801c84a3 0x11dc34b424f849e 0x158c2b3447789ea 0x159e030865a8ac7)) (q (w 0x115c32dc3f50905 0x246e1d484248d2f 0x1c74390c69b0e41 0x1c3c386871e9287) (w 0x17b2379c8d90de6 0x1bcc38e470d8452 0x1c3e4db84848de7 0x2572491c1331245))) (q (q (w 0x1bcc390495d8b02 0x1c861998a308de7 0x25ce1c180fd1029 0x269e38482e50d65) (w 0xf424e1c0cd15dd 0x83c11743d188aa 0xf40a9420f85ee 0xf613d812b057a)) (q (w 0x8be1d583e51351 0x169217bc3a114e5 0x26a613a82950562 0x12d425983e70789) (w 0x125c13a85270a92 0x149c18182fb1352 0xa6217dc275092e 0x69e0d384a3043a))))))) (q (q (q (q (q (q (w 0x9d424b81cf0402 0xf12181c2fb001e 0x13f429384390a82 0x12cc1f381a70402) (w 0x3c17d8303096a 0x253a0d3c275092e 0xc0429342fb8702 0x12bc1d58043057a)) (q (w 0x25ec4fe820104ea 0xaf627882fb092e 0x744180c3850021 0x125c15e84b50607) (w 0x12ca15ec2fb034e 0xbec0d384970606 0xbec1c082bc85f7 0x69e0d38300857b))) (q (q (w 0x12cc28183290dd1 0x125c0d381870316 0xbee1d48a72834f 0x69e24b82bd034e) (w 0x20e211fc23f03e5 0xf1c35b42bd84f6 0xda41b185570446 0x44a180ca091296)) (q (w 0x1342cd43038196 0x6fc15343299242 0x8ac33041bf854a 0x10f4334422b8f6a) (w 0x12be2c0896a87cf 0x1c6225ac4730fb9 0x15e440e44fd82da 0xc1e19f83068a83)))) (q (q (q (w 0x8da0d2c3a30349 0x13143a84237841e 0xde62c98378867f 0x1932375c1870dd5) (w 0xdec310438b8716 0x1876062861c86f7 0x1afa17fc46d05fd 0x251c572462181b2)) (q (w 0xc064a383008c9b 0x1afe2c981791415 0x11862bf854508c1 0x12ca097c27d025d) (w 0x8b629088c1045a 0x158a1f8c40707e1 0x29e432f83bf08b2 0x1d460fa88e08e33))) (q (q (w 0x20763bd84bd0ef9 0x1d7a41cc5370aa5 0x119c51a48e1897e 0xccc49785649243) (w 0x11d40af812c925f 0x251e3e68528825b 0x12fc3b4494f8902 0x26a625e878c92d7)) (q (w 0xf42253c4a71035 0x27162e185cb0c96 0x275a11ac3ab0469 0x13bc3c449d793a2) (w 0x11d42b847898af6 0x16044ac49e18a8a 0x279e2a48a0e92b3 0x1e9a503c52f0f4d))))) (q (q (q (q (w 0x253c3d34a3185ba 0x28c450347838f06 0x20a602e8828929f 0x281e12184d51391) (w 0x8aa518c40b1091 0xe844e94a5f88aa 0x133622a84cc93a7 0x2a6a138c271145d)) (q (w 0x24441524a6f81ba 0x2c2152c7c10f7e 0x1fd43ce40b184ba 0x22ec38b47f58486) (w 0xf4238bc71f1466 0x1c7e3078617101a 0x250c37987170e29 0x1c5619983628de7))) (q (q (w 0x202a38bc9e3114d 0x232a488c44f0822 0xc0424548cb8122 0x252c50482aa9287) (w 0x120c1e3854e8557 0x120e379871c878f 0x7522cfc3310b3d 0x2a1c0f146f38072)) (q (w 0x2aa22a4c4970a92 0x8f44ed471d81b2 0xfa435749e386d2 0xc5c437825a8d5f) (w 0x29ce29a888a90df 0x120a0a0c1410905 0x125c4fe4317862e 0x47403c82e894f3)))) (q (q (q (w 0xcc440c4a9b8236 0x176c2df80d1124e 0x66600d81990bba 0x284c22a87db145d) (w 0x176e24b8a868b7f 0x120a2eec0f51235 0x21cc466466f8cde 0x14b629684828fb7)) (q (w 0x211240cc9bd0905 0x23a4181436b86d6 0x21643fd48458fce 0x1d8625e876090e7) (w 0x862274c4e9067d 0xfb40a948cd8dce 0xafc241415382ae 0xfb61378622857f))) (q (q (w 0x120a311c1f509c5 0x26411d492792ae 0x3fc0a94099839a 0x2cc4ed81430106) (w 0x50e204809d014e 0x1ca20e6c94f0d65 0x17d41d487df0306 0x9a413f82850c92)) (q (w 0x7842a486470a4e 0x128c1e28385031a 0x27fc272850309e2 0x78c39b87350e56) (w 0x176c2bd85830b1a 0x1b5c24b82db0906 0x27fa0f0c52f0a52 0x78e29a84550c5a)))))) (q (q (q (q (q (w 0x15ec2c687370e56 0x1cd429484970e52 0xea40d4891a8a93 0x192421983c48353) (w 0x125c0f081a9034a 0x14a42c18549070a 0x24fc0d886ca834b 0x1da40c684f100ba)) (q (w 0x14a428184a30702 0x69c241849713fe 0x15dc35982af0e12 0x1a942a1810083c3) (w 0x1ad454686810306 0x6340c281a70906 0x40624b84a3004e 0x17449f84410d81))) (q (q (w 0x1bf41c083c50eba 0xeda2a1c4a3031a 0x9f45078423086e 0x150c17d80fd12be) (w 0x7dc080805f1176 0x128c0d58185004e 0xabc2bb85290a06 0x120c0c084f103c2)) (q (w 0x125c4ff84e5034e 0x4062bb86b281fb 0x3f20c2c3e30909 0x22e207ec1a5110a) (w 0x10cc4af41e188aa 0xede158842485f7 0x10e4251818d1205 0x19ec2d681f709ba)))) (q (q (q (w 0xf8e4a3878510b6 0x112c1cc81610285 0x9ec25889e714ca 0x80454985030a12) (w 0x117434783e30356 0x1e1442d867b0c32 0x28cc37086ff0e7e 0x22144a385770a52)) (q (w 0x125c451818112f6 0x3f40d281a70906 0xba07ec1a5055e 0x147408483691046) (w 0x20ec267828b03be 0xbe02981930c3a 0x120a029c0bf0849 0x2a34308410983b6))) (q (q (w 0x1f340c0c3690287 0x1a3c1238529110a 0x23520d2c75f081a 0x6ae1b4855109ca) (w 0x77e06586e7147d 0xa2e4e983830cb9 0xa2c347814308b9 0x1e140ef86c30e62)) (q (w 0x221434d86a70f9a 0x1d7c0d285770a52 0x3f43bd81930e56 0x50e07e877b0982) (w 0x1cac0a188a30e7d 0x1bfc157872a8287 0x241424141438286 0x28cc3958143034b))))) (q (q (q (q (w 0x12b40ed869c8287 0xa2e07e89ac83bf 0xf8e14589e90de9 0x203424483f31495) (w 0xd8c461861709a2 0x15ec3c4844d0656 0x50c45d87371362 0x22ba219c3e30e46)) (q (w 0x26c43c4844d0656 0x50c21985350e6e 0x7aa1f1c3e30e46 0x1a2c05f826300de) (w 0x225422683ff0842 0x14d41c380271172 0xf8c394869b0e6e 0x50c1d7828b0dea))) (q (q (w 0x100c1e2428b81fa 0x1bd40ef82e687c7 0x4541e284ff03ca 0x50c07e83e3133a) (w 0x1c9c40a852f1476 0x1ca44a984730e52 0x1cda08ac28b0e4e 0x4540a189b11176)) (q (w 0x113445c8142822b 0x15ec39b8535022a 0x188c28841158a52 0xa2e442873483bf) (w 0x2fc1db4115822a 0x1bf21dbc1150286 0x163c38943e38b5e 0x12da219c0fd0a52)))) (q (q (q (w 0x1bda21bc4f10746 0x14a42c78433055e 0xedc25b4433822a 0x18ac31285050a5e) (w 0x4541ce867f130e 0x242a26ec5290b1e 0x150e0e885098676 0x50c26e81e10e79)) (q (w 0x1cec2c1874b0a6a 0x786294858f0866 0x10ce081885f0789 0x1d7429783b710a6) (w 0x10dc21944dd822a 0xede08a852f076e 0xf8a219c4c10df9 0xede26e80fd076e))) (q (q (w 0xedc1f1c2af0229 0xf8c2608708876f 0x160c07e878d0ed2 0x50c1db88bb0a52) (w 0xf8e4828114876f 0x10de1b188430f69 0x25ca26ec5770d49 0x152608a841515da)) (q (w 0x1a342728acf08b9 0xcac1d0861f096e 0x74417b8525125a 0x1b0439883830c7e) (w 0x1bf452e8535119a 0x160c07e877709ba 0xf8c24181e10a52 0x152408a852f059e)))))))))) (q (q (q (q (q (w 0x150c08a41e1876e 0xbde0a181e108aa 0x78422a85090229 0x1cc422541e18286) (w 0x4424080c1086a 0xac415682f70706 0x160c0c381150a5e 0xedc0a181e10a52)) (q (w 0x3f42a48386830f 0x34c05f875283c3 0x4341de863b0656 0x171420689d306c6) (w 0x15c01786950c22 0x64c25288ff0092 0x163c3a684c10ed6 0xb1424182af0e16))) (q (q (w 0x7843bc81150a5e 0x15ec07e878f0286 0x18ea017c1870a52 0x13fc0e882b10b76) (w 0x45429784411282 0x1b34294857b030e 0x13043b5802f0196 0x14bc38582c50906)) (q (w 0x3f43c78115055e 0xbe294857b030e 0xabc3858383135d 0x45407e878f005e) (w 0xbe294857b030e 0x45401785770d69 0xbe294857b030e 0x124a05fc2e30a5d)))) (q (q (q (w 0xe0c30240fd8a06 0x5f40ac4115902a 0x4cc2208431087a 0x12dc3e98acd0287) (w 0x1dc035863b03ca 0x1ad403e84c90656 0x120c2d381150ef2 0x14bc170874d1212)) (q (w 0x22a03ec3b9005e 0x134c2db802d0062 0x155c0cb8ae70bc6 0x23ec2dc82a70fce) (w 0x1f0441d87c7151a 0xcc430786110c2a 0xa741bf84c906d2 0x1a52016c0dd04d6))) (q (q (w 0x7ac11e802d04c6 0x1e8c01784a50876 0x75c02f83810f1e 0xb843a686b50906) (w 0x1de400f87ab0a5e 0x1f42d38909022a 0xcac0a1402d816e 0x103426480a31282)) (q (w 0xb41de86d90806 0x1de435a802f0016 0xb843a685a7022a 0x1f448484830a5e) (w 0x442858998805b 0x42018c3bd0706 0xc41d0808b8706 0x14a402f86f1005a))))) (q (q (q (w 0x28ec173402d80fa 0x218c22e86948063 0xa1441d8611155a 0x120c173826b0326) (w 0x1d34003870b053a 0x15c123829080fb 0x28e10e84e280af 0x250442e84ab0a21)) (q (w 0x1a5205bc3bd0732 0x76c20680dd00ae 0x4563a6848f0f0a 0x29bc49e8a830549) (w 0xda4503857d0c1e 0x250406e84410d9a 0xe741cc823d0ef2 0x4541de80b70712))) (q (w 0xa642ad87ab0146 0x1f425682790d6a 0xa741bf8a3b0e9a 0x1e3c016870b0f46) (w 0x14a4297805f0702 0x7d805e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,93702598165064096694992915),(1,1805979735667294212),(11,153933305790469),(14,62871116281942085112832142),(15,1139537711398584407),(17,98967322140813),(22,9372067512758750748798),(23,16711999542),(24,9187311814706059346072),(26,8376949633909195151582347344945156),(30,510088727061914898414886371472),(31,963883583378350223),(38,1261055727171215367),(41,9187518998429987684449),(43,292756517445353489),(47,17047003262),(62,76775977064519684657840254),(68,1761430),(69,110511791423622),(76,71938096854073946101915783),(79,8523413693230765957263),(80,423386198627786759),(81,138554371768509),(83,932341890627543180),(87,7674638251220450508936),(88,102266460979345),(95,1144051203006005272),(113,51509329287318229683920247373133037572),(114,25994340335139282386731012),(116,1116993323170717828),(121,38388006882169101574660118),(124,1144040757645615145),(126,9482747980501556699262),(128,1135044007576961048),(132,8412152194057900466201),(139,122105418783589787157012497),(144,101165338599559),(150,9408825870374407446678),(151,986388934245400723),(152,76169411036720840517574803),(160,869298643609600052),(163,9150584977888203546665),(169,932349587209011350),(180,123707407655065),(184,7674552683927042113669),(185,62569032400989367489888392),(186,8301904129064732737693),(191,421967749017621098016838501415330152333316),(192,562985691106377764),(193,14093884498193632993367),(194,563003286043926564),(196,2048163),(197,15839568035),(199,226507918942295),(204,3456759802112935742742340370331298469932892181),(210,16711606324),(211,127008962437301),(212,8523413693779313754247),(213,114859759716414395868110913),(214,1026915284316102788),(215,436889300391763985),(216,1687709),(219,21103644608690191010825628886476464148),(221,255041944812201889348811350041),(223,767611684168060962188527058950),(230,138550612819992),(233,819750800968704134),(234,1035927981531652230),(236,130868618329266607427567657),(237,8412530502476195242009),(238,140203706269883),(239,9298230995219213844655),(241,75264155684656063101804631),(249,38085074311363111413989420),(252,6491133728864293958900754025783321),(254,38386973832966430800666649),(256,102266259734690),(261,1387168612171005997),(262,38386973832963681350492182),(263,105016045478050),(265,140753461969069),(266,76169411045734638519992476),(267,1153061709118496958),(268,1387137824704405529),(269,2150096369234795185854336536477712),(275,77077433585028865186873501),(277,1720444885033271343),(278,77078282337941328869294242),(279,77078245336349749439611014),(282,571996610354788228586070671494),(283,1153035866635477154),(284,101167352160406),(287,2555846072995808093765112258986025),(292,3568500365629886830938179284745815317526233092),(295,7674714833306850132113),(296,1139536612759576738),(297,1139516820946182196),(301,106115355779234),(307,100617461989529),(312,292768064599416854),(313,1396163716931960851),(320,436889297707237393),(325,136901412487222),(326,1585320401457225801),(328,292760365736050696),(336,1144051204818452534),(337,1130472229503909924),(338,15237402456538739040278),(341,114859759347119225349611574),(343,16711606441),(350,860288146155643045),(351,106115288719412),(357,1585336894333050960),(360,14967038158),(363,14698602643),(364,101715093651496),(377,155039394127890),(378,15975429841075831193626),(380,9298023808193461977243),(381,8523427206779433689222),(382,1071982619355644069),(383,68009715035036669172654216),(384,940931148534549566186618110017),(385,1261037034668236808),(386,311992929939422362203222278210),(387,1139516821147631763),(389,869298643609600157),(390,140203236565127),(395,139101174472756),(397,1139516821416157346),(398,84628017435285879810891796),(399,851279847053607069),(401,1135012671898681519),(402,1135012671898681500),(404,983009019209995691254937231378),(413,124830114095222515898785879),(414,69822587354720235020370070),(415,4095636594410358423596),(416,1148524020670759074),(417,262474421489161483201370275844),(421,9408974489714014150812),(424,1148522920622260386),(425,140200551743650),(430,1148536115432800413),(432,14094753694022032171055),(434,3579091732649453535280),(435,1441221704109383721),(437,5192920850138506127530136230445213),(444,8301904129064598519968),(445,119998505593084561550655492),(446,8376949633909195151592244694401028),(447,1491011),(453,436896997912944662),(458,807160482324201356930176049158),(463,1148554258851373191),(470,1035942826683719814),(472,5192923323297210287021769358491793),(473,139103523373224),(479,15053020595190753755202),(481,1148556458747240655),(482,1786062),(483,114860939934234693262360653),(485,540419908405385789073630399235132445892629),(486,126035128835749417312296977),(488,15238595941778422685775),(490,28992069757),(496,1040455772763971782),(499,16644841678),(502,15385134050510213914643),(503,71939609626716073085943942),(504,8781663611061588770958),(509,169328750534676),(514,9408879922918737887377),(523,1540300897656692758),(527,15237433991083321770006),(534,631405037375556232685008658455),(535,15827855906080488570906),(537,963862686012719177),(539,572025878461554750),(540,139654890217658),(558,175926222856209),(560,140203236532443),(561,16644841695),(564,15101255863),(571,140204712845519),(575,628941247698974383220416757902),(577,1474612),(588,15436906723),(591,119696643127111072474538050),(592,1261048030589820950),(595,7748727257969004527485739950465046),(598,16711590041),(599,17114456257),(602,14698602649),(604,1261048029516038161),(611,118209781784673),(613,53332622712880),(614,38388006895679900658098201),(615,1387164214124494889),(620,1639370194458083372),(628,2576140869556192473976843096408108),(629,1648378493358686254),(630,1648386740299874350),(636,1153051260939264175),(638,1013423728363749521),(639,127007486189734),(640,2398355982999265452057),(646,4685896368825488023572),(647,7748727289401961281181636551303190),(653,1148544913673683120),(655,1153061706232570032),(662,140754199715892),(671,140204712960188),(672,140204712624301),(677,1148524020133961878),(682,235303877386260),(684,124830113842983000930181145),(687,8191286718314249896081),(689,115465919361883271307444302),(690,14093884496544365289527),(691,7674566194725924208775),(693,11400650846885391155222),(699,16711606425),(706,1139516821281841314),(707,11807303351597028188180),(708,423386195406520339),(712,16711950529),(714,1033125767164584837124),(715,292768064196722724),(716,118210788794515),(717,1787965337157812228),(718,1860020734655873062),(719,117571946960034927953240108),(720,1823994134176776196),(721,15089733919008555704326),(722,99516138307731),(723,16711491737),(724,21542969466),(725,16711688345),(726,3547445),(728,178283314408939000453610389508),(729,138553499181212),(730,84122707042440),(732,3481873),(734,3252501),(735,38386973832963681820270614),(736,140203236532407),(739,69827377504311),(740,3514649),(741,3547417),(743,3318043),(744,2629917),(745,238718269987700756),(746,3514653),(747,3547421),(748,14315123785353289572356),(750,127008022667399),(752,3252519),(753,252559716987521837668862312452),(754,1769972931565568044),(755,14352044320389790793794),(756,1783483730447679532),(757,14499618272979467206722),(758,1819512527466643500),(759,1842030525603495980),(760,1843406),(761,1843409),(763,137454121574547),(764,3121461),(766,1144039658133987369),(767,247727118509875222),(769,1540282755446136851),(770,1144032512986611838),(772,3547447),(773,14942340130748496445506),(774,1148548762098712766),(780,3547457),(781,3252551),(783,110514207334535),(784,3800358072196891090951),(786,114362699792517),(787,14610298737421724516418),(788,756685010740740136),(789,864771401797632064),(790,1076430138117988446),(791,262470492148165809933201719312),(793,3468379737509561810964),(794,140753327743152),(795,3514711),(796,20737433694),(797,1143994578694602878),(798,936844940499099784),(799,963850593599782998),(802,1148555359906676919),(806,14611532850166615253038),(807,3449189),(808,3383655),(809,4612172442925433020438),(810,32947139744644019507281964),(813,1585320401457242185),(814,1008886589873487968),(816,1720444885033402462),(817,8486502191234996043910),(818,1139516820879065241),(819,762603104460553606615871422470),(820,16644784334),(821,9445602263833815302304),(822,17114603743),(823,9408969986663806894132),(825,69827377766494),(826,77075810226508334890238102),(830,3579091736498750930966),(831,118210789040275),(833,548888),(836,1117010917370028164),(843,1585336894332985417),(844,14906410433264178700332),(845,2089209),(848,391843407707971604),(855,126457260597391),(859,262470492037476332793191841836),(860,193522570109015),(861,62870636653085369849487502),(863,1013431975439507609),(867,9408708773487171616928),(871,16980574236),(872,614079015092353729869429022870),(873,2576128492272046993798201755557932),(874,193520556646417),(877,2072672),(878,16980574304),(881,1139534965237014675),(882,1153061709319749815),(885,8523364150336397041817),(887,9408978994413287415970),(889,1035927981531652233),(892,101165338640517),(896,1026913080930017320),(898,4685936901221664596009),(902,14905469169393964777511),(903,119696643221691613122756674),(904,11437373169107428777991),(906,175930383802423),(907,9408961000908049268936),(908,8276168942867201505423600160178242),(909,103367843486942513972305945),(910,10330505474288394600455),(911,1445725305884565583),(912,11806488200064608313361),(914,1148518522240155798),(920,12282208403),(931,2150098843603716459575852614696964),(935,15237433991081509568534),(936,1135012671898640540),(940,15237433991081979469849),(941,563017030140936272),(944,1026930673116053545),(946,21542740062),(953,15089828501747556081668),(959,140754199961753),(961,16912449632),(964,1148554809680838753),(969,262474118076930293647676858374),(974,1711436586065633325),(976,21476401217),(978,14905541226988472623148),(982,12618036868861838114889),(983,2892057),(984,18858385502),(985,140200014946457),(986,1720444885033271358),(987,1387164214258737193),(988,62568921720526574835605640),(989,11363649242107862032389),(990,140202162659535),(991,3383639),(992,3383607),(993,71939609054679745840750600),(994,2287643992258225815572),(995,3416445),(996,68726725288016),(997,194072191909996),(999,4612235513113774637133),(1000,421971238626495623837783361260723659489286),(1002,130857387319462),(1003,391843407708004377),(1004,14647106643980540108804),(1005,9445602261633315635357),(1006,14899929241),(1007,3383679),(1008,4686035998007800373303),(1009,1261090910469521416),(1010,1013428127551529110),(1011,1387137825643929625),(1012,1387154318519672857),(1013,101715093749800),(1014,106115691282594),(1015,154483330072596),(1016,2892061),(1017,136350247157824),(1018,4612235513111626752041),(1019,53332421566486),(1020,140754200043689),(1021,1387137825644060713),(1022,3137889),(1023,4685968444013859700798),(1024,9445881510652762488994),(1025,17114833145),(1026,17114521750),(1027,1148519072331514006),(1028,1148519072331612310),(1029,436900846740586566),(1030,3514721),(1031,2892097),(1032,176478126587984),(1033,3726535066005522481193),(1034,127008023060630),(1035,101709120864280),(1036,16711688244),(1037,115465033918161135642271766),(1038,1035953273653952553),(1039,123709488177287),(1040,14093884498192558989367),(1042,20871389246),(1043,3468379728163712974868),(1044,3579091728799551922196),(1045,1153060608666992819),(1046,14906410421716555063337),(1047,103366442524819),(1048,7933005284632488460420),(1049,1148524020201029785),(1050,38387195238940657437827097),(1051,9445602264933327036576),(1052,25502392411),(1053,3416373),(1054,136349240836228),(1055,1144039663100477481),(1056,14430052487),(1058,238718269987692552),(1059,1720444883154198590),(1060,140202833739929),(1061,136351724003460),(1062,136352864460841),(1063,101166009729078),(1064,869295894495019144),(1066,1153045214095073440),(1067,4612235486722340921369),(1068,20737663098),(1069,25502408829),(1070,15168397490),(1072,229256563433492),(1073,110511187476625),(1074,16711950520),(1075,1148544911525945506),(1076,292768064330965030),(1077,113262583087132),(1078,4686035980413466722342),(1079,9334921797192333533346),(1080,17614238560735380225243086713983975468),(1081,4612235486722341052457),(1082,1153027619828285597),(1083,38388006895679900456771609),(1084,27649384510),(1085,124806919266468),(1086,571992890495352870),(1087,1139514621721690274),(1088,69827377504318),(1089,110511119958040),(1090,2072825),(1091,124259512311986),(1092,194072191344660),(1093,563017027187785764),(1094,274854729019115366590001463342),(1095,136354743509033),(1096,27985420410),(1097,14647043593583743614985),(1098,68727664812112),(1099,169328482099236),(1100,101167352160420),(1101,3468379728163981434902),(1102,1396149973036736550),(1103,572024229395677246),(1104,1130507972356915350),(1105,16711688375),(1106,2810167),(1107,9408879935014238273736),(1108,6789217068525882196125),(1109,62870636617056572025143429),(1110,1153061707440578750),(1111,53332622712894),(1112,68727664549950),(1113,74961075566961964667256977),(1114,292768064196722708),(1115,9445804942310728138925),(1116,68727664812126),(1117,69827377766487),(1118,15237433991081509568537),(1119,833265998501306502),(1120,1148555905367113890),(1122,571992890495377446),(1123,28412966863738020437475350),(1124,28412966809694825110355993),(1125,7674624745370176069774),(1127,9445868003702573760684),(1128,9408839379524223475862),(1129,1261030437330010129),(1131,1157563659410440256),(1132,1827031),(1133,14647012062339038109700),(1134,846777897297813668),(1135,855785096552431751),(1136,1008916274606768169),(1137,21542969452),(1138,10330568524684251570193),(1139,141303955308668),(1140,2531609),(1141,101167217918125),(1142,436893145997934600),(1143,572008834085085222),(1144,1117002668414541833),(1145,140203706245310),(1146,1261038134985170951),(1147,3449113),(1148,2629913),(1149,1878069767647412269),(1150,1117003217700716560),(1151,238710573137821704),(1152,1002816059322052934992117514246),(1155,14429634655),(1156,16711590057),(1158,21103644591356310488466182758950354988),(1159,97867072192659),(1160,53332421566534),(1161,15348952195426020433940),(1162,7342659925882862485639),(1163,106113812078644),(1164,1139516821281816738),(1166,1720444885033402430),(1167,9445881505702812680354),(1168,140202833797255),(1169,120410953105555),(1170,118209647976595),(1171,9408839382824301903924),(1172,1396149973036507155),(1173,968380035106267314),(1175,572024230267854903),(1176,1153061706232332450),(1177,140202162643145),(1178,16980574414),(1179,16644825303),(1180,16644759702),(1181,16644759735),(1184,139652608147582),(1185,7708187255893969360900892949758017),(1186,1148524020469465248),(1187,138555176222816),(1188,118211393142934),(1189,25502392379),(1190,136353871487108),(1191,138550613057660),(1192,9445881489759759892637),(1193,127008492937417),(1194,292768064330965014),(1196,1148544912532709552),(1197,9334957830937624461457),(1198,1148544913472233662),(1200,140754602811567),(1201,208915598286893),(1202,1148555359436914878),(1203,140203236311206),(1204,119860593426496),(1205,1135017065582485545),(1206,127008023109777),(1207,936859236700463239),(1208,269902968788186869195566759980),(1210,436900842579345416),(1211,15503483006),(1212,3456759802610970293228846808983953707041439748),(1214,140204712566957),(1215,9445602263833748349104),(1216,572024229194113086),(1217,27985436797),(1218,21542985853),(1219,118210990366855),(1220,140204377366743),(1221,18858123326),(1222,136352864444457),(1223,193520556679241),(1224,136353871872132),(1225,1148539963723579554),(1226,136354877710377),(1227,1153027620231151761),(1229,62871780364735335994982545),(1231,136354073288905),(1232,15302459539),(1233,9298167933275330412680),(1234,122609976475712),(1235,9298280511169976664088),(1236,1135032458745274409),(1237,122060220710935),(1240,1148554809681100897),(1241,9445881514501657575622),(1242,12617996332616364138518),(1243,119688342092277903713206338),(1244,193520556679185),(1245,869298094323531929),(1246,16711688373),(1247,3579091732646768836616),(1248,119861197480135),(1249,14499438108649850052614),(1250,1265581320789745743),(1251,562985691710414870),(1252,68726725025840),(1253,14430101702),(1254,14430101705),(1255,6493974569610130817159),(1256,11437445232199360462895),(1258,1035945568818085929),(1259,3456759802611396243640586916833859183545827332),(1260,465523892125557326400555437718122614956036),(1261,7674638256168252850309),(1262,175926222888977),(1263,140202431144134),(1264,140754602909886),(1265,96721740135360661652807745),(1266,1076486768202145926),(1267,1040457422702338226),(1269,1585320401457192977),(1270,175926222889001),(1271,69827377741886),(1272,100617461899414),(1273,1010191112170163810792387452994),(1274,1035946125218201734),(1275,1540278906014343187),(1276,1365185175439622160390),(1277,563003286044205078),(1278,125909249466541),(1279,1121527164602957921),(1280,129757876101284),(1281,12618036868861838041110),(1282,1121527164602982497),(1283,563005483120959529),(1284,1711543788650373165),(1285,1153045214564786336),(1286,124826276812127629019258942),(1287,137454457495730),(1288,103366442524806),(1290,77078319199902630703136940),(1291,1153061707239112879),(1292,8781690634856698331304),(1293,14315015698960621871108),(1294,127008761307337),(1295,1148544913740783817),(1296,1153061709118496990),(1297,106115221364886),(1298,140754602811582),(1299,1261030437329993745),(1300,139103724937380),(1301,14430101654),(1302,136349710737540),(1303,292768064330940438),(1304,140202833682585),(1305,2040033),(1306,14899929223),(1307,122060220784775),(1308,1040432131183337622),(1309,2040001),(1310,1148557008704413871),(1312,127008492937351),(1313,139103590695076),(1314,12618036865013211799574),(1315,1261048029516054545),(1316,169328482099220),(1318,9445746397715199697049),(1319,1013416031379726472),(1320,11437553318590417379350),(1321,93696436884977388666396697),(1322,1860038328989663302),(1323,1148555359436914863),(1324,12618036868861837647879),(1325,1387164214124453908),(1327,14093884498192760496175),(1328,6247229765881803170348101124898822),(1329,14093884489946423287870),(1330,123159933730912),(1331,262470492037476332790507159556),(1332,1035911483957256216),(1333,119687567288493311217205314),(1334,9408708772937214402710),(1336,130857387704455),(1337,572025875709968420),(1338,1387137825308483604),(1339,846844681832268992830538719254),(1340,127008962420909),(1341,17249050688),(1342,15237474523479968129046),(1343,140203236565190),(1344,140203236565158),(1345,14905446628856175190060),(1346,900819987944882217),(1348,38386973832963681350492185),(1349,1144040757645844521),(1350,229256563433508),(1351,71946493676246669305834869284285857798),(1352,1261021641035620359),(1353,105015642783906),(1354,1387164214124494893),(1355,127008761045158),(1356,32038674262801896899411984),(1357,614076294640315697284754096273),(1358,17114792159),(1359,1116984526607818884),(1360,6789217066326187851933),(1361,31133418946813199999688726),(1362,14093884496541143916583),(1363,1022421581367271574),(1365,126459138613289),(1367,53331683188784),(1368,136354743509065),(1369,136354543124689),(1371,7674777876553801015432),(1372,1720444882952609847),(1373,1148544911525994658),(1374,1391626030229389320),(1375,1153048512093036720),(1376,837764099563708551),(1377,16644784207),(1378,136354743263273),(1380,1071983718800367782),(1381,140202833797270),(1382,131407143452798),(1384,127008962633926),(1385,1153061709319962807),(1386,67102135271651103980306574),(1388,1585320401457242129),(1389,9150274191577006022788),(1390,71946615422695656987404639681611186180),(1391,136352864460901),(1392,1148544913740849359),(1393,2150175604651270268315717607825425),(1396,31133049917337438513209366),(1397,68916667739741308687400985),(1400,1144024264971444265),(1403,127008962699471)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2730340,get4 s2730340 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2730340 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2de45f8507096d 0x192c24284531285 0x17242e587c70c2e 0x10ac06e81110b8a) (w 0x14443c28acd03b6 0xee405180b71466 0xdfc25686b50776 0x1f4024800b053a)) (q (w 0x156c3d5836d0e9a 0xbc297802d0e16 0x2502051c3810a52 0xc940e9844109fe) (w 0xdb42ad80a30646 0x14bc016800b053a 0xa62005c02f0a52 0x184422e40a384f2))) (q (q (w 0x1ec26786951076 0x14bc14e874d05ce 0xb438583810f1e 0x28c241826b00fa) (w 0x28ec017805f0016 0x1c4032863a8017 0x22c1d0861e80cb 0x1e12038c00b0de2)) (q (w 0x123c3a683f3155e 0x1d343858695048e 0xe0c00883a1077a 0x14a40168a3b00e2) (w 0x1c2a038c6f10016 0x19434a802d00ae 0x1de406e8a3b0e9a 0x1a435a8037102a)))) (q (q (q (w 0x1c400583830c76 0x140c251400b805e 0x14c0f5402d8a52 0x34c06e823d0ef2) (w 0x44c08683690092 0x17ec41d85c90c22 0x120c017805f1492 0x14e2d386b51212)) (q (w 0x7d42798a05119d 0x125c07e84a280cb 0x14c385883f00e3 0x14a451d87850e9a) (w 0x14e005805f1466 0x28ba02fc05f00e1 0x182c46d80719506 0x135426985370c4e))) (q (q (w 0xa741bf85570aa6 0xcc410d407d84d6 0xd8c1b48a950daa 0x19e430c85ad101a) (w 0x6c41e7807d0cf6 0x120c065826b0d9a 0x1c2c2d389090d6a 0x1e3c1c380130bfa)) (q (w 0x1e14473874d00be 0xbc51985291476 0x14c005876b0f46 0x14e4da89d88017) (w 0x17243e386171411 0xcb4138405f8b8a 0x3841c7841c80fb 0x1a6c2e3800a816f))))) (q (q (q (q (w 0x75c40b802f01fb 0x45444289a6822b 0x28cc353411583ae 0x38400d85a08287) (w 0xa141438a951506 0x16b444e82a704e6 0x9ac14e837f0c12 0x45608a852e82fb)) (q (w 0x56a0c3c7df0ac9 0x16ac35341d182d6 0x12b424141e18b22 0x876519873e8437) (w 0x1a6c017800b0666 0x9ac0ec427183c2 0x120c142c3d503b3 0x1bfc1388143095a))) (q (q (w 0x78439f802f022a 0x251a0a1c69b0016 0x50e5198143110a 0x50a0f0ca110905) (w 0x22143a5873d03c6 0x29ca0f1c69b0016 0x9c624b87410326 0x22143a586f703c6)) (q (w 0x120c135869b0016 0x78e0178115095a 0x6c2156c9a50841 0xab635e82ad0746) (w 0x120c13582710ded 0x1d2c0178115095a 0x9c634d800b110a 0x27fc27884b512d1)))) (q (q (q (w 0x78e0a181e304e2 0x78a138c0f11291 0x28ec34f41e38b56 0xe8c4e541e383c6) (w 0xb161cc84048563 0xa12171c1650acd 0x49409e42858666 0xc8e2d2848285ef)) (q (w 0x50c50284970059 0xede23a89b0805b 0xcac19987890015 0xee60f18143005e) (w 0x78c34d88810015 0x12d41e243bb8772 0xf8e44286b287ab 0x22143c644058776))) (q (q (w 0xeec2788a050863 0x10c221dc3c50286 0x123e1c084318776 0x186439082e30d25) (w 0x298c28280230d0e 0x22143bb8709005a 0xccc1dd8529095a 0x10140f1869b0016)) (q (w 0x8d40a18a0509ca 0xf042188497091e 0xbc14e81150876 0x140c17d84a28047) (w 0x281401185290352 0xa7421d8431092e 0x8e0a18115005e 0x9ac0f183b90b2d)))))) (q (q (q (q (q (w 0x253c2418193005e 0x221438480230d66 0x562011c3bb022a 0x1cfa016c09b06b6) (w 0x25da08ac9470b8e 0x18ac32e863f03fa 0x63a0a1c3890022 0xf741f041598ab2)) (q (w 0x2b41088092831f 0x2bac3b640938166 0x80414789e6815b 0x140c0c58a01078a) (w 0x4520c5ca7909e6 0x16cc017818b140a 0xba0d4c57b0016 0x171c38441e3822a))) (q (q (w 0x78c0ac81db0dee 0x14a42bd800b0352 0x26f4519852f110a 0xbc24189090046) (w 0x227c22684208353 0x1c241e285350746 0xccc0ac80ad03b6 0x76a056c02f0046)) (q (w 0x8c05686f702b2 0x15ec005802f1212 0x26f451981150a52 0x14a42bd800b005e) (w 0x9e421c8a0e815b 0x29c450c865d03f6 0xa741c28a6509e2 0x62a08ac497005e)))) (q (q (q (w 0x2b408a8a0509e2 0x2424294857b0a5e 0x6a422484411466 0x171c39e40ad8906) (w 0x18643d041158eee 0x3340c985e28317 0x28bc45a859701aa 0x9ac14e837f0666)) (q (w 0x76e19985008353 0xbc0f181590229 0x2c51d88850046 0x79401841158d36) (w 0xfac1ef84b7077a 0x2b41418107053a 0x10842978023005e 0xe7421082d1073a))) (q (q (w 0x1cea018ca33022a 0xbcc42b41159476 0x36400a80030b9a 0x43409f813b01aa) (w 0x17ec2e485d50226 0x9ac14e837f0fce 0x8c05680cb005e 0x2c0ed874a8007)) (q (w 0x2b4001869b1476 0xe4428023005e 0x1f6a00ac2b10361 0x1b2a0edc1630b1e) (w 0xab200ac885002a 0xc00a802f01fa 0x14d449740159476 0x3f438b800a81fb))))) (q (q (q (q (w 0x22143bb8a0509ca 0x28cc3b68031005e 0x28ec39e41e3802a 0xf120f1c01503c6) (w 0x1db44d883b708fa 0x6a20f2c0151466 0xccc517822901b2 0x3f613580fd118a)) (q (w 0x1cf40ed82e10865 0x12940f2800b01fa 0x22143bb802f015a 0x8c00186c10dbe) (w 0x78c3b780310eba 0x17e45244003802a 0x2af43f340158aa2 0x32c00a40fd8196))) (q (q (w 0x110427883c4802b 0x1c6c0d98389096e 0x6a622a87bf117a 0x2440edc0a70789) (w 0xc2c4cb84410fda 0x234c349826500ca 0x1b2c0b181a90b86 0x1fe438481b70196)) (q (w 0x2c106874b0b1e 0x1bb43b4879f0d36 0xc444280ad128e 0xbc011800301ba) (w 0xf2c452837a80cb 0x37414e837f0bd2 0x1cec3a2831d019a 0x170c2fa87fb1476)))) (q (q (q (w 0xbc01880ad04d6 0x13342ac80230006 0x21dc19c833708aa 0xbc01180650006) (w 0xdec45281be8353 0x13e06e8055009e 0x6cc27283cf07dd 0x23240c18719037f)) (q (w 0x18dc014838f0d0a 0x17bc2f4837b0b36 0x105414e837f094a 0x21dc19c833701ba) (w 0x115429a8671078e 0x33406285590c82 0x796105855083c7 0x12940f1804f021d))) (q (q (w 0x17a42e1845501ba 0x17d40f285e50bbe 0x9ac29a85590ce2 0x1cec43b83370672) (w 0x6a451d84cd0e8a 0xc4011802f015a 0x1802018c0650006 0x28ec39f8a531306)) (q (w 0x2b400180651466 0x2c018802f0046 0x2e519875e8007 0x120a001c69b0005) (w 0xabc34e402385b6 0xc607d8422805f 0x22d2027c33312a9 0x167a032c26b0666))))))) (q (q (q (q (q (q (w 0x2c44ed40ad865a 0x78e18a84828353 0x120a0fec0f11445 0x11f42af420b852a) (w 0x8a61cb82708423 0x8d61bb858506e5 0xeb2138c0fb084d 0x24435d80ab0076)) (q (w 0x20e4180428f8d5e 0xab6229865a852b 0x1c2a158c8610b89 0xe1438042d18d36) (w 0x108c51a80fb0c52 0xc38186fb11b2 0x270405e885c85b7 0x108c51a84210c52))) (q (q (w 0xe041c1849911b2 0x120a05ec00305b6 0xac4089427984f2 0xb8e29b88b885b7) (w 0x1f22168c8bb05a1 0x2892179c4d307fa 0xb4437e42fb8af6 0x22d205ec709017a)) (q (w 0x2782168c8b10a32 0xb54241431586b2 0xc76065858685ab 0x120a1adc9bb0905) (w 0xb74241419b8336 0xa4e149848285bb 0x120a14bc2970905 0xc4c24143098612)))) (q (q (q (w 0xa6614c84828627 0x120a14dc29b0905 0x68424142d385a6 0xb0616084828343) (w 0x120a161c2c30905 0x9dc241427584ea 0xc3e187848284ef 0x120a188c3110905)) (q (w 0xa0c17741a38346 0xbae14182ea85df 0xba2173c28305cd 0xa0c19242e98506) (w 0xc861908482864b 0x120a1b9c8dd0905 0xc7c24142398472 0xe5e2a58482863f))) (q (q (w 0x120a1dbc7b30905 0x85424143b991d6 0xeee43f8482842b 0x120a1e5c87b0905) (w 0x25f424143df924a 0xfae4bf848287c3 0x120a1f7c8a90905 0x1bbc24143fd8d8e)) (q (w 0x109e44c8482880b 0x120a218c82f0905 0xde424144339542 0x7e141801e86f3) (w 0x120a21dc2830da1 0x27f424141a7834e 0x124e4a78482891f 0x120a133c2670905))))) (q (q (q (q (w 0x27c424141cd839a 0xa0e1418a9a8957 0x120a051c0a30905 0x29e424144ad90de) (w 0x16602c83028907 0x149a181c53510ad 0xda2264c54704ee 0xc3c14c44dd8c22)) (q (w 0x93c0a0430f84ee 0x138e0618588849f 0x138c3ab87b10651 0x140e28b88b88a03) (w 0x1f9c2d6867b0aad 0x3ec3f245078a32 0x22a07dc43d078a 0x28cc07d881f0dd2))) (q (q (w 0x1d3c287841c8117 0x15b207dc7df0f7e 0x1de2238c54508e2 0xc4ea45098d36) (w 0xe043ae450b8dfa 0x14463b7850f897e 0x1bf400187710a16 0x8d418d866a8a17)) (q (w 0x169c3ba42358b16 0x2b605685d88637 0x1dd228bc5830a59 0x243218dc31b0a16) (w 0x142e1b1836713da 0xde2293c279121d 0x171c395437982de 0x12a632884a88a87)))) (q (q (q (w 0xd2021c0431229 0x37445e871b094e 0xd63ef87bf08aa 0xeea23ec47d0c19) (w 0x206a253c55b09f2 0x13e63ef87bf08aa 0x7f22a4c57f1159 0x28cc38341fd85aa)) (q (w 0x1c1c44280bc8a97 0xa5205ec54b0dfe 0x2941b4429587a6 0x1d9c5018774814b) (w 0xb7e16f80bc87a7 0x18ca22fc45f0cd1 0x1ec1d9454b81ba 0x2a9444e43b380f2))) (q (q (w 0x154619c87c10fbe 0x2f2136c26d05e9 0x236c387402f805e 0x44c086898f00aa) (w 0x157a17ac5c9101a 0x7f418d455f82ca 0x7c60f880bc83fb 0x2f22b2c1e30535)) (q (w 0x9e414b41a38346 0x3ac07a883c8acf 0x47c01d842481d7 0x22ec0fe403b81ea) (w 0x7f63d483170f4e 0xde21adc16706b5 0x1dea2bec2d5122e 0x7f43c045858702)))))) (q (q (q (q (q (w 0x5043f6883683fb 0xc4c16a8167122e 0x16262c082d586b6 0x7f216ac58f05a9) (w 0xb541ad857d0b12 0x19e03380bc83fb 0xb5639683810e4d 0xf120f6c1ed0179)) (q (w 0x214405e435b887e 0x219c1ee85128afb 0x160453f84ef114e 0xe240d98a7687bb) (w 0x12c606e84b10966 0x16522c4c43f1381 0x183425945918036 0xabe15780bc8b2b))) (q (q (w 0x6240ff869b0871 0x4437488850022 0x7fe13f83068313 0x12b213fc479146d) (w 0x240d4425384a6 0xc1e26186548353 0x25c221cc4c51119 0xccc2df44ad8986)) (q (w 0x93e0f1824e8987 0xd8201ec34f0079 0x1574253434f8a6a 0x5fe0c8817e86c3) (w 0x2f21b5c36d06d5 0xdb629882e585ca 0x2f212ac2550179 0x96405e425784ae)))) (q (q (q (w 0x6760ce80bc84b3 0x2f20cdc19b0179 0x97c05e424b8496 0x98613080bc84bf) (w 0x2f2167c2cf0179 0xb1c05e42e185c2 0xb4e16980bc858f 0x2f2131c2630179)) (q (w 0x1e405e424d849a 0x1fe03f80bc80f3 0x2f2039c0730179 0x18c05e406f80de) (w 0x1ae03580bc80c7 0x2f20d0c1a10179 0xb0405e42cd859a 0x7060e080bc8583))) (q (q (w 0x2f20e1c1c30179 0x72c05e41c5838a 0x7260e480bc8397 0x2f20cfc19f0179) (w 0x71c05e407780ee 0x8e01180bc838f 0x2f20f4c1e90179 0x7bc05e41e783ce)) (q (w 0x2f60f580bc83df 0x6b20e9c1d703a5 0x75c17641ad83ae 0x20e0eb808283d7) (w 0xbaa176c1d705dd 0x75c17342eb83ae 0x75e0eb82e885cf 0xba63a083810e75))))) (q (q (q (q (w 0x42118c23103a5 0xb1c15d401192ee 0x70418542ef8392 0xd1442782bb06de) (w 0x129e14e82c70206 0x984262c2c706ed 0x167e4ee86988abb 0x16962c782e10a55)) (q (w 0x169e1fc84d70f91 0x16be2d083bf1506 0x334062859b0c99 0x16ce1b182230cce) (w 0x26a22dbc0230a5d 0x6414445bb8702 0x15f200cc0cd021e 0x1bc05a4289858e))) (q (q (w 0x62212bc08f04ae 0x17fc364457d838e 0x22143a545bf8d62 0xb4c1b845cd9476) (w 0x1aac2d587428bb3 0x93410045ab8006 0x1fc1de45db84b2 0x117e232845e877b)) (q (w 0xaea232c073149d 0x1312082c1c7020a 0x39c0c444c5868e 0xb9429740ed81da) (w 0xe840e584b68bbf 0x4407380c08743 0x1f542258383086a 0x4627783a10ac2)))) (q (q (q (w 0xa5a060c58306d9 0xb644d082790346 0xae415e81ee8743 0x70410042bd8576) (w 0x19d41a8827b0576 0x96612c81f0886b 0x2024403827d0af9 0x4ac56081888afb)) (q (w 0x4a60ab815b0252 0xc3be84bd0b09 0x1df42ef88e10bbe 0x68c21345858006) (w 0x16162c28780884f 0x10622f1c0790231 0x273a1ebc41b07ae 0xaf40f6406380c6))) (q (q (w 0xaf657b835a83db 0xe4100819b03e1 0xd344ae41c38386 0x13d43de85128833) (w 0xc5c169829a8a27 0x17f60e28a968bf3 0x187623389210cc5 0x13bc28d82130459)) (q (w 0x187e0e181e88a37 0x9844ac84070789 0x340c4462388c2 0x2932004c00f0012) (w 0x21541e2400d8be6 0x11b41e2400f887a 0x19b450545f3887a 0x12462f984908c53)))))))) (q (q (q (q (q (q (q (w 0x67e270819f0945 0x19c270c0730311 0xdca315c27d0be7 0xc8616083210336) (w 0x15cc51a89e50841 0x187c27081f08ae7 0x159c219830f049a 0xf12219c1a305b2)) (q (w 0x15fc2a484e193c2 0x18fe04e83c48c77 0xf12323c1c71141 0xf12324c4770886) (w 0x4b60b2812d0422 0x79a328c19b04b1 0x2f20f3c2b3041e 0x11d41e2420f8366))) (q (q (w 0x147c0a0834b142e 0xace0f183170b02 0xf121a5c5850d4d 0x2884290847595c2) (w 0x147e230857f08ce 0x39e09180e70be5 0x11dc2bc84710789 0x17f42908a5688e3)) (q (w 0x9340e281ee8cab 0x26cc2ed88b683df 0x13bc23781dd1002 0x802126c57f08c2) (w 0x9dc44344618992 0x2a0418682308993 0x196e13587fa8463 0x15242b885450789)))) (q (q (q (w 0xeea2b8c4670afe 0x13de29f847109ee 0x2b62096c0ef0259 0xec0f0465d88a6) (w 0x11dc1ad403b8ab6 0x156e0d180bc83c3 0xe942148041006e 0x18342fe88c08083)) (q (w 0xe9600484ef12ca 0x125c24181c508c1 0x1312230c0091502 0x176c28944c58b02) (w 0x187427a856d0a8e 0x147c004857f0116 0xd1c4ae85728a27 0xd1408245478b02))) (q (q (w 0x58431f80b2820b 0x1e42b6c2630167 0xb7c0b382348ae7 0x10241e242df8012) (w 0x2462306c2630166 0x11e456a461d8382 0x40c204809d1196 0x142a31fc00902c2)) (q (w 0x4a2285c45107f2 0x24046809106a6 0x18642d685868123 0x1a44024860c8b0f) (w 0x1ffa25cc4b90226 0x139e22b83f509ce 0xfcc1ff85730d21 0x23f42b686908ae7))))) (q (q (q (q (w 0x89419f456d933e 0x1c5417a8616844b 0x172c2d681f88cc7 0x23a425c41f98c32) (w 0x9ec15b466b9492 0xade0048a930402 0x1e52336caf70cd1 0x1d843b14675897e)) (q (w 0x1a361c0888e8d17 0x25aa347c795109a 0x28cc3be46938702 0x289c47c845c8d33) (w 0x67c0e082b68d4f 0x1cca0cfcaa70576 0x119c28946bb88d2 0x171c35d44678f52))) (q (q (w 0x41616381048a27 0x1e6c17a85fb050d 0x1d9c13580cb0eae 0x224c46d81108d77) (w 0x129e0b184a68d7b 0x5d2097c12f1381 0x7c20bac009058e 0x1bc0b946c180ee)) (q (w 0x2740ad894d011a 0xada046c25f02c6 0x129c08182550496 0x24dc4a94173858e) (w 0x95635d86c88497 0x136c12fc6351269 0x267c3128990856f 0x162621f8589094f)))) (q (q (q (w 0x11dc49a425584aa 0x19a212ac2550f52 0xd3423bc4af13c2 0x1e9c18187a90b02) (w 0x95613586c904aa 0x187615d861d06e1 0x241638103068a 0x24163861c8c6b)) (q (w 0xd7c53d86348c3b 0x286c09f463584c2 0x175c1fc83ff0bce 0x19ec44a845108ae) (w 0x179e42d85350ce6 0x179c3d4847b0a8d 0x1b043ab879b0ece 0x804009819d0406))) (q (q (w 0x9f413d81c10312 0x4141a2892b0576 0x2416382610206 0x95439986350f4e) (w 0x1ac436480cb0f02 0x292212ac449020b 0xffc476454790b2 0x179e3b3869111e2)) (q (w 0x23649b808d0361 0x1fb43e2828f1355 0x179c49b808d0656 0x414004816304c2) (w 0x129a046c6b10f02 0x234147c4411382 0x25b40d8408d820a 0x41435885e7094f)))))) (q (q (q (q (q (w 0x1a4231ac08d0f02 0x92c31a44a7894e 0xfe44db408d811a 0x18842cd88b9112a) (w 0x2252125c53504d6 0x1e54253853507fe 0x1ea43ab879b0496 0x24147876706ba)) (q (w 0x1ac404680cd018a 0x41412a87a70f02 0x95649981b0811b 0x41404681730e65) (w 0xda41048a82811b 0x18442e285071202 0x21842a380d901aa 0x7843d385bf05a2))) (q (q (w 0x1d5c3cd86630f52 0x1ac436480cb0e92 0x12144c786d2820b 0x185c325831d06c6) (w 0x17142e485cb1076 0x9bc05d85d282e7 0x44c015805501ca 0x8260658173021a)) (q (w 0x171443081e10f4d 0x1e9c2ea855484df 0x39405d81e10276 0xac02a8757082a) (w 0x1ea4137810d0226 0x1d5c3cd84150412 0x1b2408287490196 0x1d9c3c086b1011a)))) (q (q (q (w 0x2ee199898a8057 0x185c4db880d131d 0x28bc1b188af11b6 0x12e406680e58666) (w 0x2ec2e387a70886 0x41613587570f36 0x21842e284410971 0x121414a848a8277)) (q (w 0x172c3e386170c96 0x29a0f0c5c50b92 0x1bc1e2894d0122 0x98c22081610166) (w 0x122c348844d07e6 0x1e52037c6d5090a 0x14cc4bc847b12ca 0x252c2a9832b0662))) (q (q (w 0x18243e388fb06c6 0x1bc32586430c32 0x1e9c09d80cd018a 0x1e6c08287a90892) (w 0x9ac3c087490eae 0x241c45c40a78ece 0x40c22487a70a6a 0x41605387330f02)) (q (w 0x190c30c87c70555 0x1e9c3cd806f0c96 0x1d2408287a90c92 0xac05387670f02) (w 0x1ea2015c6b1011a 0x17fc03280d3100a 0x1cca037c7490196 0x1e9a037c06f1276))))) (q (q (q (q (w 0x29e3a485c70b12 0x1a240c4812f0849 0xe0c0538733130e 0x1bc36482550f52) (w 0xae04686b10056 0x8d417581030761 0x5cc53d874902d6 0x9bc43087a90f4e)) (q (w 0x20a4089844d0b8a 0x1e6c3b385e700ba 0x32c3c0802b0eae 0x51a037c0090d62) (w 0xac1c0878b126e 0x12b2037c6c900de 0x29d42a7898f0982 0x172c41d87c70c96))) (q (q (w 0x44c22884570b8a 0x23629a805d1052 0x1ea2053c63f0361 0x1e9c3ab835d011a) (w 0xac03787670892 0x23600486b10f02 0x234082c9cd0361 0x1e9a046c06f0e92)) (q (w 0x44c0f0812f8892 0x4143ab876700ba 0xac3c086b1011a 0x1104336408d80de) (w 0x1e6c1258795158a 0x1d9c06280cd0eae 0xd743d484490f4e 0x1a4209dc0090e92)))) (q (q (q (w 0x1ccc44a83ff014e 0x1e9c29a87670276 0x1d241ae87a90892 0x29e3c081050012) (w 0x19ec1fa86190a15 0x14d442d88951172 0x234405881da8277 0x1ea4220847b0122)) (q (w 0x34c34881610276 0x1e9c0f084a1035e 0x1d9c3ab879b0892 0x23405381050012) (w 0xac3c086b100de 0x32c55e8a488057 0x236004834080df 0x1fb2048c0090401))) (q (q (w 0x2418f40a78012 0x5060048140820b 0xd420a3c0090615 0x2448c41738012) (w 0x80600483ba83b7 0x256a104c009123d 0x2449342558012 0xa3e004899284df)) (q (w 0x96a14ac00907dd 0x241fe425b8012 0xb4600484048557 0x2a4a185c00910cd) (w 0x24113431d8012 0xc7e0048664844f 0x2aea19ec0090679 0x2417f43418012))))))) (q (q (q (q (q (q (w 0x8de004823685ff 0x9421a8c00906a5 0x2411642518012 0x2c600480b0845b) (w 0xdaa1a9c00910e9 0x241bc435d8012 0x8d6004823486d7 0x93a1b0c00906c1)) (q (w 0x24418424f8012 0xec600483dc86f3 0x4a21ddc0091261 0x2421941298012) (w 0xace00482b287bb 0x176a0f3c00903cd 0x2430f43ef8012 0x1016004851a87fb))) (q (q (w 0x70a212c0090869 0x2412641c38012 0x2600484f6849b 0x164c24087f3001d) (w 0xdda219c02b0e92 0x5ee2c9817b068a 0xaa1bbc4450055 0x119c219c4330a26)) (q (w 0x10d61bb87a70056 0x1cca221c4470055 0x34c037857106b2 0x1e9c21987a91596) (w 0x17401586c906ee 0x110c3588767086a 0x24dc3ee802b0116 0x31c06780e28057)))) (q (q (q (w 0x18242d68a4904d6 0x216c436867b037a 0x1baa037c26b0666 0x38e4b389df133e) (w 0x1d9a1bbc3791321 0xe7407143798cea 0x10ce47c850a81c7 0x28d401883850311)) (q (w 0x110e4308912886b 0x2364018827f0311 0x62407a8a2a8063 0x1146157872281eb) (w 0x9f613e885d1381 0x115e00185a50e85 0x119e44285a50e95 0xdfc06280cd0495))) (q (q (w 0x92e39d8745053a 0x1d3412585350a8d 0xac22b82e1102e 0x92e01584670a5e) (w 0xac12585a508a1 0x92c2d2821c8497 0x1bcc0f8421d8056 0x1a6c10e424b83d2)) (q (w 0x28ec015421d8056 0x114625f874285c3 0xb8439d821d0006 0x17243f1421d8056) (w 0x1cea170c5fb0846 0x171c3cb445188a2 0x39222bc7990e5e 0x1e7c05d811300aa))))) (q (q (q (q (w 0x110a02ac26b0f56 0xf1202ac05503c2 0xe1436584410062 0x2ee30280888063) (w 0x32c1c280310b8e 0x113421a403180aa 0x1cdc39a85351172 0x1c9a018c37f0062)) (q (w 0x3963b587690b8e 0x10d63c28543128d 0x221416780e50062 0x2922018ca330a5e) (w 0x16b45478a510172 0x6f4448867b0c02 0x14d4135833310b6 0xb3c4d3869d118a))) (q (q (w 0x1a0c24d852f110a 0xc435a80030d56 0x1e6409d87968063 0x10cc08940b98eaa) (w 0x4ee1fa805d1052 0x23b2219c4bf0171 0x22209dc05d0276 0x14bc17380898206)) (q (w 0x1e32018c03106be 0x40e00184570976 0x40c2e384bb0e59 0x1a52081c00308ae) (w 0x27d44d180d3148e 0x9400280210362 0x15406583870d9a 0x40c3d5873703c2)))) (q (q (q (w 0x2214167837f01ca 0xc424080030a5e 0x28cc16784348043 0x8402ac52f110a) (w 0xc25d86aa8043 0xc401086a90d46 0x396442802a8043 0xc08184c70865)) (q (w 0xc072868b0056 0x87401580210062 0x10ce57887988207 0xac01080030206) (w 0x11a43974103843a 0x251c14284bf0efa 0x396015800301ca 0x1d7c432846905cd))) (q (q (w 0xac010835f01ca 0x862072c103043a 0x1b3424680cb05c2 0x16340078193088e) (w 0x1dac3c2878f00ba 0xac010803101ca 0xf12007c103043a 0x22434e40319456)) (q (w 0x1ad400186ab0e0a 0xac10e800f0042 0x21aa007c02b0d36 0x1c8c1358303139a) (w 0x28ec3a685cd055e 0x9f433f40218056 0xb9c4c383830312 0xc1c0852f0932)))))) (q (q (q (q (q (w 0xac01080899476 0xb5c0c44021801e 0x27341c181b10896 0x15424088851082) (w 0xac00780210112 0x225c0de85908043 0x1bc524886d14a2 0x224157869d04d6)) (q (w 0xc3558683082a 0x154c33d85ad0c12 0x1a7c44286b30a6a 0x3c01086b51476) (w 0x3e015869b0056 0x8625a80f10061 0xf52015c2850f2d 0x8400740318452))) (q (q (w 0x86478810a801f 0x1e0202ac12b0121 0x22622a806f888e 0x172431b801900a5) (w 0x14e30086071076 0xb6a072c2b10219 0x29ac1df88930b46 0x40e1c6891108a6)) (q (w 0x42e2e1851d14f9 0x87600786330ee9 0x11543d484af0cd1 0x1b2421f80cb043a) (w 0x1dd422284490f02 0x8763a486b1001e 0x20f40a9809900a9 0x27446589db1096)))) (q (q (q (w 0x22ec3d340558812 0x1e541c6821d0133 0x8a63b3800f0eea 0x14d436480cb0a8d) (w 0x111c35887a70f52 0x8408580fc84fb 0x3c3b3877511e2 0x42c08740218196)) (q (w 0x5ec163805d01fa 0x1dd4065802104ca 0x86358800f0ece 0x84364837902e9) (w 0x8a43c0827d0e66 0x1e541c6821d0e92 0x1ea43b3800f0eea 0x3c3eb87748043))) (q (q (w 0x1104334410b8d62 0x42e257810b0d92 0x42c39983150cd1 0x1d240108581095e) (w 0x291c3d789ea8043 0x231c20880528217 0x1c740f28793054e 0x170c2fa8641078e)) (q (w 0x12940db80fb0ce2 0xce422a853504d6 0x1982029c877066e 0x1a144648563037e) (w 0x197c31b8029071e 0x17a42f7837b0b36 0xdf433885f503ca 0xcdc02980cd018a))))) (q (q (q (q (w 0x14d422a88770672 0x2542014c26b094a 0x16041d8830b044e 0x1f5c36480290f52) (w 0x1d9c3cd87570e66 0x1dd400f87a70d62 0x22ec3d44029801e 0x7c0bac7a700a7)) (q (w 0xd04010800f0eea 0xa601087490052 0x23c4268840f0a29 0x1ac413580fd002a) (w 0x5422386c8802b 0x98429a87330b26 0x3c3ba801f0f4e 0x3f41a986c8802b))) (q (q (w 0x9ac3b3805d05d6 0x1ea207ec6b10e66 0x164c07e8623002a 0xe2456883e6802b) (w 0x14740c9841b0f16 0x1dd435887e70432 0x1efc2e2883b001e 0x1b24065810f0b86)) (q (w 0xd142ae805d088e 0x1e043f98593002a 0x1d9c3a480210052 0x29ec30e40158d62) (w 0x51c1b7402184c2 0x23c4422402982c6 0x1314216816b04d2 0xa436488bb0f52)))) (q (q (q (w 0xaec0e080210f4e 0xd140698261058e 0x1ac400a80dd0e66 0x12fc00787750e92) (w 0x1e2a014c7670f2a 0x22ec0c987a90762 0x7c3d380cb11fe 0x1d9c02e800f0eea)) (q (w 0x149404f40fd8d62 0x13cc0e78a390476 0x58c1a28375028e 0x4ac0a9803c813f) (w 0x58c1a2826504b6 0x43e1ff89be807b 0xd140d884f100a9 0x15601e873102c6))) (q (q (w 0x19642208ac30ac5 0x43c32089c30fbe 0x1ea429a845513d6 0x17400787750eae) (w 0x15434885810d62 0x3f4364803d013e 0x129400f87a705de 0x36c06987670052)) (q (w 0x5406e8733068a 0x1d2400787750d62 0x4943f780588053 0x32c27e81530d22) (w 0x111c36483e70d62 0x1d9c01487810fe6 0x374399834501a6 0x3c3ba86b1002a))))))))) (q (q (q (q (q (q (q (q (w 0x1f5c39940158e92 0xf600787750053 0xfb400c81e512f1 0x19c42e185f50c12) (w 0x60c27c86870d02 0x139429a8877066e 0x89c11088cf0f52 0x1d5c1ba81470632)) (q (w 0x1ccc06e826b0f36 0x125400787750d62 0x296202ac7a70f16 0x25e42d086070c6e) (w 0x19c42fa81e50bda 0x9ac06680c5006a 0xcdc19c84550a6a 0x1ea401ac6a110ee))) (q (q (w 0x1dd43cd87570b02 0x1e543588733001e 0x1ea204fc4490f4e 0x154195834d10ee) (w 0x11240b187a7013e 0x1dd41c0803d0d92 0x1e543588733001e 0x223c3a48261002a)) (q (w 0xf63ca80150702 0x164c02ac40b0921 0xf404fc7810fe6 0x21da01ec0150e92) (w 0x25141ba87a90656 0x58c3d3835306ba 0x3c350877481fb 0x15b2087c7330d62)))) (q (q (q (w 0x3142d08a910882 0x640f285ed021e 0x156433885c30bea 0x14d443b8339066e) (w 0x98407e85810f52 0x374135879b0eae 0x1ccc3eb86c90702 0x1dd4358801f0f4e)) (q (w 0x17d42674019801e 0xd4c2c087a90ab2 0xe043c5801905d6 0x1ccc13587d70d92) (w 0x27c00787750d62 0x6600a8749007a 0x212c0e080770511 0x1d241a2802103b6))) (q (q (w 0x22ec23b87a88043 0x1dd41b880210f4e 0xb1c1308345001e 0x162c0ba40218e92) (w 0x543a480210b02 0x8600787750032 0x843ca868d0029 0x1e9c1a080528043)) (q (w 0x840078775003e 0x5404f87490032 0x1a343ca40158e92 0x13e452f84388033) (w 0x862e189c50fbe 0x20ec3df87e90f59 0x283201ec5c50b86 0x192c32085870f4a))))) (q (q (q (q (w 0x115401e8901090a 0x2ba406b80db0196 0x1de2bc8ad2807b 0x1d5c01e809f8f52) (w 0x2ba406e87330f36 0x1dd43588767002a 0x224c24f403d801e 0xac443081130c86)) (q (w 0x2ba406b803d0f4e 0x1dd43cd87570196 0xf6358800f0ece 0x3142d1838b0b5d) (w 0x3744aa8621019a 0x2444220826b0cd6 0x3c3ba8767071a 0x1ac400a87570f36))) (q (q (w 0x3f63ca803d0d92 0xe140c4884b0c8d 0x110433484f50c8a 0x23c2087c73106b2) (w 0x43a095c0490c1a 0x3f43998ab1153a 0x1b2409788bb0f52 0x1dd43ca8781007a)) (q (w 0xc0201ec767001e 0x122c0fc844f0cf6 0x190c0e48485055a 0x1f5c43087330c22) (w 0x1ac43b387570196 0x3c3ba801f0f4e 0x7c04c40fd802a 0x44204cc00f0eea)))) (q (q (q (w 0x1d5c39980dd03c2 0x54358800f0eea 0x7241ac8594821f 0x7c3d3844d021e) (w 0x51e277800f0eea 0x1dd439980dd13f5 0x8ba0a9c6b1001e 0x12cc3ea80430a42)) (q (w 0x54c0e4835912ce 0x13bc220812b028e 0x7c3d380990f52 0x1b24358800f0eea) (w 0xf63c0803d01fa 0x1dd43d3801f0ce9 0x7e01e800f0ece 0x10e3b386750079))) (q (q (w 0x32c04cc1e10225 0x51e1c2883c81fb 0x1ea4186810f0e62 0x13043c5804308aa) (w 0x7c07e86c90eea 0x1e043b3803d00ba 0x1d5c3588015001e 0x3c45d877482eb)) (q (w 0x1ea418681468307 0x5d40a987310306 0x1b2402184c10f16 0xf402e801f01fa) (w 0x1ac400a87810ece 0x1e9c222801f8eae 0x10e4c185c4807b 0x10c3d483590c75)))))) (q (q (q (q (q (w 0x32c3508733003e 0x1ac400787750d92 0x175409f4147807a 0x2d404281538aaa) (w 0x1240b6840f04c6 0x51c02c81130d22 0x1b24065801f0ece 0x7a02cc03d0d62)) (q (w 0x16602c8147888e 0x1b2406580430225 0x1d9c02c805d007a 0x19d201ec1470d62) (w 0x32c35087330b82 0x16400787750d92 0xf43d486b10ece 0x54a00fc147003e))) (q (q (w 0x1443b983bf010e 0x10c089845b08b2 0x2741f3403d8196 0xf4348816d0126) (w 0x124205810d0706 0x11143d380430226 0x1e6c00f84550f02 0x1ac436480cb0eae)) (q (w 0xa201ec00f0eea 0x3c3ba85790dca 0x1ea4364844d0d62 0xf243174029807a) (w 0x184409f848b014a 0x155443085d5101a 0x32c227845301fa 0xe041e183e68087)))) (q (q (q (w 0x10c3c08059803e 0xf43d480290f4e 0x1dd43cd87570d92 0xebc3588015001e) (w 0x2243ba4029803e 0x26e201ec00f0052 0x1442cd8a6b1112 0x22cc46880b08087)) (q (w 0x35c021869102c2 0x44c08680d301b6 0x1a84399873103c2 0x267c226879b0eae) (w 0x1ac409780150882 0x1dd4014803d0f52 0xefa021c01f001e 0x4443b9808985e6))) (q (q (w 0x1e6c3ab856d03c2 0x1dd42208453089e 0x4bc00a83810f16 0x33400f800f0052) (w 0x1912049c6b10086 0x2024291866909ea 0x43c0f0811101a6 0xd7c3ab809305da)) (q (w 0xf43d48441089a 0x1ac4014812f002a 0x12c2d18088807b 0x64c11e81808097) (w 0x12c348856d0166 0x267c021803d0092 0x114c1c084410f16 0x1dd43cd8757089e))))) (q (q (q (q (w 0x7c014812f0d62 0xa40378015001e 0xcd431c86668053 0xe043c5809f0a1a) (w 0x32c00f879b0eae 0x226c3eb873301b6 0x1dd400a86c90052 0x121201ec6b1001e)) (q (w 0xa401e87a71112 0xf635886c90196 0x6ac33040438dba 0x16b43ef86110cf6) (w 0x1e2c33385f51076 0x14d428683350702 0x102c3cd87570f52 0x1e9c00f803d0f02))) (q (q (w 0x32c41380db0086 0x1dd400a86c90052 0x1e0402c86b1001e 0x22ca01ec043007a) (w 0xf2021c40d04c6 0x1e742744059825e 0x203433d866107a2 0x17d42fd85ad0fbe)) (q (w 0xcd419787cf0cce 0x1d5c3d484370a6a 0x209c06d82e30f36 0x1e2c00787750052) (w 0x1ac402c80150702 0x16cc1b44089803e 0x172441d87c70c2e 0xd0c52a40938b8a)))) (q (q (q (w 0x147412487cf0c1e 0xb8c14383fb0a32 0x209c06d809301ae 0x184405284888127) (w 0x27e2fd883b101a 0x296c02880930f29 0x1d5c3cd8099013e 0x1dd401e84410ada)) (q (w 0xe043c58029001e 0x5400f86b100b2 0x9a40e4872480a3 0x26404f828700a2) (w 0x1ccc00f87570ada 0x22422080d30d42 0x1640148827007a 0x1ac40078775002a))) (q (q (w 0x9ec05888b280a3 0xbb435388090d22 0x224220899f00a2 0x209c39980d30e62) (w 0xd7c00787750d42 0xf4014801f0d62 0x111c01e4051802a 0xf2028c0510f02)) (q (w 0x183c2cf40598892 0x724548833b0b42 0x1e6c3ab87950042 0x12a010c4cd0e66) (w 0x12e4ba867d07ee 0x1e6c3ab80210686 0x1f3c17180c5019a 0x3c3ba87a90a6a))))))) (q (q (q (q (q (q (w 0xe043c58029002a 0x1643d386b100a2 0x1c7c2cf4021803e 0x36c3b985a1077e) (w 0x1d5c02186910042 0xb8c06280cd0f36 0x1e2c01485350f9e 0xf4398801f0702)) (q (w 0x1643d384cd0e66 0x3c3ba80150f52 0x132010c6b100a2 0x1e9435b85a1138a) (w 0xcd419780210fea 0x14d421b82e30f9e 0x1e6c3ab80590f4e 0x3140668029002a))) (q (q (w 0x1ac402883810f16 0x3c3ba87a9003e 0x27ea00ac03d00de 0x1e9c00787750052) (w 0x14cc3e7402180b2 0xf3c27a83bf0c8a 0x1e6c3ab8a9d0cd2 0x8406e87730e66)) (q (w 0xa417180cd0eae 0xe043c5800f0eea 0x110402c87a7003e 0x5401e86b100a2) (w 0x7e171804a802b 0x5601e801500dd 0x8623f83e9007d 0x52014c1670245)))) (q (q (q (w 0xada01ec74905be 0x1d9c562803f84a2 0x6cc27f89348087 0x17d43ca87c1054e) (w 0x1e2c13587b7097a 0xc7c399404b8702 0xf400a80430096 0xf63a487a714f6)) (q (w 0x8ac1ec828d0871 0x20341e9841d082e 0x19e43df87df09f2 0x1d9c3ab885b0ce2) (w 0x3c3ba87a908aa 0x1efc1e9837c8087 0x28b400985530ce2 0x59c3b387570232))) (q (q (w 0x14d4007877508aa 0x5413088330f52 0x1a441ff875a8027 0x11543b3801300f2) (w 0x1ea429a800f0eea 0x4e00a82611066 0x1fac009807f0051 0x4e01e8749002a)) (q (w 0x113422a84190f51 0x15bc0c982a28097 0xec4277834d0f16 0x12fc3ca80430b02) (w 0x54164873304d6 0x1e52026c00f0ece 0x10c419884d0616 0x1e54346804d002a))))) (q (q (q (q (w 0x10e00787750096 0x12e1a68a9d12b9 0x10c00789fb0ee9 0x136516811c8087) (w 0xa60b3802900ea 0x1d2401e80430025 0xf62f981188027 0x543a482df0f4d)) (q (w 0x98441980528087 0x1dd400a87eb0e92 0x1e2a021c043001e 0x192c2d687b7007e) (w 0x102455b403f8f4e 0xeca028c265126a 0x1a441328051056e 0x1ea422a803f13d6))) (q (q (w 0x540b382c90e66 0x3c3d387750ece 0xfc2578934807f 0x1e9c3a4804314f6) (w 0x24d412d8abe807f 0x1d4034883d03fe 0x29ec4ca81670236 0x1e9c01f83810f16)) (q (w 0x543a4804301a6 0x2ae43e8403f8026 0x18242d687df112e 0x14d42a9867b0ce2) (w 0x1e6c3ab87a908aa 0x1ccc028c0e101be 0x3c3ba80150592 0x14cc42c87b680a7)))) (q (q (q (w 0x3c1d882170f16 0x14c1a686750b02 0x1d9c00a82c90e66 0xfc3a480130086) (w 0x225c55c817e80a7 0x18242d687df0aa2 0x14d42a9867b0ce2 0x3c3ba879b08aa)) (q (w 0x16600a82c90e66 0x1643d4804b0031 0x1dd4164873301be 0xfc0298015001e) (w 0x6602180130e92 0x59c11a80510f4d 0xfe0078775002a 0xfc419830b0ce9))) (q (q (w 0x1e9a01fc767002a 0x1792028c749063e 0x10bc32c820305e2 0x10e4275833d0822) (w 0x1a5c1fc84bf0f2a 0x1ed4330822b0596 0x19c433c87df101a 0x115402885350aa6)) (q (w 0x543cd87570f52 0x3c3ba876701a6 0x10c00c803f0e66 0x19d2028c7490026) (w 0x29b41a38523042e 0xfc39980510b02 0x34c3a480150ece 0x4e00c80430026)))))) (q (q (q (q (q (w 0x643a480290029 0x28b409440138026 0xa640887148033 0xfe4067853b14cd) (w 0xa403289810e3e 0x37c19984550e2a 0x1b22014c20d01c2 0x1e6c3b38029025e)) (q (w 0x4c00787750eae 0x1c342b4403f8f52 0xcc29e87df0b42 0x183c0cb8195018e) (w 0x19447789551302 0xccc13587150b2e 0xe043c586cf0067 0x1e6c3ab87a7007e))) (q (q (w 0x1dd43d484550026 0x4c19989ef001e 0x3c3ba87a908aa 0xae431581ec807f) (w 0x178a021c2cd0392 0x19044f5869102ca 0x1d9c3d48455141a 0x12ec0cf878a80a3)) (q (w 0x14419580ef059a 0x1e9c07780430f2a 0x1d9c3d484550ce6 0x1ccc166800f0eea) (w 0xf2021c015007e 0xb34077815f0e62 0x1d9c25f8042807b 0x27ac407845c80a3)))) (q (q (q (w 0x1e9c3dc893480a7 0xcac1b4823d0ce6 0x1ae4325861906c6 0x59401f873301de) (w 0x1d9c02180530d22 0x1ea4009877508aa 0x62202cc00f002a 0x125c56883c50dc6)) (q (w 0x1641d9806d00c2 0x18641b1832b0042 0x1a440b286b90c96 0x3bc028879500a6) (w 0x115400a86730f4e 0x1d9c01f87330f52 0x10c240800f0eea 0x1b456d40218026))) (q (q (w 0x1fc166811e8087 0x1ccc00a80ef0042 0x91c2654051807e 0x218c348405988aa) (w 0x3c3ba87a900b2 0x3bc00980510042 0x8601f8733002a 0x1b54512818b0c95)) (q (w 0x8401fc579126a 0x2b2028c7670026 0x2a341e68363019e 0x14e435b861910c2) (w 0x914120864b0c86 0x1e9c55786d5112a 0x1ccc3cd875700a2 0x1dd4229844f0026))))) (q (q (q (q (w 0x1463b383ff001e 0x27400ec01d0a81 0x15e449a83bb0812 0x59409c802104c6) (w 0x16600a80510d22 0xfcc10f84d10f91 0x18612b808f033a 0x19a404d81350121)) (q (w 0x5942af815b02ae 0x1a6204899a80cb 0x21424587f10279 0x5444ed80ab07e6) (w 0x22ac05e4075824a 0x75410485750a0a 0x15144b28075005a 0xd4403280690cd2))) (q (q (w 0x59409c800500c2 0x1613187a700f2 0x49409e85d106c5 0x56c0aa80850656) (w 0x19a2016c09700c6 0x157c0ab80618266 0x634107406382ca 0x18c195859710d2)) (q (w 0x14516802d0312 0x1e402c832504c6 0x1134028869102ca 0x4e4010835f002a) (w 0xb6009873304d6 0x24d4457832b1449 0x5f453040518af2 0x38414f82050b5a)))) (q (q (q (w 0x132c0c2864b01be 0x1e9c24289fb115e 0x1e6c3ab802d00a2 0x4c399826b0042) (w 0x72016c00f0eea 0xeec204809d04ba 0xfc348893502ca 0x21cc438401d8af2)) (q (w 0xcc44b28533112a 0x255403e87950656 0x843cd8757097e 0x1e9c009826b0ece) (w 0x4640308042807f 0x594226855f02ae 0x1d1a021c0d3002a 0x21a410185390322))) (q (q (w 0xcac1a888b10b2e 0x1a4401f80df0086 0x114c00e87a7035e 0x1e6c3ab844d089e) (w 0x9ac09c8021002a 0x3c3ba87670e66 0x4c1af802d03ae 0xcc40c88adc803b)) (q (w 0x61429c864b01be 0x22e424289fb115e 0xb400e80510f4e 0x1dd4010879b0e66) (w 0x109200ec013001e 0x67407782cd04b2 0xb342be842500e6 0x3bc032402d81de)))))))) (q (q (q (q (q (q (w 0x1414479403f86b2 0x23c09b80b5062a 0x1b401f81f704ba 0x3bc0b28157000e) (w 0x1840c4400786b2 0x56c0ab8097000e 0x6bc34881650422 0xb407783590272)) (q (w 0x4c00a8021003a 0x90c0f940078ece 0x22bc26585390446 0x113402887a71172) (w 0x7414e802d000e 0x842b080150f36 0x140c40540078026 0xd8c08b8368803b))) (q (q (w 0x104c5228000805b 0x225c00d87d901a2 0x1f043df883b1492 0x1784016860f0c22) (w 0x113c535860b0b7a 0x664546400188a6 0x134c26b860910c2 0x263c3e4864b0c86)) (q (w 0xfe03c860c8037 0x225c30180b713f1 0x19042d687bf1492 0x1a4400084890c96) (w 0x11042b9801b007e 0x54083879b0eae 0x1dd400386c90ece 0x1c2000c013001e)))) (q (q (q (w 0x196c52488970b22 0x18443e0883b0e22 0x6e135882d0c1e 0x5c4465832b0031) (w 0x192c204809d03b2 0x1a44305898f0cd2 0x11342278453035e 0x11040af87670eae)) (q (w 0x11243d380010036 0x4c00387330d92 0x3c3ba8015020e 0x164443040198f36) (w 0x27ec0c2864301c2 0xb8c561860b131e 0x1d5c220801b0032 0x1d9c00a81070f36))) (q (q (w 0x1b2422487a70002 0x1ccc0078775000e 0x1b2401e80018026 0x2a200cc015000e) (w 0x18540ad85b9012a 0x91c029845d089a 0x1a4200dc05b07fe 0xd64077801b025a)) (q (w 0x43b3801502be 0x6401080070d92 0x84c1dd40018026 0x15e449a84f50806) (w 0x2a0c29c88b0800f 0x255200cc60b0d6e 0x23ec3dd8a830fb2 0x182c01686111076))))) (q (q (q (q (w 0x113c13582f314d6 0x28b4141401b88a6 0x6c348800502ca 0x1dd41af879b0eae) (w 0xe043c5800f0e66 0x2a7400387a70026 0x160108001002a 0xa1c09e80c7024d)) (q (w 0x155c33d85ad0bae 0x2a0c26980870b9e 0x6e198826b0032 0xb647d824509b9) (w 0x28b200dc26b0036 0x103443180af004a 0x1e52012c69104c6 0x1f0400885ed13a2))) (q (q (w 0x6540cb85390b42 0x37c070860f0366 0xd8c43485971162 0x12043cd875712aa) (w 0x1ccc135800f0eea 0x1e9c00983810f16 0x840008015000e 0xe243ec841e8023)) (q (w 0x154c1de81970ce2 0x14dc208899f1116 0x3c3ba87570856 0x1e2c00a873304d6) (w 0x275a01ec0010702 0x21843ca87bb018e 0x190c4b286090b5a 0x19a424385450c96)))) (q (q (q (w 0xf400d83cf07ee 0x843cd87570bd2 0x1e2c135800f0eea 0xcac3d380010702) (w 0x4c399832d0662 0x4c399826b005a 0x1400880250f4e 0x1fc54e8007064a)) (q (w 0x4010801306be 0x48a002c6c9002a 0x91c348807b02ca 0xd7c00281d71026) (w 0x54399826b0026 0x1600083810f16 0x10ec003c3831459 0x4c1af800502be))) (q (q (w 0x47a002c0150002 0x1fc166838301d2 0x4600a8001000a 0x1a4403d80ef0b69) (w 0x54546861108ba 0x1e2c00881930026 0x1dc3d380010702 0x132000c021000a)) (q (w 0x1fac3c0846502f2 0x1600080150e92 0x2aca008c4fb1591 0x1ea2009c849087a) (w 0x11143d380130b8e 0x43c080050e66 0xb340b44005802a 0x5400280010f02)))))) (q (q (q (q (q (w 0x164c231800c800b 0x6e00a80010f02 0x8622285c70f4d 0x43c0801b0e92) (w 0x4c3c0401b8e66 0x6c3d480150002 0x1d9c33a80048037 0xb24132817a804b)) (q (w 0xf945688ac4805b 0x1d9c002800d07ce 0x43c080150b26 0xf64c2845c801b) (w 0x14348800d0e92 0x1ea400086db0f4e 0xd3c136833e801b 0x1f7c48e8203024a))) (q (q (w 0xcac18e81550c32 0x13f404e867b0ce2 0xf9c42d83cf08da 0x5dc016874901de) (w 0x1b6c3d38535001a 0x543d48025094a 0x3600d80010f02 0x11ac20384051441)) (q (w 0x43c080250afe 0x43c083e7001a 0x1d242d4845c801b 0x1e9c29a84630d7e) (w 0x540068005088a 0x1a443d480010f02 0x9623186be8037 0x1401281d70245)))) (q (q (q (w 0x6c0bb800d00f6 0x1600a80010f02 0x1407782ff07cd 0x1e0400d800d00f6) (w 0x3451880150002 0x60008781002a 0x1e1a002c5770e5d 0x1e642d583810066)) (q (w 0x4001837f0f22 0x561c0878c801b 0x6e39384bf0e5d 0x1dda012c31b0d49) (w 0x39c08e402d910a 0x3fc0c4403f82be 0x1362d881108087 0xe2c33e85a313e5))) (q (q (w 0x9ac06e854b0c42 0x40c2d385e880a3 0x1f406680c50b36 0x37435086210376) (w 0x784026405384d6 0x1fdc1c9834305e6 0x13b425485f4809b 0x166c32c8a95037a)) (q (w 0x9ac53585eb0d6e 0x18244eb4059892a 0x15ac2ab8a950cf6 0xfa02dc26b09a6) (w 0x18600186ab05ca 0x1cf2027c0dd009d 0x18e000800f0b4a 0xb42e382af0e51))))) (q (w 0x142400780630002 0x1dc2016c001001e 0x401680030a22 0xc3b884bd001e) (w 0xb60078001005a 0x14aa031c1f50495 0x65859e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2031669),(1,2040039),(2,1121522761320939574),(3,136352931979415),(4,1148557008570081332),(5,136902620217416),(6,5152229746233205362178380571844632),(7,1761333),(8,1148544912465666214),(9,140204377383065),(10,138551954997348),(11,153933305790469),(12,20771337592410081520240230993343397932),(13,1035937877672247337),(14,563003286044205126),(15,11419163618633396203762745961556439714401955782673),(16,1117016411169366071),(17,136901613223976),(18,14362001432),(20,21103644608690191010875175080387059741),(21,623991297720391897348741439529),(22,704565),(23,1121479873723170840),(24,14430052505),(25,2576128493480935874888136810471453),(26,172884213733461341704739432227091469631513),(29,9482765982802283536436),(30,572025876515201041),(31,101165607100456),(32,567043641308725071407051341864),(33,100615448576132),(37,140204377432257),(38,766327098459348761936578776650848116385504646392365334532),(39,4685864843627626668057),(40,1182079707976090671398692096252127385317974041),(41,11419163621355655159412664179757104230152513429529),(42,140752589496480),(43,292756517445353489),(44,424662771051342619475953348828944134646014148404489425729817283805188),(45,766327098459348748323622524241379523008021629088234094596),(47,154489772843053),(48,1121482625723465752),(49,69520023849412203476451368),(50,140754199961640),(51,84121834545192),(53,110510113611816),(55,16644284512),(57,84121834528808),(59,140204713115831),(62,35738087776278),(63,110511187370024),(65,7379382251952721133609),(69,15101255881),(70,140200686117036),(72,12483674284),(80,423386198627786759),(81,103365100068916),(83,12953575596),(89,8043717261627418091656),(92,5152356030624469916346448161021993),(93,139652406214782),(95,1144051203006005272),(96,139104932274216),(113,9408956497307482267801),(114,562979092157349908),(117,1117010915356762244),(118,10268893316),(121,38388006882169101574660118),(122,968387729606983812),(124,1144040757645615145),(125,124830113842981351662739478),(128,1135044007576961048),(130,103915527053364),(132,8412152194057900466201),(133,3579091728798478155793),(138,136902620020800),(144,101165338599559),(149,74961444497329386017726473),(152,76169411036720840517574803),(157,2576128492271235292022410894843924),(160,106115557081140),(161,38386002167939151762148302034351611929),(172,8522967772538641768473),(185,140200551833772),(194,563003286043926564),(195,15237582629114357489719),(196,9798992004),(199,127008761323727),(205,95118829191208),(208,90718635196456),(209,125905154768936),(210,16711606324),(211,127008962437172),(212,7674683292164526555269),(214,1026915284114505769),(216,1687709),(224,100617059360808),(225,56221839806624734437081128),(226,127005338427432),(227,100616522227752),(228,127005875298344),(229,127004801294376),(230,138546787024920),(232,8191223667918795579534),(233,819750800901324841),(234,1035927981531652230),(238,140203706269883),(239,9298230995219213844655),(241,106115556941876),(243,472950223541218124266982146088),(244,828759099600830504),(245,9150449853405433364521),(247,1040432680737505320),(248,828759099466383400),(254,12953264180),(256,139100905914420),(261,103366442500148),(262,38386973832963681350492182),(266,76169411045734638318485556),(269,16711360564),(274,4095636594410358448172),(278,9408970011955728621740),(279,77078245336349749439611014),(280,9408879935012694573097),(283,140751448563901),(284,101167351906356),(287,2555846072995808093765112258986025),(292,3568500365629886830938179284745815317526233092),(293,69520023849412203543560232),(294,140203236532264),(295,936854838049906740),(296,139103590424753),(297,1139516820946296884),(298,1139521219596877969),(303,1153060609472692400),(304,12953460776),(305,11879456808),(307,100616321048628),(311,1148539963723669556),(312,122060220711059),(313,1396163716931960851),(314,12282388532),(315,12550823988),(316,12013690932),(319,14430101639),(320,436889297707237393),(325,136901412487222),(327,140202632290476),(328,292760365736050696),(329,846777896962129972),(330,828760199649271860),(331,101167016476724),(332,103366039732276),(333,103366442385460),(336,1144051204818452534),(338,15237402456538739040278),(341,1148524020200898612),(343,16711606312),(345,9408744807232529891380),(350,139103724937431),(351,106115288719412),(352,101717106917416),(353,101717107744820),(354,1148544912465666193),(360,1148557006153965620),(361,106115287646248),(362,100062269603894),(364,101715093651496),(366,136901614051380),(371,7084382990301290471465),(372,105559827742784),(377,563005485268705297),(378,8701468188776658315400228334936084),(379,156141053255692),(380,9298023808193461977243),(381,140204444344510),(382,1071982619355644069),(386,311992929939422362203222278210),(387,4021840609816753848364),(388,106115557187636),(390,140203236565127),(391,102815344336948),(392,139100906020916),(393,106115557072948),(395,139101174472756),(397,14362550358),(398,12819292332),(400,1139511322648936488),(401,84672462872628),(404,983009019209995691254937231378),(415,4095636594410358423596),(421,15033171992),(424,17114325164),(429,2072782),(432,1139525068827107380),(434,3579091732649453535280),(435,1441221704109383721),(437,123708011642932),(438,140754199715880),(441,846777897297674292),(443,1117010918577946756),(447,1491011),(453,436896997912944662),(458,807160482324201356930176049158),(459,1148524020133707828),(463,1148554258851373191),(464,900804047979053096),(466,9408879931164336685096),(470,1035942826683719814),(472,9408879935014238224577),(473,1139536060319146121),(475,140200014716980),(476,101167016550452),(477,140754602811564),(481,1148556458747240655),(482,1786062),(485,124806919127092),(491,1540278906820091926),(494,1031410636598706216),(495,118208037281844),(496,140204712501300),(497,136899399221272),(499,16644841678),(501,9445602263833748308020),(503,12483698728),(504,8781663611061588770958),(510,56221839806623085169639464),(531,1031425482018947112),(536,103366442246196),(537,1144040762612105257),(552,1035937878343417897),(558,175926222856209),(559,136354543165655),(560,1148544913940840488),(568,140204713033943),(570,1148544913740873943),(574,1148548762098589886),(577,127008962355252),(583,125909249400884),(585,138548733771828),(588,15436906723),(592,1261048030589820950),(597,100615582826548),(598,32946918338680239438708780),(600,846844687403910876642362712089),(609,4685909891719199383574),(612,124259512311860),(613,53332622712880),(614,38388006895679900658098201),(620,1639370194458083372),(624,140754602803390),(625,423386195674996755),(627,4685936918815461417022),(638,1013423728363749521),(639,127007486189734),(640,982999348172499781774869766169),(647,1031441969324933161),(651,139104932274228),(655,140203236532439),(659,86321730314292),(662,140754199715892),(671,140204712960188),(676,140202833731774),(685,8449401510561984184360),(690,869295894159401012),(691,101166076813364),(696,140202833797310),(699,16711606425),(706,15033639008),(716,118210788794515),(717,1787965337157812228),(718,1860020734655873062),(725,136896043286552),(726,3547445),(731,16710533160),(733,1135017615338299433),(739,69827377504311),(740,3514649),(741,3547417),(742,16711123008),(747,3547421),(748,77378373754336014173110312),(750,127008022667399),(751,16711360552),(756,1783483730447679532),(757,14499618272979467206722),(760,1843406),(763,137454121574547),(764,1139516819603095592),(766,127008761045032),(767,247727118509875222),(772,3547447),(780,3547457),(781,3252551),(786,114362699792517),(787,14610298737421724516418),(788,1153061707440529568),(790,1076430138117988446),(791,262470492148165809933201719312),(797,17114603710),(798,936844940499099784),(806,14611532850166615253038),(807,3449189),(808,828757448319205416),(809,4612172442925433020438),(810,1148544913472086056),(814,1585320400987480081),(817,2576128492271235292022411834368020),(820,16644784334),(822,1117019716550607063),(823,9408969986663806894132),(825,69827377766494),(826,136354877481001),(830,3579091736498750930966),(833,548888),(836,1117010917370028164),(839,16644882473),(841,1135033008501088297),(844,136904633532512),(845,2089209),(855,126457260597391),(859,262470492037476332793191841836),(862,983009018693486864887382687748),(871,16980574236),(874,193520556646417),(878,16980574304),(892,101165338640517),(898,4685936901221664596009),(903,119696643221691613122756674),(906,175930383802423),(920,12282208403),(936,1135012671898640540),(940,15237433991081979469849),(944,1026930673116053545),(946,21542740062),(959,140754199961753),(961,16912449632),(978,14905541226988472623148),(991,3383639),(992,3383607),(993,71939609054679745840750600),(995,3416445),(996,68726725288016),(997,194072191909996),(1007,3383679),(1008,4686035998007800373303),(1019,53332421566486),(1022,3137889),(1023,4685968444013859700798),(1025,17114833145),(1030,3514721),(1035,101709120864280),(1036,16711688244),(1038,1035953273653952553),(1040,14093884498192558989367),(1042,20871389246),(1045,1153060608666992819),(1050,38387195238940657437827097),(1052,25502392411),(1054,136349240836228),(1059,1720444883154198590),(1061,136351724003460),(1062,136352864460841),(1069,25502408829),(1070,15168397490),(1073,110511187476625),(1084,27649384510),(1086,571992890495352870),(1088,69827377504318),(1089,110511119958040),(1090,2072825),(1098,68727664812112),(1099,169328482099236),(1105,16711688375),(1107,9408879935014238273736),(1111,53332622712894),(1112,68727664549950),(1116,68727664812126),(1117,69827377766487),(1119,833265998501306502),(1131,1157563659410440256),(1135,855785096552431751),(1137,21542969452),(1138,10330568524684251570193),(1139,141303955308668),(1144,1117002668414541833),(1145,140203706245310),(1146,1261038134985170951),(1147,3449113),(1152,1002816059322052934992117514246),(1168,140202833797255),(1169,120410953105555),(1172,1396149973036507155),(1175,572024230267854903),(1177,140202162643145),(1179,16644825303),(1180,16644759702),(1187,138555176222816),(1189,25502392379),(1190,136353871487108),(1200,140754602811567),(1201,208915598286893),(1202,1148555359436914878),(1207,936859236700463239),(1216,572024229194113086),(1220,140204377366743),(1222,136352864444457),(1223,193520556679241),(1226,136354877710377),(1227,1153027620231151761),(1231,136354073288905),(1235,9298280511169976664088),(1248,119861197480135),(1251,562985691710414870),(1252,68726725025840),(1262,175926222888977),(1263,140202431144134),(1265,96721740135360661652807745),(1269,1585320401457192977),(1270,175926222889001),(1275,1540278906014343187),(1276,1365185175439622160390),(1277,563003286044205078),(1280,129757876101284),(1283,563005483120959529),(1286,124826276812127629019258942),(1290,77078319199902630703136940),(1294,127008761307337),(1295,1148544913740783817),(1300,139103724937380),(1302,136349710737540),(1303,292768064330940438),(1305,2040033),(1309,2040001),(1310,1148557008704413871),(1312,127008492937351),(1313,139103590695076),(1315,1261048029516054545),(1332,1035911483957256216),(1333,119687567288493311217205314),(1341,17249050688),(1343,140203236565190),(1345,14905446628856175190060),(1346,900819987944882217),(1348,38386973832963681350492185),(1349,1144040757645844521),(1356,32038674262801896899411984),(1359,1116984526607818884),(1361,31133418946813199999688726),(1365,126459138613289),(1367,53331683188784),(1368,136354743509065),(1372,1720444882952609847),(1378,136354743263273),(1391,136352864460901),(1393,2150175604651270268315717607825425),(1403,127008962699471)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2730340 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2034c58311ad 0x14a4000406d8b9a 0xabc01a872280e3 0x1ce43a187450e9a) (w 0x1c42bd858f0e7e 0x1b401680010006 0x14201ac0011466 0x1e141c680530fee)) (q (w 0x3741bf87990f46 0x1cd4544894680a3 0x13c45d872a80a7 0x1c42c1858d00a6) (w 0x13e01a8001005a 0x18c433e801f0801 0xf3c02d85eb00b2 0x11043c783c5009a))) (q (q (w 0x33406283810662 0x1dac03e8a2f0d9a 0x1442ff80e50fee 0x1e643d1826b01ba) (w 0x13c47387370f0a 0x15ec01a800306fe 0xb400080710b1a 0x12fc00fc001055e)) (q (w 0x28ec173852e806b 0x136083801f0002 0x13e3b583810f1d 0xc02688a30e85) (w 0x32c09d404d8002 0x14e22486c480a3 0x1d543c8804d00a2 0x2e40008003003e)))) (q (q (q (w 0xc3c88561003e 0xc34c804d0002 0x11540c2404d8002 0x1e5c2c681930efa) (w 0xe0444285290f0e 0x7c001804d0ec6 0xd4026c02d0002 0x166442800080a3)) (q (w 0x1642dd88bb0ed1 0x144026801f1176 0xe04005402d805a 0x2c519877a8017) (w 0x134028802d097a 0x1e62005c001003e 0x4016c0030d36 0x13a01ac0350016))) (q (q (w 0xb400f804d897a 0x1a6c000800b006a 0xa4362400b8002 0x1e642bb80610e5e) (w 0xc3c885ab0d56 0x3c00580250d06 0x14c4000401f8002 0x1a201ac00b102e)) (q (w 0x9422a80010ce6 0x2fc01a800f0016 0x225a01ac00b0002 0x146135828713f2) (w 0x283406f80e10bea 0x1154199820d0052 0x1ab435a80650d3a 0x7c000868306da))))) (q (q (q (q (w 0x3c0058025006a 0xfc01486ca80b7 0x269c080879f0e6a 0x9434188e70d66) (w 0x42c1800f0016 0xe3422a801c80c3 0x196007800b004a 0x194034c5df0d69)) (q (w 0xd402d80610002 0x1ad200fc00b003e 0x12fc2d5405b8542 0x18600f800b0002) (w 0x400184bf0d55 0x14a032c00b003e 0x160c3bf872f0052 0x2c01280610d06))) (q (q (w 0xc3c88065001e 0x19cc3cb40298002 0x9422a80030052 0x12fc000800f0016) (w 0xc00f80f9003e 0x7e000869b0002 0x94000845500d1 0x1a8a014c00f0016)) (q (w 0x543b440619106 0x1b2a00ac0610182 0x1eac3cf8033007e 0x1a0c02c86b3134e) (w 0x40058015006a 0x15dc0608734802b 0x40058015005e 0x1a1c2d68050802b)))) (q (q (q (w 0x83441080df01c2 0x1ab435a80610066 0x2c012801f0d06 0xd400085df001e) (w 0xbe00f8029002a 0x54017867300b5 0x2c00f80010052 0x1e6200ac0010d36)) (q (w 0x940018455009a 0x3e000800f0016 0xa6000800b07c5 0x28ec2d584bd05d1) (w 0x14a017c00b0002 0xc3b18797001a 0x36005829d0002 0x9ac00f887d009d))) (q (q (w 0x3425e80150372 0x7c00a800f005e 0x1642bb8734801b 0x360008029001a) (w 0x4001802b0f31 0x3c382804c801f 0x182007c54d005e 0x2c00186ab097a)) (q (w 0xc00240298002 0x12f42bb82d4800b 0x340078029000a 0x1a6c00a801f0002) (w 0x28cc1a540058002 0x600280010016 0x1614e837f05e9 0x11f2005c1c10569)))))) (q (q (q (q (q (w 0x6c4006ca1f09f6 0xe041e185f0801f 0x9fc1388188802b 0xd6c1c189c108f2) (w 0xf2c521401f887e 0xa600081a305b2 0xe141c083a101e9 0x16640c4402b8002)) (q (w 0x12aa017c5dd0746 0xb7401d403381ee 0x213201ac0010a5a 0xbc3ca802b0702) (w 0x124c01a835b070a 0x410d402b8002 0x428b8766805f 0xccc22a88ae806b))) (q (q (w 0xfe00085168077 0x1ccc00081a70ce9 0xe0401a803f0076 0x25841ad40298052) (w 0x1ea42bc853f0402 0xc6c0008029007e 0xa422285848053 0xa444287488053)) (q (w 0x40fe84930056 0x24400084c88053 0x120c57b85fd078a 0x1182015c001092e) (w 0xb04213403b8002 0x17e2027c001009b 0x42db40518002 0xc349879680a7)))) (q (q (q (w 0x1ac202cc7a700a6 0x1d9a02dc02900a6 0x1af43134061910a 0x23dc4068847131e) (w 0x185c06180c90fbe 0xd8c331860f0c26 0x1e5427384490d92 0x1e6c3a483330056)) (q (w 0xe04030804f06fe 0x14c39980090f52 0x16402d8001009e 0x40d180508013) (w 0x14c36e80590012 0xaf433a400980b2 0x241c0876700b2 0x1cca004c059110a))) (q (q (w 0x441a804d809a 0x13c5148794809f 0x1ac436e80010346 0x1e9c00487750052) (w 0x97c18883ee809f 0x426d85790a7e 0x1d2402787a90f4e 0x14629e8980809f)) (q (w 0xd9c48085e90f4a 0x192c30c85cb13da 0x28428084e3090a 0x16e3ab879b08aa) (w 0x80425f8a3d0f29 0x1b2402d87a90a7e 0x41c087670892 0x243ba80290d62))))) (q (q (q (q (w 0x1b7402787490f4e 0x94412f40098f4e 0x241af84db14f6 0x2602c88850f4e) (w 0x41ee848f064d 0xf2c14d829704ee 0x68c004854d05b2 0x13e000836a8053)) (q (w 0x149a02cc1fd0d61 0x171c004405b8002 0x248a032c74900c3 0x164032406984f2) (w 0x7f401440598002 0x3ac21140298002 0x19601283851312 0x28b441e805b0895))) (q (q (w 0xc3445383c1070a 0x242a684bf0f2a 0xe0420a87a90ece 0xa43d480650026) (w 0x1592009c6b100b2 0x202014c00105a6 0x8cc4a6893703a2 0x7c40fd83490386)) (q (w 0x98412581e9070a 0xa74030874905a6 0x68c1c08013020e 0x19a202cc0010056) (w 0xe14220883d0082 0x1b2418783ef07be 0x10600081a31312 0x2a0c0ae820705ed)))) (q (q (q (w 0x175c1b183690656 0xbe40ae405b8c32 0x80c29283510532 0x155c26884d90946) (w 0x16c325867b131e 0x10a448086af0cae 0x126c06980d501b2 0x1e6c14e837f0a9a)) (q (w 0x262401583810ece 0x4e4009835f0346 0x16e00080090082 0x20f40ea87510145) (w 0xe144a68429008a 0x2624015829d0a9a 0x2409c835f0346 0x98c2ad40458002))) (q (q (w 0x126000804911e2 0x114024805b0221 0x10600983810082 0x263c1968331060d) (w 0x185c325855706c6 0x17242e5805f0f8e 0x2424d80410b8a 0xa3a020c3810ece)) (q (w 0x1d24169826100c6 0x1643d489890082 0x1e040d1829d0056 0x1643ba40418002) (w 0xeb411b80a2808b 0x15c44908421107a 0x117c02287a90afe 0xe141c081a30056))))))) (q (q (q (q (q (q (w 0xae00087750082 0xcc44c7805f0d6d 0x170c2e582a50c96 0x1b24220812b0222) (w 0x1f43cd829d06fe 0x1d9c06e838b0fee 0x258c12440418f02 0x192c32186190f8e)) (q (w 0xed4061848b155e 0xdfc0888017021a 0x11606e807d053a 0x192c2ab898f0959) (w 0x17142e5805f0f8e 0x1e541c68041008a 0xa741bf849b0076 0x1fdc26687a90f36))) (q (q (w 0xac06e80090716 0x1e041c087670026 0x10600085668077 0xe140f88a9f03d1) (w 0x68c169804104c2 0xec022c7490002 0x12615288788077 0xcac199863b0f51)) (q (w 0xe3406e804880b3 0x4c1c0802b0ece 0x194a024c03b00b2 0x1e5450084d101ba) (w 0x68c00480590092 0x401d80130056 0xf5c1ca402b808a 0x166c209827313ee)))) (q (q (q (w 0x37414e837f0c36 0xe04426802a8077 0x29040348188808b 0x4336838508e6) (w 0x1163ba80450f2a 0x20c01c83a7096d 0x99420480b28073 0x11543a4810b0d22)) (q (w 0xbf2024c0dd099a 0x50c1178041045a 0x29fc11881eb031e 0x1243d483b1061a) (w 0x120c27883850072 0x1e5424b829d0012 0xf143b3802b097e 0x11420a84810882))) (q (q (w 0x41c08013020e 0x170c27281868073 0xccc06e81110f86 0xe601c806e8083) (w 0xf9a020c5350081 0x1f043df84b109e2 0x5643c084970b86 0x1d9c01584bf0f2a)) (q (w 0x12600980450702 0x1a44207824f132d 0x164c06e8049148e 0x120c05381590f02) (w 0x12fc3ca80410e92 0xe043b3805d008a 0x400480130056 0x7ac337822e8083))))) (q (q (q (q (w 0xec41868a7f0462 0x41c14e80410f52 0x11425f8795082a 0xe043b3802b0026) (w 0xca009c0010072 0x4c026402b8002 0xafc1b540338002 0x12fc01940398002)) (q (w 0x69c3ca83810ece 0x4e00080130e66 0xe0400185c70035 0x6e004801300a6) (w 0x4c1c2869b0175 0x14c009401b8036 0xc28787708067 0x6e00d80330026))) (q (q (w 0xe040018a3b08a1 0x6e00d80330026 0x14b435584bf0d45 0xc3f0834b0b1a) (w 0x209415440418002 0x892022c0dd0372 0x3cc03e83db0486 0x1d8c02e892f0522)) (q (w 0x6c02080dd008a 0x2429a80330006 0x2600983810666 0x4c34d821b0d69) (w 0x1382020c0090002 0x15ec022832b05f6 0x2402083810866 0x4c001801b0066)))) (q (q (q (w 0x260048013005a 0x1cbc01983811509 0x2600980030012 0x45425f88190e85) (w 0x4c00183810066 0x4a004c0010012 0x260008009034a 0xd8c30785190b39)) (q (w 0x414940139162 0xce00082968037 0xafa020c0010415 0x418440458002) (w 0x13600083128093 0xa6a02cc0010531 0x413c405b8002 0x17e000827480bb))) (q (q (w 0xc5a030c00104ed 0x41b940638002 0x1a6000823880cb 0x502036c0010209) (w 0x41cb406f8002 0x1d600083b680e3 0x85203cc0010771 0x4100407b8002)) (q (w 0x20e00083de8103 0xf82042c0010cdd 0x41f540878002 0x23e000826e8113) (w 0xa52049c0010211 0x415540958002 0x26600082d0812f 0x10c204fc0010645)))))) (q (q (q (q (q (w 0x413340a18002 0x29600081a48147 0x94a054c0010399 0x416140ab8002) (w 0x2be00082dc815b 0xd82058c00103c5 0x401140b38002 0x2d600081fc8047)) (q (w 0xb4a05bc00105b1 0x40d040b98002 0x2f600082c08177 0x176205fc0010335) (w 0x415940c18002 0x31e0008320818b 0xff2065c0010ca1 0x2e402740018002))) (q (q (w 0x3360308090809f 0x3c437c8031070d 0x3c449c40318012 0xe0c07640cf8d62) (w 0x34e03f811f01a3 0x1e9a012c0cf0049 0x1c3a00fc01f1102 0x144c780c90d7a)) (q (w 0x23dc49486cf101a 0x183c30986170f82 0x1d9c2e387a70e2a 0x1ccc3cd8333003e) (w 0x1d243ba802506fe 0x2ec01940058f02 0x7c3448068803f 0xac3588093017a)))) (q (q (q (w 0x16004800500be 0xaec0e080810081 0x2f402f80c7063a 0x1e040028774804b) (w 0x12243fe8ab8800b 0x58c053836e8057 0x162c06040698162 0x16a058c06304c2)) (q (w 0x16e05081890176 0x1a2050c1330895 0x2e401480bf04c2 0x137c415801a8053) (w 0x162c05880a7017e 0xdda00dc0630172 0x28404f40698706 0x1a61c1894d00d2))) (q (q (w 0x28626987cb131d 0x72c226862d096d 0x12ec3ca83a91482 0x2e43c5853500b6) (w 0x56a053c0090ece 0x5ac04d81a9129a 0xfcc1ff844d0d22 0x12444a88b90692)) (q (w 0x1a43b380a700de 0x1e9c3c080290a6a 0x1ac43ba87810126 0x6c0048005016a) (w 0x1e043588093000a 0x160048005016a 0x29a4354402980a6 0x1400180af0126))))) (q (q (q (q (w 0x1429780090052 0xa40028003103a 0x2dc35840058012 0x1261cd81888053) (w 0x48431e808100b5 0xfcc34883b302ca 0x2834320848913d6 0x1d2419980d30ece)) (q (w 0x24002802908aa 0x12034c0a90d62 0x1a4037c7490fc2 0x1a441a874880d3) (w 0x1840204069800a 0x7bc06580810122 0xcfc1e783aa8083 0x7142798245096e))) (q (q (w 0xac3ff83650442 0x16c3b383ff0102 0xecc033807f0d22 0x1d243ca83330082) (w 0xa40348455082a 0x2a43588009000a 0x32c06680948057 0x1bc015404183de)) (q (w 0x37426187488057 0xaea015c0050056 0x1a605e81c106aa 0x1be05e81c711bd) (w 0x17c00f884b0049 0xac3d38733017a 0xae45d8004804b 0x20d43cb4025804a)))) (q (q (q (w 0x14c01240818e96 0x1640fa81ac804b 0x18944b780b303a6 0xe6450e84030a4a) (w 0x1e54004835b09fe 0xa743c584bd0137 0x243c5898d0012 0x1e401381ac814f)) (q (w 0x1ccc02f80ad0146 0x9405486b1014e 0x90c26540278012 0xcbc2f440a388aa) (w 0x1d941b340a7866a 0x28c22a80510bd2 0x115428080a3014e 0x143d386cf0f36))) (q (q (w 0xac01280270e92 0x2401f86a8804f 0x28e03c81ac80a3 0xc028803f14d1) (w 0x9601380250152 0xa2c00188850101 0x9c0028025014a 0x6c3d340258056)) (q (w 0x18c12a86908037 0x3ec2e188e50f4e 0x1ac422a80dd0d1e 0x2ac0444027816a) (w 0x1143d380630b16 0x6c013803f8e66 0x1d62013c005004a 0x1a442e189970656)))))))) (q (q (q (q (q (q (w 0x162c3b3810b0942 0x37422a87a700c6 0x6c01f80b50d62 0x160028025004e) (w 0x1200dc0b50d61 0x160128a3b0056 0x14a012c0090f15 0xc3be877b097a)) (q (w 0x143c08009000a 0x23d400b803a800b 0x28cc3c5401781ba 0x1a2013c009000a) (w 0x7c04a87310086 0x13c002402b80be 0x120422287828077 0x84002403f800a))) (q (q (w 0x1ccc05c87490043 0x171c01f4043817a 0x1e4098809e809f 0x18e00f805b0312) (w 0x212c031807b00dd 0x1ccc02f801f0056 0xfc1af854d009e 0xec3a4402b8086)) (q (w 0x84399402b8056 0xac02a898c8043 0x1d240b780270b26 0xca010c0050042) (w 0x278a019c0090146 0x13f433d884b0c32 0x5b41f3885b013a 0x2204195803d0d22)))) (q (q (q (w 0xac20584450f4e 0x8400280390e92 0x28cc0158027131a 0x6c3a44005800a) (w 0x8601180288037 0x2dc03f8007023d 0x21c1dd835a800f 0x143d480238af2)) (q (w 0x17442e40278f4e 0xe7c014c1890896 0x22c1c189330362 0x143d487750a9a) (w 0xe619683628057 0x9c25284990055 0xae0128adf0012 0xee22983910039))) (q (q (w 0x2b7c003c0070d61 0xfdc551403d804a 0x238c4ee403f88a6 0xfc17986b709aa) (w 0xfe06e8ae30662 0x6431784d50f91 0x12741028a988033 0x19dc30c864f06d2)) (q (w 0x6426985570cf6 0x1f401f89c70662 0x37424a803b0fee 0xec00a87808077) (w 0x9c2a6802506fe 0x1ccc01e87a90f36 0x2b7c00283af0056 0x2142fb4015804a))))) (q (q (q (q (w 0xd5c00540278312 0x192005c0bd00be 0xdc0b980bf03ce 0x9c0e382b9056a) (w 0x2f402f801f012a 0x126400a87a90016 0x24002835f094a 0x10403983868017)) (q (w 0x62402e8062802b 0x2dc039806701da 0x1dd40108030804f 0x149423a402b8d62) (w 0x62403680bb00b2 0x11040418a410caa 0x1ea4005879508f6 0x112a018c0050eea))) (q (q (w 0x13bc238839d13be 0x193201bc0050f52 0x18642e587c70d7a 0x30c32586430482) (w 0xa0436a8aaf0192 0xcc454c403b87fe 0xe61b1803906d2 0x263c24583f50609)) (q (w 0x1f1c4068839090a 0xec01c86110c2e 0x19540ee80910406 0x1b2401b876708f6) (w 0x1ccc3cd837f0062 0x13bc23887a70056 0x1ea43ba851f0f02 0xae002800b0f2a)))) (q (q (q (w 0x1c35880210029 0x1e004800b0f2a 0xe240a781cb008d 0x28b400e811900c6) (w 0x1840ee801f089a 0x9c0f780cb0122 0x1ac401080230f4e 0x2c3ca87a909de)) (q (w 0x14003802b06be 0x23cc00683c4800f 0x1e9c06e89c70656 0xac00384ef0046) (w 0x1ea4399800b0f2a 0x28435b400d800a 0x25941d285330406 0x27ec1958331089a))) (q (q (w 0x343b3838b138e 0x8c3d3807d0fee 0x1e543c5879b06fe 0x1ccc06e87a90016) (w 0x24002802b000e 0x2c1268794800f 0x1400387810f52 0x7241ac82b4800f)) (q (w 0x17c05e87a90f2a 0x14c002800b000e 0x2e00287a8800f 0x30403580cb0119) (w 0x160413080c500b6 0x1c3a487670172 0x264058400d8016 0x760048ab0802b)))))) (q (q (q (q (q (w 0x13405f800100b5 0x743ca8a1503ee 0x1d2405c8261002a 0x34004800b000e) (w 0xbc3d4400180a6 0x1e2a003c0050d6a 0x2e00480a900a2 0xd2006c4bd0001)) (q (w 0x2a400686b10136 0x2a2005c0010016 0x2e003800b1006 0x77a00ac00d0049) (w 0x25bc01981d3117e 0x287400883990a4a 0x13bc4cf83c50706 0x543b387950882))) (q (q (w 0x1ac400080090a9a 0xe0c24c80288023 0x1d9c3ba80e3073e 0x1ac400480070a9a) (w 0x760688862802b 0x419881b50025 0x14dc32e86b68027 0x2034269894b0aa6)) (q (w 0x184430b89c90f8e 0x4503845d048e 0x7c00e8690803f 0x1e6c00d87670026) (w 0x543c080250d06 0x1c00580110d62 0x2e003869b0e66 0x294358800700ea)))) (q (q (q (w 0x11141e1400b8016 0x1c005843d078a 0xc54540078012 0x14000878f0f52) (w 0x24049400b8012 0x1efc00b40118002 0x19ec33886090b96 0x114c00c84d30aae)) (q (w 0x281c4fd801f0bd2 0x1e9c03e87f70026 0x1e2c3cd837f0046 0x2c00880dd0d36) (w 0x460048001000e 0x443a4804b1329 0x4005869b0f16 0x2c34d87330012))) (q (q (w 0x4e34d87808023 0x3a008c00b0022 0x1dc3d3400f86b2 0x3c4ca40158d36) (w 0x24000869b0f16 0x29ac265400f8016 0x5e000824705e6 0x13bc16288f30789)) (q (w 0x36348800d0f2a 0x1e6c06b8329002e 0x1a6c049878b0eae 0x3200bc0090002) (w 0x1a6c3c5801700ae 0xd8a006c0090002 0x185c4a58369047e 0x342e285c90f8e))))) (q (q (q (w 0x3c3648a0706b2 0xa7434d879b0f16 0x40058015000e 0x1e0088009000a) (w 0x1c4047814b012d 0x3634d8749008a 0x4400680070025 0x1d8401640078016)) (q (w 0x4003800d8ece 0x122003c009000a 0x5141f8809f0706 0x152427a8149029a) (w 0x18a434d846f07ce 0x34003800b0afe 0x1600480050002 0xc0048aab0001))) (w 0x2456280008007 0x50006 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h16 h28 h30 h44 h52 h58 h59 h60 h64 h74 h79 h105 h106 h108 h120 h122 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u110 := (R (R (R u106 (R (R Z2166 u74 74) u105 105) 106) u108 108) u122 122)
  have u98 := (R (R (R u106 (R (R Z2167 u74 74) u105 105) 106) u108 108) u122 122)
  have u46 := (R u110 Z2329 110)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have u34 := (R u98 Z1712 98)
  have u102 := (R u110 (R u101 (R u98 Z1936 98) 101) 110)
  have good : Claims4 f s2730340 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u85 (R Z1075 u69 69) 85),(R Z2034 u56 56),Z3574⟩,⟨Z189,Z1282,Z2435,Z3882⟩,⟨(R u79 Z556 79),(R u85 Z1488 85),Z2858,Z4026⟩,⟨(R u21 (R u1 Z842 1) 21),(R u106 (R u98 Z1752 98) 106),(R u120 Z3299 120),(R Z4138 u60 60)⟩⟩,⟨⟨(R u98 (R u65 Z65 65) 98),Z1129,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3651⟩,⟨(R u79 Z346 79),(R Z1362 u28 28),(R u98 Z2586 98),Z3926⟩,⟨(R Z616 u108 108),Z1544,(R u121 Z2939 121),Z4049⟩,⟨Z923,Z1801,Z3325,Z4159⟩⟩,⟨⟨(R u65 Z128 65),Z1190,(R u110 (R u106 Z2362 106) 110),Z3758⟩,⟨(R (R Z455 u74 74) u105 105),Z1422,(R u52 Z2663 52),Z3951⟩,⟨(R u110 Z701 110),Z1583,(R u121 Z3137 121),Z4071⟩,⟨Z967,(R u101 Z1895 101),Z3427,Z967⟩⟩,⟨⟨Z172,(R u120 Z1226 120),Z2411,Z3830⟩,⟨Z532,Z1438,Z2797,Z4000⟩,⟨(R u79 Z805 79),(R (R (R Z1628 u28 28) u30 30) u64 64),Z3211,Z4106⟩,⟨Z1017,(R u101 Z1987 101),Z3501,Z1017⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1080 21),(R u120 Z2047 120),Z3579⟩,⟨(R Z270 u5 5),(R (R Z1312 u28 28) u58 58),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3901⟩,⟨Z567,Z1527,(R u120 Z2900 120),Z4032⟩,⟨(R u85 (R u65 Z873 65) 85),Z1765,(R u120 Z3304 120),Z4143⟩⟩,⟨⟨Z88,(R u21 Z1142 21),(R (R Z2222 u105 105) u123 123),Z3668⟩,⟨(R Z378 u16 16),(R (R Z1366 u28 28) u59 59),(R Z2620 u59 59),Z3932⟩,⟨(R u79 Z645 79),Z1552,(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123),Z4055⟩,⟨Z929,Z1811,Z3333,(R Z4166 u60 60)⟩⟩,⟨⟨Z141,(R Z1205 u56 56),(R u110 (R u106 Z2374 106) 110),Z3763⟩,⟨Z470,Z1426,(R u101 (R u85 Z2736 85) 101),(R Z3958 u60 60)⟩,⟨(R u79 Z756 79),(R u79 Z1587 79),(R u121 Z3150 121),(R Z4076 u60 60)⟩,⟨Z971,(R u37 Z1909 37),Z3437,Z971⟩⟩,⟨⟨Z176,Z1235,(R u79 Z2415 79),Z3854⟩,⟨Z541,Z1442,Z2824,(R Z4012 u60 60)⟩,⟨(R u79 Z810 79),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z3236 u59 59) u64 64),Z4112⟩,⟨(R Z1037 u116 116),(R u101 Z1997 101),Z3521,(R Z1037 u116 116)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R u85 Z1105 85),(R u57 Z2076 57),Z3615⟩,⟨Z287,Z1319,(R Z2486 u108 108),(R Z3915 u60 60)⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1533,(R u120 (R Z2908 u116 116) 120),Z4036⟩,⟨Z897,Z1782,Z3309,Z4148⟩⟩,⟨⟨(R u1 Z100 1),(R u85 Z1166 85),(R u110 (R u101 Z2304 101) 110),Z3690⟩,⟨Z403,Z1375,(R (R Z2641 u116 116) u123 123),(R Z3937 u60 60)⟩,⟨(R u79 Z656 79),Z1558,(R (R (R Z3104 u108 108) u116 116) u122 122),Z4060⟩,⟨Z934,(R u52 Z1824 52),Z3351,Z934⟩⟩,⟨⟨Z152,(R u120 Z1217 120),Z2385,Z3784⟩,⟨(R Z481 u42 42),Z1430,Z2753,Z3983⟩,⟨(R u79 Z761 79),Z1592,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4083⟩,⟨Z982,(R u37 Z1959 37),Z3452,Z982⟩⟩,⟨⟨Z180,(R u57 Z1248 57),Z2420,Z3873⟩,⟨(R u79 Z545 79),(R u21 Z1461 21),(R u120 Z2838 120),Z4016⟩,⟨Z814,Z1654,(R Z3260 u123 123),Z4126⟩,⟨(R Z1041 u116 116),Z2009,Z3545,(R Z1041 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1109 85),(R (R Z2193 u44 44) u59 59),Z3619⟩,⟨Z332,(R (R Z1339 u74 74) u122 122),(R Z2537 u97 97),Z3922⟩,⟨(R Z612 u74 74),Z1540,(R u57 Z2925 57),Z4042⟩,⟨Z906,Z1797,Z3319,Z4153⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1171 85),(R u101 Z2317 101),Z3724⟩,⟨(R u1 Z408 1),(R Z1391 u123 123),(R Z2646 u123 123),Z3943⟩,⟨Z671,Z1571,(R u57 Z3112 57),Z4065⟩,⟨Z945,(R u98 Z1848 98),Z3395,Z945⟩⟩,⟨⟨Z159,(R u120 Z1221 120),Z2394,Z3820⟩,⟨Z520,Z1434,(R Z2776 u56 56),Z3987⟩,⟨(R u79 Z774 79),(R u79 Z1598 79),(R u110 Z3187 110),Z4099⟩,⟨Z990,(R u37 Z1970 37),Z3488,Z990⟩⟩,⟨⟨Z184,(R u121 Z1271 121),(R u79 Z2426 79),Z3878⟩,⟨(R u79 Z550 79),(R u85 Z1481 85),(R u120 Z2842 120),Z4020⟩,⟨Z822,Z1658,(R u120 Z3292 120),Z4132⟩,⟨(R u85 Z1064 85),Z2022,Z3566,(R u85 Z1064 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1076,(R u120 Z2043 120),Z3575⟩,⟨Z191,Z1288,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3883⟩,⟨(R u79 Z557 79),(R u85 Z1490 85),(R u120 Z2887 120),Z4027⟩,⟨(R u21 (R u1 Z847 1) 21),(R u106 (R u98 Z1753 98) 106),(R u120 Z3301 120),Z4139⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1131 21),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3661⟩,⟨(R Z349 u69 69),(R (R Z1363 u28 28) u59 59),(R (R Z2589 u116 116) u122 122),Z3928⟩,⟨(R (R Z617 u74 74) u108 108),Z1548,(R u121 Z2941 121),Z4050⟩,⟨Z924,Z1808,Z3327,Z4160⟩⟩,⟨⟨(R u65 Z129 65),Z1193,(R u110 Z2365 110),Z3759⟩,⟨Z460,Z1423,(R u37 (R u21 Z2710 21) 37),Z3952⟩,⟨(R u110 Z706 110),Z1584,(R u121 Z3138 121),Z4072⟩,⟨Z968,(R u101 Z1896 101),Z3432,Z968⟩⟩,⟨⟨Z173,(R u120 Z1227 120),(R u79 Z2412 79),Z3833⟩,⟨(R Z534 u15 15),Z1439,(R Z2804 u102 102),Z4002⟩,⟨(R u79 Z806 79),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z3232 u59 59) u64 64),Z4107⟩,⟨Z1020,(R u101 Z1988 101),Z3505,Z1020⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1083 21),(R u120 Z2054 120),Z3596⟩,⟨(R Z272 u5 5),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3902⟩,⟨(R (R Z587 u16 16) u44 44),Z1529,(R u120 Z2905 120),Z4033⟩,⟨(R u85 (R u65 Z875 65) 85),Z1770,(R u120 Z3305 120),(R Z4145 u60 60)⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1144 21),Z2276,Z3670⟩,⟨Z400,(R Z1367 u59 59),Z2632,Z3933⟩,⟨(R u79 Z647 79),Z1553,(R (R (R Z3100 u116 116) u122 122) u123 123),Z4056⟩,⟨Z930,(R Z1813 u97 97),Z3337,Z4167⟩⟩,⟨⟨Z146,Z1213,(R u110 (R Z2379 u102 102) 110),Z3764⟩,⟨Z471,Z1427,(R u101 (R u85 Z2742 85) 101),Z3959⟩,⟨(R u79 Z757 79),Z1588,Z3155,Z4077⟩,⟨Z972,(R u37 Z1915 37),Z3439,Z972⟩⟩,⟨⟨Z177,(R u57 Z1239 57),Z2416,Z3861⟩,⟨Z542,Z1444,(R Z2829 u56 56),Z4013⟩,⟨(R u79 Z811 79),Z1643,Z3241,Z4113⟩,⟨(R Z1038 u116 116),(R u101 Z1998 101),Z3522,(R Z1038 u116 116)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1106 85),(R u57 Z2080 57),Z3616⟩,⟨(R (R Z298 u69 69) u102 102),(R Z1336 u122 122),Z2488,Z3916⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1537,(R u120 (R Z2910 u116 116) 120),Z4038⟩,⟨Z898,Z1785,(R u120 Z3310 120),Z4149⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1167 85),(R u110 (R u101 Z2310 101) 110),Z3716⟩,⟨Z404,Z1384,(R (R Z2642 u116 116) u123 123),Z3938⟩,⟨(R u79 Z657 79),Z1560,Z3105,(R Z4062 u60 60)⟩,⟨Z936,(R u52 Z1828 52),Z3352,Z936⟩⟩,⟨⟨Z155,(R u120 Z1218 120),Z2387,Z3789⟩,⟨Z512,Z1431,Z2770,Z3984⟩,⟨(R u79 Z771 79),(R u79 Z1595 79),(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64),Z4085⟩,⟨Z983,(R u37 Z1960 37),Z3454,Z983⟩⟩,⟨⟨Z181,(R u57 Z1251 57),(R u79 Z2421 79),Z3874⟩,⟨Z546,(R u21 Z1467 21),(R u120 Z2839 120),Z4017⟩,⟨Z817,Z1655,(R Z3262 u123 123),Z4128⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2011,Z3546,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1110 85),(R (R Z2194 u44 44) u59 59),Z3620⟩,⟨(R u79 Z334 79),(R (R Z1340 u74 74) u122 122),Z2541,Z3923⟩,⟨(R (R Z613 u74 74) u108 108),Z1541,(R u57 Z2926 57),Z4045⟩,⟨Z920,Z1798,Z3321,(R Z4156 u60 60)⟩⟩,⟨⟨(R u65 Z118 65),Z1180,(R u101 Z2322 101),Z3739⟩,⟨(R u1 Z417 1),(R Z1392 u123 123),(R u52 Z2650 52),Z3945⟩,⟨(R (R (R Z694 u16 16) u30 30) u46 46),(R Z1579 u15 15),(R u57 Z3117 57),Z4067⟩,⟨Z954,(R u98 Z1857 98),Z3412,Z954⟩⟩,⟨⟨Z160,(R u120 Z1223 120),Z2399,Z3821⟩,⟨Z521,Z1435,(R u120 Z2790 120),Z3988⟩,⟨(R u79 Z775 79),(R u79 Z1599 79),(R u110 Z3200 110),Z4101⟩,⟨(R u52 Z996 52),(R u37 Z1972 37),Z3491,(R u52 Z996 52)⟩⟩,⟨⟨Z185,(R u121 Z1274 121),(R u79 Z2427 79),Z3879⟩,⟨(R u79 Z551 79),(R u85 Z1482 85),Z2849,Z4022⟩,⟨Z823,(R u37 (R u1 Z1672 1) 37),(R u120 Z3295 120),Z4133⟩,⟨(R u85 Z1066 85),Z2024,Z3569,(R u85 Z1066 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1077 21),Z2044,Z3577⟩,⟨Z247,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3885⟩,⟨Z558,(R u85 Z1493 85),(R u120 Z2893 120),Z4029⟩,⟨(R u85 (R u65 Z862 65) 85),(R u106 (R u98 Z1758 98) 106),Z3302,Z4140⟩⟩,⟨⟨(R u98 (R u65 Z68 65) 98),(R u21 Z1133 21),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3663⟩,⟨Z372,(R (R Z1364 u28 28) u59 59),Z2594,Z3930⟩,⟨Z618,Z1549,(R u121 Z2943 121),Z4051⟩,⟨Z925,Z1809,Z3328,Z4161⟩⟩,⟨⟨(R u65 Z130 65),Z1196,(R u110 (R u106 Z2367 106) 110),Z3760⟩,⟨Z462,Z1424,(R u37 (R u21 Z2716 21) 37),Z3954⟩,⟨(R u79 Z753 79),(R u79 Z1585 79),(R u121 Z3143 121),Z4073⟩,⟨Z969,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),Z3433,Z969⟩⟩,⟨⟨Z174,(R u120 Z1228 120),Z2413,Z3835⟩,⟨(R Z538 u15 15),Z1440,Z2806,Z4008⟩,⟨(R u79 Z808 79),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R Z3233 u59 59) u64 64),Z4109⟩,⟨Z1023,(R u101 Z1995 101),Z3517,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1103 85),(R u120 Z2056 120),Z3610⟩,⟨Z284,Z1315,(R u110 Z2465 110),Z3908⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1530,(R u120 (R Z2906 u116 116) 120),Z4034⟩,⟨Z883,Z1773,(R u120 Z3307 120),Z4146⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1156 85),(R u37 Z2296 37),Z3672⟩,⟨Z401,Z1369,Z2636,Z3934⟩,⟨(R u79 Z648 79),Z1554,(R (R (R Z3101 u108 108) u122 122) u123 123),Z4057⟩,⟨Z932,(R Z1814 u97 97),Z3339,Z932⟩⟩,⟨⟨Z149,(R u120 Z1215 120),Z2382,Z3776⟩,⟨Z473,Z1428,(R u101 (R u85 Z2745 85) 101),Z3960⟩,⟨(R u79 Z758 79),(R u79 Z1589 79),Z3158,Z4078⟩,⟨Z979,(R (R Z1931 u34 34) u46 46),Z3446,Z979⟩⟩,⟨⟨Z178,(R u57 Z1242 57),(R u79 Z2417 79),Z3866⟩,⟨(R u79 Z543 79),Z1445,(R Z2830 u56 56),Z4014⟩,⟨(R u79 Z812 79),Z1645,(R Z3258 u123 123),Z4124⟩,⟨(R Z1039 u116 116),(R u101 Z1999 101),Z3524,(R Z1039 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u85 Z1107 85),Z2170,Z3617⟩,⟨Z300,(R (R Z1337 u74 74) u122 122),(R u57 Z2490 57),Z3917⟩,⟨Z599,Z1538,(R u120 (R Z2911 u116 116) 120),Z4040⟩,⟨Z901,Z1788,Z3317,(R Z4151 u60 60)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1168 85),(R u110 (R u101 Z2311 101) 110),Z3719⟩,⟨Z405,(R Z1389 u123 123),(R (R Z2644 u116 116) u123 123),Z3939⟩,⟨(R u79 Z660 79),Z1562,(R u57 Z3106 57),Z4063⟩,⟨Z941,(R u52 Z1837 52),Z3372,Z941⟩⟩,⟨⟨Z156,Z1219,Z2388,Z3810⟩,⟨Z515,Z1432,Z2771,Z3985⟩,⟨(R u79 Z772 79),(R u79 Z1596 79),(R (R (R Z3182 u30 30) u46 46) u64 64),Z4089⟩,⟨Z988,(R u37 Z1961 37),Z3456,Z988⟩⟩,⟨⟨Z182,(R u121 Z1265 121),(R u79 Z2424 79),Z3875⟩,⟨Z547,(R Z1470 u30 30),(R u120 Z2840 120),Z4018⟩,⟨Z819,Z1656,(R Z3263 u123 123),(R Z4130 u60 60)⟩,⟨(R u85 Z1060 85),Z2016,Z3563,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1111 85),(R (R Z2195 u44 44) u59 59),Z3645⟩,⟨(R u79 Z335 79),Z1341,(R (R Z2566 u34 34) u58 58),Z3924⟩,⟨(R (R Z614 u74 74) u108 108),Z1542,(R u57 Z2928 57),(R Z4047 u60 60)⟩,⟨Z921,Z1799,Z3322,(R Z4157 u60 60)⟩⟩,⟨⟨(R u65 Z126 65),Z1182,(R u110 (R u106 Z2356 106) 110),Z3752⟩,⟨(R u65 Z446 65),(R Z1393 u123 123),(R u52 Z2651 52),Z3946⟩,⟨(R (R (R Z695 u16 16) u30 30) u46 46),Z1580,(R u57 Z3118 57),Z4069⟩,⟨Z956,(R (R Z1869 u108 108) u116 116),Z3415,Z956⟩⟩,⟨⟨Z161,(R u120 Z1224 120),(R Z2408 u15 15),Z3823⟩,⟨Z522,Z1436,(R u120 Z2792 120),Z3994⟩,⟨(R u79 Z776 79),Z1601,(R u110 Z3204 110),Z4104⟩,⟨(R u52 Z1002 52),(R u101 Z1985 101),Z3495,(R u52 Z1002 52)⟩⟩,⟨⟨Z186,(R u121 Z1277 121),(R u79 Z2428 79),Z3880⟩,⟨Z554,(R u85 Z1484 85),Z2850,Z4024⟩,⟨Z829,(R u37 (R u1 Z1677 1) 37),Z3297,Z4134⟩,⟨(R u85 Z1068 85),Z2026,Z3570,(R u85 Z1068 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1079 21),(R u120 Z2045 120),Z3578⟩,⟨Z262,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z2459 u16 16) u46 46) u64 64),Z3886⟩,⟨Z565,Z1496,(R u120 Z2894 120),(R Z4031 u60 60)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R u98 (R Z1761 u97 97) 98) u102 102),Z3303,Z4141⟩⟩,⟨⟨(R u98 (R u65 Z71 65) 98),(R u21 Z1140 21),(R (R Z2221 u108 108) u123 123),Z3665⟩,⟨(R Z374 u16 16),(R (R Z1365 u28 28) u59 59),Z2613,Z3931⟩,⟨(R (R Z644 u5 5) u15 15),Z1550,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123),Z4053⟩,⟨Z927,Z1810,Z3331,(R Z4165 u60 60)⟩⟩,⟨⟨Z139,Z1199,(R u110 (R u106 Z2368 106) 110),Z3762⟩,⟨Z465,Z1425,(R u37 (R u21 Z2720 21) 37),Z3956⟩,⟨(R u79 Z755 79),Z1586,(R u121 Z3144 121),Z4074⟩,⟨Z970,(R u37 Z1908 37),Z3434,Z970⟩⟩,⟨⟨Z175,Z1229,Z2414,Z3840⟩,⟨(R u79 Z539 79),Z1441,Z2823,(R Z4011 u60 60)⟩,⟨(R u79 Z809 79),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z3234 u59 59) u64 64),(R Z4111 u60 60)⟩,⟨Z1036,(R u101 Z1996 101),Z3519,Z1036⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1104 85),(R u120 Z2057 120),Z3614⟩,⟨Z285,Z1316,(R u110 Z2475 110),Z3909⟩,⟨(R (R Z589 u28 28) u44 44),Z1532,(R u120 (R Z2907 u116 116) 120),Z4035⟩,⟨Z894,Z1774,(R u120 Z3308 120),Z4147⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1157 85),(R Z2299 u46 46),Z3689⟩,⟨Z402,Z1372,Z2639,Z3935⟩,⟨Z651,Z1557,(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123),Z4058⟩,⟨Z933,Z1818,Z3341,Z933⟩⟩,⟨⟨Z150,Z1216,Z2383,Z3778⟩,⟨Z476,Z1429,(R u101 (R u85 Z2746 85) 101),Z3982⟩,⟨(R u79 Z759 79),(R u79 Z1591 79),(R (R (R Z3179 u46 46) u58 58) u64 64),Z4079⟩,⟨Z980,Z1958,Z3447,Z980⟩⟩,⟨⟨Z179,(R u57 Z1245 57),(R u79 Z2418 79),Z3868⟩,⟨(R u79 Z544 79),Z1446,(R u120 Z2837 120),Z4015⟩,⟨(R u79 Z813 79),Z1653,(R Z3259 u123 123),Z4125⟩,⟨(R Z1040 u116 116),(R u101 Z2000 101),Z3525,(R Z1040 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1108 85),(R (R Z2191 u44 44) u59 59),Z3618⟩,⟨(R u79 Z331 79),(R (R Z1338 u74 74) u122 122),(R u121 Z2516 121),Z3918⟩,⟨Z608,Z1539,(R u57 Z2924 57),Z4041⟩,⟨Z903,Z1796,Z3318,Z4152⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1170 85),(R u101 Z2316 101),Z3722⟩,⟨Z406,(R Z1390 u123 123),(R (R Z2645 u116 116) u123 123),Z3942⟩,⟨(R Z669 u69 69),Z1566,(R u57 Z3111 57),Z4064⟩,⟨Z944,(R u98 Z1845 98),Z3378,Z944⟩⟩,⟨⟨Z158,Z1220,Z2390,Z3816⟩,⟨Z516,Z1433,Z2773,Z3986⟩,⟨(R u79 Z773 79),Z1597,(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64),(R Z4097 u60 60)⟩,⟨Z989,(R u37 Z1969 37),Z3458,Z989⟩⟩,⟨⟨Z183,(R u121 Z1268 121),Z2425,Z3876⟩,⟨Z548,(R u85 Z1475 85),(R u120 Z2841 120),Z4019⟩,⟨Z821,Z1657,Z3291,Z4131⟩,⟨(R u85 Z1062 85),Z2020,Z3564,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1128,(R Z2196 u59 59),Z3649⟩,⟨(R u79 Z343 79),Z1358,(R u98 Z2577 98),Z3925⟩,⟨(R (R Z615 u74 74) u108 108),Z1543,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4048⟩,⟨Z922,Z1800,Z3323,Z4158⟩⟩,⟨⟨(R u65 Z127 65),Z1187,(R u110 (R u106 Z2361 106) 110),Z3756⟩,⟨(R u65 Z449 65),Z1421,(R u52 Z2657 52),Z3949⟩,⟨(R (R (R Z697 u16 16) u30 30) u46 46),(R u79 Z1582 79),(R u121 Z3132 121),Z4070⟩,⟨Z959,(R u37 (R Z1888 u5 5) 37),Z3418,Z959⟩⟩,⟨⟨Z164,Z1225,Z2409,Z3825⟩,⟨Z528,Z1437,(R u120 Z2794 120),Z3998⟩,⟨(R u79 Z804 79),Z1606,(R Z3206 u122 122),Z4105⟩,⟨(R u52 Z1008 52),(R u101 Z1986 101),Z3500,(R u52 Z1008 52)⟩⟩,⟨⟨Z187,(R u121 Z1280 121),Z2429,Z3881⟩,⟨(R u79 Z555 79),(R u85 Z1487 85),Z2851,Z4025⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1678 1) 37),(R u120 Z3298 120),Z4136⟩,⟨(R u85 Z1069 85),Z2029,Z3572,(R u85 Z1069 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
