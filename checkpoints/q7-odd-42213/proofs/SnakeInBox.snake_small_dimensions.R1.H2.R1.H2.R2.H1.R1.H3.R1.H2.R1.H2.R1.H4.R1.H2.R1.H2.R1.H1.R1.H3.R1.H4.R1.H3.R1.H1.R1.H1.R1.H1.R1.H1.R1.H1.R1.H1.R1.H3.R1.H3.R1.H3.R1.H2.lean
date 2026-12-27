import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2735972 : Store4 := (node (node (node (node (node (lf 155653) (lf 15638077577) (lf 3178821) (lf 155653)) (node (lf 46732801122323) (lf 6376087635) (lf 3416479) (lf 46732801122323)) (node (lf 88521223381137) (lf 1062977070777794724) (lf 12080930868) (lf 88521223381137)) (node (lf 3288702993) (lf 3162371) (lf 125359358771296) (lf 3288702993))) (node (node (lf 4630814725) (lf 6241755205) (lf 3391829) (lf 4630814725)) (node (lf 117108525670547) (lf 51132995575837) (lf 13087408144) (lf 117108525670547)) (node (lf 55528894275589) (lf 7315693613) (lf 13087604776) (lf 55528894275589)) (node (lf 101167217803412) (lf 3227913) (lf 1032294) (lf 101167217803412))) (node (node (lf 1122313) (lf 6510223439) (lf 3408225) (lf 1122313)) (node (lf 17044108140551) (lf 53332690034775) (lf 10201423896) (lf 17044108140551)) (node (lf 1333091880732508196) (lf 202317387923504) (lf 14228676692) (lf 1333091880732508196)) (node (lf 8523341871) (lf 3178789) (lf 8523341871) (lf 8523341871))) (node (node (lf 24740957921293) (lf 1531274456545771540) (lf 3457393) (lf 24740957921293)) (node (lf 828746454143238280) (lf 193520556818524) (lf 1335326) (lf 828746454143238280)) (node (lf 4228259887) (lf 8523833435) (lf 14227783764) (lf 4228259887)) (node (lf 1630403) (lf 3326259) (lf 1630403) (lf 1630403)))) (node (node (node (lf 1335429) (lf 127556637982856) (lf 3211591) (lf 1335429)) (node (lf 29138736029701) (lf 68725987057755) (lf 3359103) (lf 29138736029701)) (node (lf 303139) (lf 1612345298024710182) (lf 15033720928) (lf 303139)) (node (lf 401425) (lf 3252619) (lf 15033368672) (lf 401425))) (node (node (lf 1006706695) (lf 15906611405) (lf 3408215) (lf 1006706695)) (node (lf 117108525703317) (lf 105181121531399715726917660) (lf 9664708624) (lf 117108525703317)) (node (lf 99517145063557) (lf 110016824868412175078228012) (lf 11275124776) (lf 99517145063557)) (node (lf 12416524441) (lf 3211543) (lf 1032299) (lf 12416524441))) (node (node (lf 9740061023700435124228) (lf 12396644407632502292496) (lf 3539297) (lf 9740061023700435124228)) (node (lf 47830836371463) (lf 53332690001951) (lf 10469228572) (lf 47830836371463)) (node (lf 6789194545579406164104) (lf 811091) (lf 15033983072) (lf 6789194545579406164104)) (node (lf 21475344432) (lf 3211559) (lf 21475344432) (lf 21475344432))) (node (node (lf 114910844690577) (lf 14765695172) (lf 3252619) (lf 114910844690577)) (node (lf 32437673631771) (lf 141302345474209) (lf 1597470) (lf 32437673631771)) (node (lf 7449468967) (lf 208915598884972) (lf 14227955796) (lf 7449468967)) (node (lf 11953868503918561476612) (lf 3522869) (lf 11953868503918561476612) (lf 11953868503918561476612)))) (node (node (node (lf 1335443) (lf 1695949) (lf 3162443) (lf 1335443)) (node (lf 46731190509573) (lf 68725718605853) (lf 3473791) (lf 46731190509573)) (node (lf 1351843) (lf 893035) (lf 1335403) (lf 1351843)) (node (lf 1482805) (lf 3350935) (lf 15301697636) (lf 1482805))) (node (node (lf 1543626759) (lf 7449747535) (lf 3539287) (lf 1543626759)) (node (lf 99516339626117) (lf 123709890928845) (lf 92369177608216) (lf 99516339626117)) (node (lf 1368103) (lf 7449927759) (lf 12080144436) (lf 1368103)) (node (lf 139100906021045) (lf 3375385) (lf 16912466044) (lf 139100906021045))) (node (node (lf 11342520455) (lf 15101206673) (lf 3359079) (lf 11342520455)) (node (lf 1253401) (lf 52232909938719) (lf 13087506460) (lf 1253401)) (node (lf 1053944579064430754) (lf 3080313) (lf 876611) (lf 1053944579064430754)) (node (lf 21475344432) (lf 3457321) (lf 21475344432) (lf 21475344432))) (node (node (lf 3422740499) (lf 52232641372183) (lf 3449251) (lf 3422740499)) (node (lf 51129237069845) (lf 59930162520133) (lf 15301640222) (lf 51129237069845)) (node (lf 1450033) (lf 140754468700348) (lf 15033172054) (lf 1450033)) (node (lf 14295801989) (lf 3350935) (lf 14295801989) (lf 14295801989)))) (node (node (node (lf 2483101701) (lf 1794243) (lf 3293515) (lf 2483101701)) (node (lf 83418980840616371454885892) (lf 68725987057741) (lf 85771570872336) (lf 83418980840616371454885892)) (node (lf 29139809902597) (lf 1941739) (lf 1032227) (lf 29139809902597)) (node (lf 169328347742228) (lf 3547567) (lf 15301853284) (lf 169328347742228))) (node (node (lf 10134560903) (lf 7449862223) (lf 3342685) (lf 10134560903)) (node (lf 6641530511650192507012) (lf 121510330736797) (lf 10201251864) (lf 6641530511650192507012)) (node (lf 11745435815) (lf 7315529777) (lf 12080431156) (lf 11745435815)) (node (lf 1564735) (lf 3326235) (lf 1564735) (lf 1564735))) (node (node (lf 92919001391241) (lf 5839151123) (lf 3506535) (lf 92919001391241)) (node (lf 153933305790472) (lf 69825364418591) (lf 10469818396) (lf 153933305790472)) (node (lf 12684992677) (lf 3080313) (lf 16912449603) (lf 12684992677)) (node (lf 581699) (lf 3244331) (lf 581699) (lf 581699))) (node (node (lf 15944596496403) (lf 1540282755446259734) (lf 3187075) (lf 15944596496403)) (node (lf 52231030431767) (lf 1603336999258325028) (lf 983070) (lf 52231030431767)) (node (lf 3288719377) (lf 1720444884832075838) (lf 1925206) (lf 3288719377)) (node (lf 12027736546106338197510) (lf 3473729) (lf 12027736546106338197510) (lf 12027736546106338197510))))) (node (node (node (node (lf 548871) (lf 127557309087940) (lf 3227973) (lf 548871)) (node (lf 15944596496389) (lf 8255168603) (lf 3441021) (lf 15944596496389)) (node (lf 123705863938201) (lf 61029808365639) (lf 1335363) (lf 123705863938201)) (node (lf 3288670225) (lf 3187075) (lf 15033221216) (lf 3288670225))) (node (node (lf 10000343173) (lf 7315497029) (lf 3424597) (lf 10000343173)) (node (lf 117110136283283) (lf 68725718556701) (lf 125353990062096) (lf 117110136283283)) (node (lf 88253503491431971867082756) (lf 8389501005) (lf 11274993704) (lf 88253503491431971867082756)) (node (lf 104465954029718) (lf 3457297) (lf 983147) (lf 104465954029718))) (node (node (lf 22541666164743) (lf 6510223437) (lf 3473761) (lf 22541666164743)) (node (lf 47830836387863) (lf 69825498701915) (lf 10201530392) (lf 47830836387863)) (node (lf 1333088032240467976) (lf 1007715) (lf 704579) (lf 1333088032240467976)) (node (lf 8523341855) (lf 3227941) (lf 8523341855) (lf 8523341855))) (node (node (lf 42333143965709) (lf 1531270608053633044) (lf 3482023) (lf 42333143965709)) (node (lf 828750302635278472) (lf 1585320401457348688) (lf 11274616862) (lf 828750302635278472)) (node (lf 7449485359) (lf 8523833403) (lf 123159530176596) (lf 7449485359)) (node (lf 1613893) (lf 3391797) (lf 1613893) (lf 1613893)))) (node (node (node (lf 1597573) (lf 127557309071496) (lf 3227975) (lf 1597573)) (node (lf 46730922074117) (lf 53332555816989) (lf 3383707) (lf 46730922074117)) (node (lf 319523) (lf 1612349146650951718) (lf 15302156388) (lf 319523)) (node (lf 3959857203) (lf 3260675) (lf 138553498501216) (lf 3959857203))) (node (node (lf 1543577607) (lf 1695823) (lf 3424599) (lf 1543577607)) (node (lf 99516071190661) (lf 105181121517887267174711324) (lf 85772107743256) (lf 99516071190661)) (node (lf 125906229469349) (lf 1067481769849749676) (lf 11275165736) (lf 125906229469349)) (node (lf 101716973658265) (lf 3227927) (lf 1925246) (lf 101716973658265))) (node (node (lf 9731907719) (lf 15101206735) (lf 3375461) (lf 9731907719)) (node (lf 10256524826167014998022) (lf 69825498701903) (lf 10940022812) (lf 10256524826167014998022)) (node (lf 8560118005452542083208) (lf 811059) (lf 15302418532) (lf 8560118005452542083208)) (node (lf 21475344432) (lf 3227943) (lf 21475344432) (lf 21475344432))) (node (node (lf 1204243) (lf 14765695124) (lf 3375481) (lf 1204243)) (node (lf 50029859676187) (lf 1013431976714698912) (lf 14227767326) (lf 50029859676187)) (node (lf 7449600047) (lf 208915598884956) (lf 14228062292) (lf 7449600047)) (node (lf 11953940561512599404548) (lf 3211583) (lf 11953940561512599404548) (lf 11953940561512599404548)))) (node (node (node (lf 1597587) (lf 1679555) (lf 3195211) (lf 1597587)) (node (lf 46732801187861) (lf 53332555767885) (lf 3506559) (lf 46732801187861)) (node (lf 1368227) (lf 909419) (lf 983075) (lf 1368227)) (node (lf 169328347856932) (lf 3416479) (lf 15772450916) (lf 169328347856932))) (node (node (lf 2617434119) (lf 6375989319) (lf 3178845) (lf 2617434119)) (node (lf 117108525670533) (lf 139103322218709) (lf 98966247473176) (lf 117108525670533)) (node (lf 56628003282983) (lf 7449927727) (lf 13087703092) (lf 56628003282983)) (node (lf 139100905971885) (lf 3424537) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 9731907717) (lf 1008921229322190992) (lf 3408231) (lf 9731907717)) (node (lf 1261021641035644936) (lf 69825364451359) (lf 116558702215196) (lf 1261021641035644936)) (node (lf 3288703013) (lf 3080313) (lf 1597547) (lf 3288703013)) (node (lf 2621488) (lf 3522857) (lf 2621488) (lf 2621488))) (node (node (lf 10134659219) (lf 1540282755446358086) (lf 3473785) (lf 10134659219)) (node (lf 51129237020685) (lf 59930162274341) (lf 835614) (lf 51129237020685)) (node (lf 3288719401) (lf 139104060407996) (lf 15301640278) (lf 3288719401)) (node (lf 1630279) (lf 3375425) (lf 1630279) (lf 1630279)))) (node (node (node (lf 4630585349) (lf 1053962173398220994) (lf 3342667) (lf 4630585349)) (node (lf 99516071190675) (lf 53332555702301) (lf 9663922192) (lf 99516071190675)) (node (lf 55528894308389) (lf 1941613) (lf 1335422) (lf 55528894308389)) (node (lf 103915996881045) (lf 3383707) (lf 876646) (lf 103915996881045))) (node (node (lf 13355901063) (lf 7449731087) (lf 3211615) (lf 13355901063)) (node (lf 1237015) (lf 139103053717661) (lf 123155503644696) (lf 1237015)) (node (lf 11342766215) (lf 202317522370640) (lf 12080578612) (lf 11342766215)) (node (lf 4228341791) (lf 3522845) (lf 4228341791) (lf 4228341791))) (node (node (lf 10268844169) (lf 1744981) (lf 3309933) (lf 10268844169)) (node (lf 153933305774088) (lf 69825364353055) (lf 10469965852) (lf 153933305774088)) (node (lf 15906218149) (lf 8523849851) (lf 16913031292) (lf 15906218149)) (node (lf 680003) (lf 3260715) (lf 680003) (lf 680003))) (node (node (lf 29138736029715) (lf 6376104027) (lf 3219847) (lf 29138736029715)) (node (lf 10551960982613777399830) (lf 129757943210180) (lf 16912449566) (lf 10551960982613777399830)) (node (lf 3288703017) (lf 1720444884831944766) (lf 983126) (lf 3288703017)) (node (lf 13893165191) (lf 3506497) (lf 13893165191) (lf 13893165191))))) (node (node (node (node (lf 9518817198302440767492) (lf 114362498449544) (lf 3293509) (lf 9518817198302440767492)) (node (lf 29139004497941) (lf 1810525) (lf 3506557) (lf 29139004497941)) (node (lf 123705863905425) (lf 1612349146651181126) (lf 14228414548) (lf 123705863905425)) (node (lf 401449) (lf 3195139) (lf 15033262176) (lf 401449))) (node (node (lf 11074084997) (lf 7315628109) (lf 3490133) (lf 11074084997)) (node (lf 86321931657349) (lf 68725718491165) (lf 9664659472) (lf 86321931657349)) (node (lf 88255274378863047984037892) (lf 8389500973) (lf 123156577386536) (lf 88255274378863047984037892)) (node (lf 12416622761) (lf 3178773) (lf 1925240) (lf 12416622761))) (node (node (lf 22541666164741) (lf 53331750395921) (lf 3490145) (lf 22541666164741)) (node (lf 47830433718279) (lf 53332690001999) (lf 138548666662936) (lf 47830433718279)) (node (lf 1333091880732508168) (lf 1007699) (lf 1597526) (lf 1333091880732508168)) (node (lf 69823216705567) (lf 3309861) (lf 69823216705567) (lf 69823216705567))) (node (node (lf 113261375783055) (lf 12544200348022960848916) (lf 3359091) (lf 113261375783055)) (node (lf 828750302635262088) (lf 193520556818512) (lf 12080021534) (lf 828750302635262088)) (node (lf 4228243495) (lf 2072701) (lf 125358553464916) (lf 4228243495)) (node (lf 55531042086981) (lf 3424565) (lf 55531042086981) (lf 55531042086981)))) (node (node (node (lf 1335431) (lf 745551) (lf 3293511) (lf 1335431)) (node (lf 46732801155093) (lf 68725718605909) (lf 3408255) (lf 46732801155093)) (node (lf 417827) (lf 15638241449) (lf 835619) (lf 417827)) (node (lf 3557187603) (lf 3293443) (lf 15033417824) (lf 3557187603))) (node (node (lf 2617319431) (lf 5436465223) (lf 3473751) (lf 2617319431)) (node (lf 117108257235077) (lf 123709890978005) (lf 10200793112) (lf 117108257235077)) (node (lf 125906229436549) (lf 1135037413930401964) (lf 11275272232) (lf 125906229436549)) (node (lf 4228341811) (lf 3277079) (lf 16912449656) (lf 4228341811))) (node (node (lf 92919001325703) (lf 14027448465) (lf 3391845) (lf 92919001325703)) (node (lf 10268893331) (lf 69825498701855) (lf 92369446043676) (lf 10268893331)) (node (lf 8560118009301034123400) (lf 679987) (lf 835651) (lf 8560118009301034123400)) (node (lf 2621502) (lf 3309863) (lf 2621502) (lf 2621502))) (node (node (lf 1543675923) (lf 14295793812) (lf 3408249) (lf 1543675923)) (node (lf 10404369013426366930962) (lf 6913040483) (lf 704542) (lf 10404369013426366930962)) (node (lf 12819243183) (lf 208915598770268) (lf 138552693194836) (lf 12819243183)) (node (lf 14295867589) (lf 3277119) (lf 14295867589) (lf 14295867589)))) (node (node (node (lf 873787397950718084) (lf 1695939) (lf 3244363) (lf 873787397950718084)) (node (lf 46732801122309) (lf 68725987057749) (lf 3539327) (lf 46732801122309)) (node (lf 1351717) (lf 876643) (lf 1335416) (lf 1351717)) (node (lf 169328347856916) (lf 3449251) (lf 15301804132) (lf 169328347856916))) (node (node (lf 4764917767) (lf 7449731143) (lf 3277149) (lf 4764917767)) (node (lf 117110136348821) (lf 123709890928797) (lf 13087473688) (lf 117110136348821)) (node (lf 56627600613383) (lf 7449976881) (lf 116560312827956) (lf 56627600613383)) (node (lf 139100905971869) (lf 3490073) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 92919001325701) (lf 5839167571) (lf 3424615) (lf 92919001325701)) (node (lf 153933305790484) (lf 69825364418639) (lf 10469687324) (lf 153933305790484)) (node (lf 7315267629) (lf 3080313) (lf 983107) (lf 7315267629)) (node (lf 1597507) (lf 3162411) (lf 1597507) (lf 1597507))) (node (node (lf 84672462880915) (lf 1540282755446358038) (lf 3506553) (lf 84672462880915)) (node (lf 1279072873654468628) (lf 1603340847750594628) (lf 876574) (lf 1279072873654468628)) (node (lf 3288719401) (lf 69826438225983) (lf 835670) (lf 3288719401)) (node (lf 56630687948871) (lf 3408193) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 2483200005) (lf 6241787981) (lf 3211601) (lf 2483200005)) (node (lf 117108257235091) (lf 68725987057693) (lf 10939924496) (lf 117108257235091)) (node (lf 55528088969221) (lf 8389501029) (lf 98967321215016) (lf 55528088969221)) (node (lf 103366442524836) (lf 3178761) (lf 983142) (lf 103366442524836))) (node (node (lf 13356032135) (lf 14027448519) (lf 3318163) (lf 13356032135)) (node (lf 17044108140563) (lf 9298167940976811278492) (lf 125354526933016) (lf 17044108140563)) (node (lf 1384489) (lf 202317522370608) (lf 12080627764) (lf 1384489)) (node (lf 8523341883) (lf 3359007) (lf 8523341883) (lf 8523341883))) (node (node (lf 11342585993) (lf 51132995510293) (lf 3285391) (lf 11342585993)) (node (lf 720660063086346376) (lf 105785658228184424664121374) (lf 138548935098396) (lf 720660063086346376)) (node (lf 1433647) (lf 8389615707) (lf 1032259) (lf 1433647)) (node (lf 811075) (lf 3309867) (lf 811075) (lf 811075))) (node (node (lf 46730922074131) (lf 8255152219) (lf 3375485) (lf 46730922074131)) (node (lf 10551960982613777399822) (lf 127558718357668) (lf 1032222) (lf 10551960982613777399822)) (node (lf 3288702993) (lf 1720444884026638398) (lf 16912449622) (lf 3288702993)) (node (lf 113263053914246) (lf 3522881) (lf 113263053914246) (lf 113263053914246))))) (node (node (node (node (lf 1106053) (lf 1044949476048404616) (lf 3342661) (lf 1106053)) (node (lf 46731190542357) (lf 53332555817045) (lf 3539325) (lf 46731190542357)) (node (lf 123156108116112) (lf 1612349146651181094) (lf 1335382) (lf 123156108116112)) (node (lf 3288670225) (lf 3227907) (lf 15772418144) (lf 3288670225))) (node (node (lf 1105927) (lf 14832771277) (lf 3359063) (lf 1105927)) (node (lf 99516339658901) (lf 105180088500219139439820828) (lf 138548129792016) (lf 99516339658901)) (node (lf 99517413531813) (lf 68726792429613) (lf 125355600674856) (lf 99517413531813)) (node (lf 12416622745) (lf 3277077) (lf 16912449643) (lf 12416622745))) (node (node (lf 22541666230281) (lf 6510223377) (lf 3514795) (lf 22541666230281)) (node (lf 47830836371475) (lf 69825498701911) (lf 10201579544) (lf 47830836371475)) (node (lf 1333091880732491784) (lf 1007667) (lf 15033172035) (lf 1333091880732491784)) (node (lf 11732696719070832476190) (lf 3326245) (lf 11732696719070832476190) (lf 11732696719070832476190))) (node (node (lf 10035389090457605734408) (lf 1531274456545656852) (lf 3391859) (lf 10035389090457605734408)) (node (lf 17044376608787) (lf 193520556802128) (lf 548894) (lf 17044376608787)) (node (lf 3154436111) (lf 1711436586065690716) (lf 14227914836) (lf 3154436111)) (node (lf 55531042021381) (lf 3506485) (lf 55531042021381) (lf 55531042021381)))) (node (node (node (lf 1597575) (lf 12175328519692063703106) (lf 3342663) (lf 1597575)) (node (lf 29139004465157) (lf 51133398294557) (lf 3441023) (lf 29139004465157)) (node (lf 811043) (lf 15638233256) (lf 1335398) (lf 811043)) (node (lf 11289668610479358230546) (lf 3326211) (lf 15301656676) (lf 11289668610479358230546))) (node (node (lf 4764803079) (lf 6376005711) (lf 3490135) (lf 4764803079)) (node (lf 117110136316053) (lf 139103053766869) (lf 10939990040) (lf 117110136316053)) (node (lf 8412490009117514285188) (lf 8523735143) (lf 11275321384) (lf 8412490009117514285188)) (node (lf 12685107355) (lf 3326231) (lf 1032312) (lf 12685107355))) (node (node (lf 10268778631) (lf 15101206733) (lf 3457381) (lf 10268778631)) (node (lf 10268893319) (lf 69825364451415) (lf 98966515908636) (lf 10268893319)) (node (lf 10994736881380318609442) (lf 1666398938913718322) (lf 1597542) (lf 10994736881380318609442)) (node (lf 21475344432) (lf 3326247) (lf 21475344432) (lf 21475344432))) (node (node (lf 3422724115) (lf 120960574849172) (lf 3424633) (lf 3422724115)) (node (lf 1286173) (lf 1876069) (lf 15033171998) (lf 1286173)) (node (lf 12819226767) (lf 140754468831420) (lf 14228111444) (lf 12819226767)) (node (lf 15369674949) (lf 3326271) (lf 15369674949) (lf 15369674949)))) (node (node (node (lf 1409359877) (lf 1794255) (lf 3260747) (lf 1409359877)) (node (lf 83417800140907063963435012) (lf 53332555767837) (lf 83572547584016) (lf 83417800140907063963435012)) (node (lf 29140078370853) (lf 1007723) (lf 16912769148) (lf 29140078370853)) (node (lf 1387137825643986964) (lf 3514795) (lf 138553766936676) (lf 1387137825643986964))) (node (node (lf 4765048839) (lf 5302181903) (lf 3293533) (lf 4765048839)) (node (lf 117110136283269) (lf 139103053717709) (lf 116558433779736) (lf 117110136283269)) (node (lf 10846892702916925472774) (lf 7449747505) (lf 125356405981236) (lf 10846892702916925472774)) (node (lf 1135011022429847708) (lf 3522841) (lf 1135011022429847708) (lf 1135011022429847708))) (node (node (lf 10268778629) (lf 6107619411) (lf 3457383) (lf 10268778629)) (node (lf 1261021641035644936) (lf 52232641437727) (lf 125354795368476) (lf 1261021641035644936)) (node (lf 7315234853) (lf 3080313) (lf 1597560) (lf 7315234853)) (node (lf 565315) (lf 3195179) (lf 565315) (lf 565315))) (node (node (lf 1220629) (lf 1540278906820018198) (lf 3539321) (lf 1220629)) (node (lf 1279072873654419468) (lf 1603340847750594596) (lf 1925150) (lf 1279072873654419468)) (node (lf 401455) (lf 1720444884832075870) (lf 876630) (lf 401455)) (node (lf 56630687883271) (lf 3440961) (lf 56630687883271) (lf 56630687883271)))) (node (node (node (lf 4630683653) (lf 7315529805) (lf 3375445) (lf 4630683653)) (node (lf 99516339626131) (lf 68725718556749) (lf 92368640737296) (lf 99516339626131)) (node (lf 55528894341157) (lf 7315693645) (lf 11274838056) (lf 55528894341157)) (node (lf 103366442524820) (lf 3211529) (lf 16912449638) (lf 103366442524820))) (node (node (lf 7305658333200028598407) (lf 1712209) (lf 3375457) (lf 7305658333200028598407)) (node (lf 47830433718291) (lf 1826911) (lf 10201382936) (lf 47830433718291)) (node (lf 26940786663461) (lf 202317522141232) (lf 14227767363) (lf 26940786663461)) (node (lf 4228243487) (lf 3522847) (lf 4228243487) (lf 4228243487))) (node (node (lf 11342651529) (lf 1531274456545771588) (lf 3375473) (lf 11342651529)) (node (lf 828750302635278484) (lf 1843297) (lf 10470015004) (lf 828750302635278484)) (node (lf 3288719399) (lf 8389615675) (lf 1597566) (lf 3288719399)) (node (lf 1614019) (lf 3309875) (lf 1614019) (lf 1614019))) (node (node (lf 29139004465171) (lf 6241869851) (lf 3391869) (lf 29139004465171)) (node (lf 10551960982613777367054) (lf 129757741613220) (lf 11275624488) (lf 10551960982613777367054)) (node (lf 401453) (lf 2105568) (lf 1032278) (lf 401453)) (node (lf 15637995657) (lf 3547567) (lf 15637995657) (lf 15637995657))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ce0fa82c504e5 0x9d22dac35b06f5 0xd141bd45b784aa 0x1136240844c8b73) (w 0x6522ddc2c904f1 0x122c21345bd811a 0x1706240847e8b7f 0x170e17083670882)) (q (w 0xec22e2c32f06f1 0x172613a85c78b7e 0x12222e5c34d04e9 0x11f623e85cd8916) (w 0xd6c16c836b06f6 0xd3404281948b9f 0x16ee06185ba8ba3 0x11aa2e9c2ed0609))) (q (q (w 0x17561aa84890916 0x107a2ebc0af04d5 0xfd220fc4270916 0x122c21f45d98902) (w 0xb942eec4890bb7 0xe6c232834e8bbf 0x108624084208737 0x11bc1aa44658882)) (q (w 0x176c21345e1872a 0x176e2238444884f 0x7242f1c5d907c5 0x17961a283768393) (w 0xfca0f6c1ed04d1 0xea406545e78916 0x133c05784d28753 0x62c1bb81c6899f)))) (q (q (q (w 0x122c22f44d3868e 0xd541cb847488bf 0x10f420c45e9888a 0x17ae0a7820f07ba) (w 0x17b61f1848108d9 0xbe22f7c13b0345 0x11a41d545f18696 0x29c05485348757)) (q (w 0xaec13544cf899e 0x69c0d4851c8a6b 0xebe1c883ae8be7 0x522fac48107c5) (w 0x14aa2abc5150aae 0x6d40cf452b8352 0x17e609c81a28bef 0x7442f3c5e70911))) (q (q (w 0x17f622384248bf7 0x11ba2ffc10309dd 0x180e1fb860188e2 0x181e0e8860586a6) (w 0x98c304c42108d9 0x122c228460b86aa 0x18361b0837a88a3 0x53a307c34d04c5)) (q (w 0x117c24443dd87ba 0x1846304835088bf 0x13a627084e90029 0x157c06780cd0029) (w 0x185623884828c27 0x37230bc31d06d9 0x6140e9461980b6 0x17662ec847e8c37))))) (q (q (q (q (w 0x39230ec18903a5 0x7bc17e461f814a 0x188e16484ac8c43 0x10ae24784710855) (w 0x141ec8469070d 0xbf40ad832c8c4b 0x6cc0a842fb85f6 0x11fc1b541518362)) (q (w 0x11a420a41b18726 0xcb61a182f68367 0xdea313c2c704e5 0x70c16682e50bba) (w 0xe3e1c8838e8bbb 0xe461c9844105c1 0xd9a217c447085d 0x178c0e6462986b6))) (q (q (w 0xe4423f45e3832a 0x17641b4439186d6 0xda2316c1d30c57 0xe641db462f864a) (w 0x61418e862c876f 0xdac1a282608c5b 0xe541cb8483084a 0x121cbc3e507ce)) (q (w 0x9821c3c389070e 0x120c1a683950846 0x2341cb836b032a 0xe5611183668713) (w 0xfa21e9c39907a5 0x18940a743998732 0xd1c1cb819487cb 0xe2614a8389011a)))) (q (q (q (w 0xbd21cbc3d9029d 0x105410743d98686 0x1056231846087d3 0x5640cf44238886) (w 0x10961a3837a82b3 0xe061c183810009 0xb821c1c46307a1 0x11c41d943d1852e)) (q (w 0x118604480da8767 0x18960ca834706d5 0xe4e1c983e308fe 0x18921f1c3470329) (w 0xdea1f3c48507ce 0x17c072447f8386 0x111c1fd81d2890b 0x60c0e94445888a))) (q (q (w 0xddc22f833c8307 0x18c60f1826e8c4b 0x11fa225c48b0895 0xd2c17b447f85b2) (w 0xcbc1bb4197832e 0x3a407585ea8c67 0x112e22584888c6b 0x982244c471091d)) (q (w 0xc1220fc5b7083e 0x122422a46378686 0x115e23184568913 0xda231cc0570c3d) (w 0x118c227463b863a 0x18f6142826e889f 0xdac237c61508dd 0x18fe1ad861586a2)))))) (q (q (q (q (q (w 0x9d4320c5bf08d5 0x812321c25506a2 0x1824130464583c6 0xcbc2b3460986a2) (w 0x1926057826c8c8f 0x18d21c7c38f0009 0x18607a80f700c2 0x68207ac1c30b9d)) (q (w 0x179c1be412d825a 0x179e19785cf839e 0x68231ac2ed060d 0x70c2f3415982b2) (w 0x6e40d145e785b2 0x19361be864b8262 0x3d2327c32f0679 0xffc1fe40f58546))) (q (q (w 0x11fc215827487fb 0xdaa215c35b05b2 0x12241be465186b6 0x115623884548ca7) (w 0x107a238c2b304d5 0x17ec23f441f84aa 0xefa2fdc1c306b6 0xd6c23f43bf87fe)) (q (w 0x195e0e186068cab 0x7ac10781b30805 0x7f60f081fc8367 0x4ba18cc3190655) (w 0xc4419441118222 0x4de0858136825f 0x7aa086c10d031d 0x7640fc418f83ae)))) (q (q (q (w 0x48e084812283d7 0x4920f4c1d703d1 0x146c30941098212 0x7e61c68004824b) (w 0x12194c3850009 0xf540a740058716 0xe161eb814e8657 0x4320a7c3db029d)) (q (w 0xf84086438b87be 0xe36208820e821b 0x83a1eac413041d 0x106410743d7882e) (w 0x83e20d820e87b7 0xef21a7c467069d 0x12041a743bd8916 0xe8e23183a2869f))) (q (q (w 0xeea1dac4470769 0x11e419543bb87fe 0xe3623c838c8657 0xe12194c47b0651) (w 0x11ec1ea438588f6 0xe8623483a087ab 0xf2a1e1c4690785 0x11a420543cb88d2)) (q (w 0x1622e800487bf 0xf5a0a7c45d029d 0x10f420243d788ba 0xffe21e840c87c3) (w 0x7e2201c43d086d 0x10f41ed41f9887a 0xfbe1f883ee87b7 0xee21e3c3f1078d))))) (q (q (q (q (w 0xfc41e743b987e2 0x4361f8810c879f 0x5210ac2150029 0x154c00a41df83be) (w 0x7560ea801487e3 0x520f0c1e10029 0x86400a42138426 0x101629080148433)) (q (w 0x52205c54b0029 0x156c00a440d8a82 0x104e2af80148823 0x5220bc5450029) (w 0x12d400a44198a9e 0x10de2a480148837 0x5221ec5330029 0x134400a44478942))) (q (q (w 0x4e009821a802b 0x86a005c00b0435 0x14441f8400f801e 0x75628181d48437) (w 0x102a1f8c4ff0809 0x141420644058a16 0x103628b84108817 0x105a208c51b0825)) (q (w 0x143c20c44138a0e 0x1066257841a882f 0x10f220dc509086d 0x127422344378a02) (w 0x562658014887b 0x74a0cbc11b032d 0x17c40c944478c0a 0x62c1f2445d8236)))) (q (q (q (w 0x6640ca8119031a 0x56401281108233 0x113422e43e58342 0x4c2ab445d8bea) (w 0x118e2d2800b001e 0xd0c1fa844d05ed 0x46c18e862d03a6 0x33c06681de88cf)) (q (w 0x11e61c983f488d3 0x11ee06780cd0aad 0x1206197864d0c69 0x122e1a985ed0329) (w 0x12761aa86030399 0x24c30544a18386 0x55411185ea895f 0x12d617b82f90622))) (q (q (w 0x132e16b82d107b5 0x181a268c32f0a71 0x4a40d044ff8312 0x119e0c284668a03) (w 0x170417b834306cd 0x56c18c4503889a 0xdbc1b8819d0452 0x1084307819482b7)) (q (w 0x195c27542298bea 0xdbe161860c8633 0x14161208243041d 0x186a283c08301b5) (w 0x14261ac847707fa 0xcf218cc1850631 0x4ba285c3110626 0xb82097c3db08b6))))))) (q (q (q (q (q (q (w 0x116e14382c38586 0x10842e685b904c1 0x11061708441087e 0x74a287c2f10735) (w 0x13e2288c47707fa 0x141d345178386 0xb0e14582c2874f 0x7b2290c1fb0409)) (q (w 0x1e40fc41ed856e 0x150619783048a67 0x7141bd454585da 0xc44189833a838b) (w 0xc5c1b485a68a93 0xd6c31d454b8622 0x154e2e086168a9f 0xd9a2adc07704d5))) (q (q (w 0xd7c1b5455f862e 0x5840b183788bdb 0x76c0eb825e8be3 0x7a41c784068c07) (w 0xbda0f4c1d7003e 0xd2c1844407862a 0x157e188855e8c0b 0xc2204cc3a70131)) (q (w 0x57c31a43a7806a 0x113c239415f82c6 0x8cc11c8304889f 0xe9e01983a68c0f) (w 0x364306c3b708ed 0xbb417a460f86ae 0x1f403c82aa8c27 0xfa41eb8387086a)))) (q (q (q (w 0xc5c18983768c5b 0x6f41b1837a8c9b 0x196611282f48caf 0xe9a32dc60d06b1) (w 0x8c41bb465d85da 0x101a165c2cb05ca 0xc9c1b444078622 0x19860de81cc8cbf)) (q (w 0x7321ecc3d906d1 0xcb432f46638376 0x3c2024327864e 0xdb232fc00b0026) (w 0x1140a3466582aa 0xd8c1bc411d823a 0x111622282e08ccf 0x4c005800f0825))) (q (q (w 0x17341bd44138af2 0xfb40e3457987e6 0x19a61fe81cc87db 0x7322bcc5790399) (w 0xa54170462b8c56 0x19b614a84408cd7 0x9b2337c24505cd 0x119413046718146)) (q (w 0x19ce1ad837688cb 0xb82293c1a50a4d 0x17a417346758bd2 0x19de0af81d08bd3) (w 0xc12303c60705c9 0x181c33cc231045a 0x19ee0be81d28c0f 0x99a091c1570245))))) (q (q (q (q (w 0x11d2133c1e70116 0xeb4065467d8bb6 0x2ec0d14005800a 0xcbc1ad8624875b) (w 0x19fe12a86088c4b 0x9d2340c31d07b1 0xb92213c2e1084e 0xdf233ec3510cfa)) (q (w 0x8fc1034683865e 0xe04200818e8d0b 0x1a2616482e48d0f 0x9d2345c46b06a1) (w 0x177421f83450b7e 0x7bc13445dd85ca 0x1a3e17682f68d1b 0xa241608257084d))) (q (q (w 0x199633281d2884f 0xa0613d828104c1 0xd42320c64106a9 0x15430f4691889e) (w 0xf4616383d08c3f 0x2ce05981f104dd 0xbe2349c0930329 0x382227c357089e)) (q (w 0x7bc136469580be 0x1a660f783008d2f 0xdf234dc1ef04dd 0x17c1f2469d8bbe) (w 0x9cc07c849c87cb 0x139c34585bf04ee 0x3e62a181db03b2 0x38a345c09d0d2d)))) (q (q (q (w 0x155234fc0cf009e 0xacc13440f981f2 0x1a8e05781a08d43 0x14461ac81890a21) (w 0x382352c05f01c5 0x7642a043e587ca 0x4ac0d0454183ba 0x14c10246a7834a)) (q (w 0xa541ad85c28d53 0xc240b481368d57 0x2541c74169860a 0x28c03a46ad8102) (w 0x92c127800e80eb 0x63401080048d5f 0x1612e81950332 0x17d40c9815706d9))) (q (q (w 0x17542dc46b18b82 0xb640e1864104ea 0x175632d80d48b73 0xc1a32dc6690929) (w 0x1402286c50d065e 0x11442864669816e 0x43c085835108d6 0x1402085c5130a32)) (q (w 0xf92087c1a50156 0x36a286c6a7034a 0x14661aa85138c1a 0x9d22dcc0c30b71) (w 0x11c06d45e58bca 0x194e32983068c1b 0x1ace1ad82c706ed 0xd5423b83990325)))))) (q (q (q (q (q (w 0x1ade0d484848d6b 0x73235cc0770c61 0xd841a746bb8386 0x1afe10e82aa8d7b) (w 0xb2c11683450c4d 0x1b0e24486328d83 0x1402362c1a90d29 0xc4409746c7834a)) (q (w 0xc9e0a98326825f 0x12922eec2c70bb9 0x155a364c52d00ba 0x83a365c52d00a2) (w 0x14ca149c2870526 0xdc2041c10b0106 0x11b2299c1b50576 0x1a1a366c3570452))) (q (q (w 0x171c2db46878216 0x164c32f45c781aa 0x197e01681368b27 0x36c06c806d03d1) (w 0x2fc13a41e98216 0xf5421d82dc8d9f 0xa7c1ca825e85bb 0x25a1cac5c10842)) (q (w 0x25e0858381074a 0xe9616682c90afd 0xe9427682c709f9 0xcb6196863a874b) (w 0x11340cb443b863a 0xcfc0aa812e832f 0x177c319412f8676 0x1aa60f886a88bbf)))) (q (q (q (w 0x1b461b082cf06ed 0x179606182d90bc9 0x1b4e06182d104e9 0x17aa207c40f03d5) (w 0x1b5608582cf05aa 0x3622dec18b0b79 0x87417046d78186 0x42c03046d985ca)) (q (w 0x466085811880c3 0xe0225ac10b0969 0x42c19443818216 0xe3e085838e8653) (w 0x7e21c3c10b070d 0x42c1ee41f98216 0xe5e085839687bb 0xe12195c10b0655))) (q (q (w 0x42c0a743858216 0x17ae08585ea829f 0x262316c10b0c59 0x42c00240998216) (w 0x42e08586ac800b 0x1ab6026813b0299 0x70c16684250bc5 0x1b6e1eb84348bc7)) (q (w 0xc41c746dd8d7e 0x3c403f80fb01fa 0xc407e407f811e 0x20408580ed01f6) (w 0xee4219807f0d7e 0x1b64118820f071a 0xef418982e105ca 0x15541fd85db07e6))))) (q (q (q (q (w 0x7341fb860106aa 0xd8c1b785b506fa 0x178c0e182cd06f6 0x1fe0fc83dc8063) (w 0xc60e1865b0061 0x23e176832f0ca5 0x3b602483810739 0x8c608481f90789)) (q (w 0xb361cb83cb026d 0x106a1dcc2c70881 0x161c009800b001e 0x106e1c7820e877b) (w 0x64c0ca801d0461 0xea619483a88463 0x672220c0c30b8d 0x1b404b419d834a))) (q (q (w 0xb1416083e8812f 0x2ac0d3812c8b0f 0x7c4056826e825b 0x171e0d286688b6b) (w 0xf7e1f483df03d5 0x178e071807301c9 0x1712300c2470bd1 0xc942f5465386b6)) (q (w 0x39605680e4864b 0x13da207c38f081d 0x78c34044f78d76 0x19a61e183968cb7) (w 0x17aa1d6c1b90759 0xd6c1b446bf8666 0x1b86057819e8dbf 0x1b8e190831f0bd5)))) (q (q (q (w 0xbfa372c11b0325 0x62c0c942ff822a 0x11dc1fe84f68dcf 0x9c40b444f786aa) (w 0x1b32374c2ed0cba 0x6f433346cd811a 0xbae12882ea8dd7 0x1bb605f80c5071d)) (q (w 0x18ca377c35f06d1 0x19ec02446f186b6 0xd9c10e833a8cf7 0x105423685c10646) (w 0x13dc2d2421d88e6 0x7040de83dc86cf 0x16961fe86ba89ef 0x9541ca46f388ee))) (q (q (w 0x66408b8118872b 0x1bde11a820e8deb 0xc1a1b3c3670b55 0x16ae19786330686) (w 0xc1a337c2990cdd 0x5220b5c16502d6 0x6240e846f9822a 0x31e06384ac8df7)) (q (w 0x9da37ec0c30ba9 0x7dc13b46ff8466 0x97a380c6ed071e 0xaa232cc1e50cb2) (w 0xaa21ebc3d7086a 0x9cc37682810872 0x75c23585bf04ee 0x95413082630442)))))))) (q (q (q (q (q (q (q (w 0x36221ac46d0842 0x138a021c0c50086 0xe2a21cc52f0b72 0x8cc1c64703835a) (w 0xa0415484350866 0x95413082630442 0xa4a140c46d0842 0x98416285d50dda)) (q (w 0xd5c236842104aa 0x10ce01b81428553 0x10d60bd84f70399 0x6ca343c01b0d0d) (w 0x9dc06b82330036 0x1c1600d80da81af 0x98c23b83b70552 0xd5c236842104aa))) (q (q (w 0x10e628484388553 0x1c1e188831706d1 0x1392343c68701b5 0x7e41c54709811a) (w 0xd6c1ca820e8e17 0x662386c2cf05aa 0x9f437b470f823e 0x7e427b837b06fa)) (q (w 0x79c38786ed0def 0x31405f8221011a 0x1c4e37685d48e23 0x17da09fc13f0c69) (w 0x1bda38ac0a7034e 0x1c5426f46f7871e 0xebc00080ca8e2b 0x88407c82930366)))) (q (q (q (w 0x192c3414001850e 0xa8420d43af8b56 0x126a048c091051e 0x45c0cc449b820a) (w 0x7161b181c4822f 0xdec11a8361041d 0x8d41eb464b86fa 0xdee1bd837d06c2)) (q (w 0xddc381823507b5 0x10963268347084a 0xfa2381c18d0329 0xe5a38bc29f051a) (w 0x3f238cc1bb037e 0x2460788091046e 0x10ca078c22306d9 0xac0a140fd805e))) (q (q (w 0xae07e82770066 0xf12019c2d909e9 0x139207ec18f07c2 0x3e40d9414385b2) (w 0xd9c17d4237803e 0x5461b3815085f7 0x3a005c3670015 0xd9c009400f86ce)) (q (w 0xd9e1b386ae8027 0xf1607c806d0751 0x25e07c80c9012d 0x143a064c28306d5) (w 0x12b2086c629021a 0x10e4258428385b2 0x1c0410743e18a12 0x97c301807d03ca))))) (q (q (q (q (w 0x99e12a826704c2 0x1822219c5c106d9 0x14f426384b1811a 0xd44219846c8a1f) (w 0x1c242564433863a 0xe3c01782768c07 0x1f437680d90c13 0xd1c0c946af84aa)) (q (w 0x69c0d283e08e13 0x30c30486d68e37 0x72a304c25500fa 0x8c60c9823102a6) (w 0x8da38ec5090a5d 0x1a9c21984f105ae 0x108412f80770e3a 0x19fc12a835108da))) (q (q (w 0x108412f85c101e2 0x32412a835108da 0x3261a8846d0b82 0x8da219c70906d5) (w 0x139416b82d101e2 0x108412f80c90c2e 0xd4423685c104aa 0x3f408440c98cfe)) (q (w 0xdac1a386b10326 0x185c064836d0446 0x10842e0825f003e 0x19fc23b846d0732) (w 0x326284825506a2 0x16c2078c0770cfd 0x40c24240c98192 0x88e0ae815081fb)))) (q (q (q (w 0x1dc04385f709bd 0xd5c236842104c2 0x32412a871b098e 0x8de17682f88193) (w 0x3c438d86a707c9 0x32438e810f024a 0x14dc04684bc8193 0xb462ff84c881e3)) (q (w 0x137c1d280fd0b19 0x108413080770126 0x14f40d4835708da 0x954064852f0a1e) (w 0x22c35740c98a12 0x4ac186814a87cb 0x143e05380fc8297 0x1822154c3e50551))) (q (q (w 0x83c16e86fd0116 0x35216ec0c904f6 0x33c2f743e58186 0x17be0c886028a6f) (w 0xe1a140c7050501 0x108413181e70e06 0x54c0df85ea8bff 0x664223849d0316)) (q (w 0xd4423b83990d26 0x422304c2a10126 0xe0417981570782 0x6641a3802106d2) (w 0x31405f86cd0916 0x67230bc509011a 0xb5c27e46af8256 0x1b3617681688d63)))))) (q (q (q (q (q (w 0x1ac416e850f098d 0x11dc23583b70b7e 0x14bc29e871b06a2 0x163414f855d0a12) (w 0x32415184df052a 0x17c09280e28a1f 0x185c37f461f8c3e 0xa542ae825505ba)) (q (w 0xe641db80c9053e 0x16fc23685c108ee 0xa7e287835108d6 0x131c08181a90c3d) (w 0x1634284852f053e 0x32415184df052a 0xb141548292853f 0x11ac2df8477076e))) (q (q (w 0x884131429386ae 0x17dc358807707ae 0x32413d825501de 0x1c6c14f85b10aba) (w 0x4dc11186ae8553 0xf24374830b0b32 0x2fc00d83290b42 0x36c1198239018a)) (q (w 0x21c16e82630baa 0x95415484df0542 0x16c428d85090a5e 0x108423b83b7053e) (w 0x11ac22885bf08da 0x1574263829306ae 0xa7c14041378192 0x15741498477076e)))) (q (q (q (w 0x95404682630192 0x88e1ab846d0842 0x1a4c1a583050b41 0xb7411982390446) (w 0x14f404682630442 0x16fc2288293026e 0x11ac1db83990842 0x131c1ab847708da)) (q (w 0x4de2ae80c904aa 0x192111c0770d29 0x81401f824b02de 0xbb40a58598807f) (w 0x14dc01f81f302d2 0x26c20880270276 0x98c0f1805f0d2a 0x11b4235842108a2))) (q (q (w 0x4942d0858d04aa 0xfe284852f0352 0x494111806586a2 0x142429781a9021e) (w 0x13f426583cd020a 0x1c5415083a50b1a 0x32409b829f0b62 0xbac01f414b8aba)) (q (w 0x88c1a883cb0b1a 0x9ec14282bf07d2 0x1c5415083a50aba 0x16c408781250192) (w 0x14bc09b81a9053e 0xfe358814b0a12 0x13f426f82d70c11 0x16342ae827b0206))))) (q (q (q (q (w 0x4dc01f853d074a 0x187c26f414b8192 0x14bc09b814b0352 0x13f4304814b8a12) (w 0xfc29e855d04f6 0xe9c2d041698192 0x12bc34980050696 0x8cc16b82770296)) (q (w 0xe642df845102d2 0x14f41ab847708d6 0x95409b80d1007e 0xf1201fc55d0192) (w 0x176c33540c9812a 0x72a09bc35908ea 0x5f438c414b82ee 0x18620b4c447039a))) (q (q (w 0x5be266849f0206 0xcfa0bec15303a5 0x30c27e42338666 0x8e601f84c70c86) (w 0x9ee32180bb0d29 0x14bc11c81ab007e 0x19fc140c0770a12 0xa7e05d86428527)) (q (w 0x4dc14b87150b61 0xf6c1e68064826f 0x157412a827303ea 0x2ac08285a10502) (w 0x137c150828f0d2a 0x6ac14f86a50206 0x4dc2c685090a5e 0x1904149803f0472)))) (q (q (q (w 0x14bc03b86c480cb 0x190c05d82390a12 0x1a143444103807e 0x17fc2cc8001061a) (w 0x7cc2ae81f507d2 0x98c11081e3006a 0x108412a8261050e 0x11dc1cc846d01a2)) (q (w 0x17c08184750bb6 0x16fc13982390b42 0x190c12a835708d6 0x14bc01f80650a7a) (w 0x144425440018a12 0x42c686a5020a 0x8e4284852f0352 0x601f86430176))) (q (q (w 0x1b64376822d041d 0xb1c04582e508b6 0x1bb4386403f83b2 0x142425084e280cb) (w 0x79c38941038002 0x22c1c7413784ba 0x4dc06b423980fa 0x11dc1db867f01af)) (q (w 0x9dc0ec870d059e 0xe5412a846b0b7e 0x41ad835108da 0x6cc2f6810c826f) (w 0x4dc03e808b04ba 0x1c3416a82cf0b82 0x11ac2df827703b2 0xd44236839504aa))))))) (q (q (q (q (q (q (w 0xe2a03ec00106b6 0x18a4178839b00de 0x7c12e81b30bda 0x48a086c3db06b6) (w 0xbb417c82f5003a 0x13ca091c4bd097e 0x1f4131823903ee 0x9dc0ec870d0842)) (q (w 0x11b412a846b0b7e 0x12b400082d906a2 0x136203ec00105b2 0x135a09bc59f0bee) (w 0x132211cc5970bee 0x12b427d80870bee 0xa0638d800105b2 0x83c23b83b701ad))) (q (q (w 0x1084131867f0442 0x76416a82cf08da 0xd4423585bf04ee 0x12b414082550002) (w 0x1f600082d900fa 0x83c06bc7050e25 0xf1c09142818442 0x95407c870d021a)) (q (w 0x1704226846b0a12 0x11b41ca82d5059e 0x436000835b06a2 0x43404584e700c9) (w 0x416c835108da 0x436081807d0d4e 0x12f425f865d0d99 0x79c35384f08247)))) (q (q (q (w 0x1c341e7812300ca 0x954086826303ae 0x114423684210a12 0x416c835108d6) (w 0x40c03e86a704e2 0x174c1ba81cc80cb 0xff40438239026e 0xd44235845108ee)) (q (w 0xa02086c71b04e2 0x43433f826303ae 0x1f43538065095a 0x108423b83b704aa) (w 0xb64081835108da 0x19600082d5059e 0x12f4095830d05f9 0x7c1c7820f03ca))) (q (q (w 0xa0c000407d83c6 0x83c23b83b701ae 0xb54167867f0442 0x95403b826303ae) (w 0x41a8846d0842 0x33c274406580ca 0x6ac3638695019a 0x40c032800105b2)) (q (w 0x5440b6814881af 0x126c0dc86fa821b 0x13bc274869f0a6e 0x26c05581238356) (w 0xd4423b83fd01ae 0x40c00082d9058e 0x1c5c0d8406580ca 0x19541ad80cb0756))))) (q (q (q (q (w 0xd40ec85cd08da 0x11ac2df825504e6 0x32e000864306a2 0x190c05d850d0205) (w 0xff409140d780ca 0xf7a091c35108ee 0xd841be82350d06 0x1734091847f0386)) (q (w 0x954139803503b2 0x190c1a8846b0b7e 0x1a0a091c2210002 0x5429b84d90372) (w 0x19fc131812307a2 0x1dc053809b0156 0x11b421081ab01ae 0x40c23a85db0b9a))) (q (q (w 0xd44235825500ca 0x22c37640d78002 0xe54065828d041e 0x16fc13981d906b6) (w 0x98c036825f08d6 0xd44236842104aa 0x19cc11a80010c86 0x16fc12a82730b9a)) (q (w 0x22e000835108d6 0x21c09b84810471 0x173422886a7095a 0x98c03b846b0176) (w 0xd44236842104aa 0xbb432c40cb8c86 0x12f41bd844d0842 0x16e40e18091097e)))) (q (q (q (w 0xefc38d86a70196 0x7642e6810308ee 0x11ac2df8273006a 0x1b403b825f01ae) (w 0x11b4210825504c6 0x22c000864306a2 0x1c6c2fb409180ca 0xf4401f84ab098a)) (q (w 0x98c03b808b0122 0x11d42ed846d0842 0x95403282730c86 0x41a8846b0b7e) (w 0x9740d8403f81ae 0xd3c03884248117 0x19fc14683df0606 0x19cc1ca82350116))) (q (q (w 0x7642e6846d06b6 0x16fc12a8273006a 0x4321835108d6 0xbb435e826680e3) (w 0x1a9c09b823903ea 0x16fc236842104aa 0xd41e2808708d6 0x7d403e408b80ee)) (q (w 0x16e423f84bf06c2 0x41a8846b0b9a 0x1c6c045407d83b2 0xd403e801f04ba) (w 0x1b42df825504e6 0x41a8846b0c86 0x40c036801f0e16 0xd40ec85cd0cae)))))) (q (q (q (q (q (w 0x11ac2df825504e6 0x35c000864306a2 0x7e032803f00e2 0xedc00d80db0959) (w 0xe7c33d851280db 0xff419486f70752 0xd40ec85cd08ee 0x11ac2df825504e6)) (q (w 0x35c036847680fb 0x7c33f822100fa 0x41a880650c86 0x12fa00fc03f0a12) (w 0x7c2dc81c30d06 0x35c1a8846b0b9a 0x31a00fc00100ca 0x35c321801f017e))) (q (q (w 0x50c000401f80ca 0x17cc34a403f803e 0x1dc05d85090a3a 0x11b4210864304c6) (w 0x7c01f825506a2 0x1b62dc84e480cb 0x7c032807d8966 0x88c28e40658002)) (q (w 0x22e32180bb0a12 0x1204368823f025d 0x17c29884d1040a 0x78c03882210a72) (w 0x11442e68473082a 0x2ec0f9853903ea 0x17cc045867f0c86 0x11ac2df825504e6)))) (q (q (q (w 0x194284851d06a2 0x1f4000801f007e 0x98a00fc01f0002 0xd4423684210c06) (w 0xb6400f819104aa 0xb4435b403f8002 0x95430580770126 0x416c82c7003e)) (q (w 0xde419a81ca80cb 0xd6c1b4862f09ee 0x138c032803e80e3 0xfe00082d90a12) (w 0x1a7c31c807309d1 0xb4426486b70d4a 0x6a416c82c70546 0x17c40e540658002))) (q (q (w 0x1c3c27b86d500e7 0x62c01081b300fb 0x17343498199068e 0x11dc23583fd0732) (w 0xf6c03283d706a2 0xb1c00f825d0442 0x75c00082d5059e 0xb442424065807e)) (q (w 0x19433f80770126 0x416c82c7003e 0xff403840658352 0x11ac2e685c108ee) (w 0xd44236839507b6 0x416782d506b6 0x63a045c03f03ae 0xd1c0c5802100fa))))) (q (q (q (q (w 0xe642e686930332 0xd4423b846b07fa 0x10041ed825d003e 0xb3c16a8221071a) (w 0x8841eb81d70002 0x416a82cf058e 0xfe045803f03ae 0x19401f85ef0cfd)) (q (w 0x138c00f800105b2 0xfe000850905b2 0xd0c32586590461 0xe3c23f81c3068e) (w 0x20404a80350752 0x17341318273011a 0xe64210844d0b7e 0x11dc236846b07fa))) (q (q (w 0x9541a880f90c86 0xfc00f80010a12 0x75c250800480cb 0x1c4405f8686800b) (w 0xd4110825d03ae 0x7c0008035000a 0x173423b8399076e 0xd4423585bf04e6)) (q (w 0x19401f864304aa 0x6a401f827a80cb 0x954308826100ee 0xe1c0b4407d80ca) (w 0x3c418682068117 0x125c0f2825100ba 0x6440e181690c96 0x2460f981e301f2)))) (q (q (q (w 0xe1c04886750975 0x9cc01a810b0192 0x10842df85cd04be 0x11ac040809507fa) (w 0x190c33f847708da 0x3e401f800106a2 0x95400f80650962 0x22c0b7407d80fa)) (q (w 0x204045c0950192 0x147c13184af00ee 0x7c00080050176 0xe641fe83e10872) (w 0xd4236842108ee 0xd5c23585bf04e6 0x142401f864304aa 0x24c045400180fa))) (q (q (w 0x413080770102 0xf8428f8439003e 0x108423b83fd0176 0x16fc139803508da) (w 0x190c12a835708d6 0x601f850900fa 0x4292806505c1 0x1f41ab84750bb6)) (q (w 0xdda000c03f0a12 0xd4423585cd0066 0x160008313062e 0xc4c09883070b35) (w 0x142d4401f862a 0x21c26140018002 0xb6427c400589b6 0xd600085ae8067))))))))) (q (q (q (q (q (q (q (q (w 0x11ea01fc423067d 0x13e2032c6950a02 0x8dc2ce407d8592 0x12340f3801d089a) (w 0x10ac23f80c3012e 0x3bc353859504aa 0x1dc2fb85ad06b6 0x7600084f90002)) (q (w 0x192040c10f08f5 0x7400280658002 0x429d80770002 0x145c1dc4005806a) (w 0x16b407e8589052a 0x10aa00ec0010bee 0x7426184f90186 0x1412a85f70b5a))) (q (q (w 0x8841eb401d8002 0x98c1be823b04fe 0x108424980ff01f6 0x10bc21581c3077e) (w 0x16dc27c84310852 0x155412a80bb083e 0x115c24983ae810f 0x30c2db842d085e)) (q (w 0xcc043859d09f2 0xce077800105be 0x108411f864504c5 0x16dc27c84290bba) (w 0x95405d80390076 0x11343474039858e 0xc6c2148595022a 0xdcc2db86af033a)))) (q (q (q (w 0x16b414280c3036a 0x6e433683b909f2 0xb1c01c81a30b3a 0x155c09d80330b12) (w 0x29c04f80b10986 0x760008005003a 0x9541e8829708c9 0x8ec1a184b48067)) (q (w 0x3fc23f81c506fa 0xefc2268493039e 0x10bc08a815d07fa 0x54414784310852) (w 0x107c2db819f0342 0x70c07a80c30b5a 0x19426184f905b2 0x14542aa86a70b2a))) (q (q (w 0x43201cc00109b6 0x112c34140658336 0xbb41b9831b05ee 0x21c174815a810f) (w 0x6742ca81150d4a 0x3d42d680650d5e 0x4ec0dc84f905b2 0x155c2ce804d0a6e)) (q (w 0x145404080ab0136 0xce00080330b12 0x39c11d80290835 0x3fc131837d0036) (w 0x108424980d301f6 0x10a421783b7077e 0x16dc150828f0862 0xb640e180c3083e))))) (q (q (q (q (w 0xe401984c309f2 0x1412a801d09b6 0x42d780010aaa 0x14ea002c0010a76) (w 0x160008005034a 0x179a00ec32f0c6d 0xc8c19240298312 0xe600084f88067)) (q (w 0x7f2032c1c100e5 0x1ce104820b047a 0xc22010c0210451 0x91c1734081805a) (w 0x7dc0fa841a810f 0x124c341859c8117 0x2460e182d9085e 0x4142ce80290949))) (q (q (w 0x2442db80bb0d4a 0xa600084f905b2 0xa2048c6690211 0x130c00085af0352) (w 0x13e2014c0010b12 0x400280978062 0xa601480010b5e 0x1a0a04bc0970b5d)) (q (w 0xb64220409f8386 0x23400084f90b5e 0x662014c0050052 0x5fc16640a78032) (w 0xcec21182e48157 0x9d405d83ae8163 0x31e2df84510b9a 0x32622885cd0b55)))) (q (q (q (w 0x18607b806300c1 0x142a031c18b0bd5 0x1afa065c64d08be 0x6a429b40d38662) (w 0x39e0d486ac81af 0x103a078c2570da5 0xc4401940f583b2 0x3de18886e28067)) (q (w 0x34a045c1d90115 0x21437e40d38626 0x6d405a819e81fb 0x42e08981508207) (w 0x1672086c2d9013d 0x6142d7810f8bce 0x13e2089c4f90a5a 0xa4089410f821e))) (q (q (w 0x13c2014c0010b46 0x172406a41138b72 0x65a091c259017e 0xfc172412f8bea) (w 0x4c60508534807f 0xfb209bc02909d5 0x5fc27b4143829e 0xbe20a7c1cd03a6)) (q (w 0x62c0ca401b8036 0x7bc128820a82b7 0x5a60be819882bb 0x9ca0b7c5b909dd) (w 0x189a0bec1d903b6 0x74a0c7c1d903b6 0x95c13a4197886a 0x144424d419b859e)))))) (q (q (q (q (q (w 0x117435c8198833b 0x6ae0e486e4833f 0x6520d9c2af04d1 0xb9a0dac5cb0ab6) (w 0x5cc0e841c58536 0x72609f868e82e7 0x7220b9c1c102e5 0x11b4226864f065e)) (q (w 0x11cc20a846b08a2 0x73e36883da8393 0x1b040e9814f066e 0x11dc1fe82e50db2) (w 0x16fc0c784750bb6 0x11ac2e682c70c9a 0x31a0ebc71d06b2 0x712063c633068a))) (q (q (w 0x1b6c15541d98486 0x79e022850683cb 0x81e19881f50ba5 0x17342df86c105c9) (w 0x11d42ed846b0447 0x8c632685a88453 0x9ba11ac17b03a5 0xa2c17042378152)) (q (w 0xa1434642398582 0xb8414585048477 0xcbc368425d85ca 0x98604e841084bf) (w 0x101c00f805f0df1 0x5fc2f5852b0b22 0x5c40b081bb0482 0x3e409e8447039a)))) (q (q (q (w 0x11b4226847707fa 0x8e41ac846b08a2 0x176c17281d70db2 0x38200fc35908ea) (w 0x382131c26f08d2 0xa1413542678352 0x135c30984d884e3 0x9a40e881e30672)) (q (w 0x2a400a80d70372 0xff413880ad013a 0xb94236844d08ee 0x11d42ed82e1050a) (w 0x2ec133427186b2 0x17aa0dac05f036a 0x1dc0ca818b09ea 0x7340b0817f036a))) (q (q (w 0xe641fe80f9088e 0xd6423585bf08ee 0x9ac05784e4836b 0x8e400f8241036a) (w 0xb8436c828504e2 0x11d42ed81d705ca 0xc34105401f86b2 0x8fc0dac1ef00be)) (q (w 0x7c23a85db05ca 0x7e1d281d706b2 0x82e044807b071d 0x9e4116828b0c59) (w 0x99e17282e10db2 0x99c2c382450389 0xe1c194839f0092 0x73a0e2c01700f2))))) (q (q (q (q (w 0x131c114814f065e 0xff42e685db0db2 0x11dc2358475097e 0x7c26080f906b2) (w 0x1b7200fc01f0c46 0x3f407885bb03ea 0x73e1ab846b0b7e 0x1b72063c5cd018d)) (q (w 0x11ac2df80fd01e2 0x181c36e40fd86ae 0x8a61a482570ba2 0xbc0e282590131) (w 0x35413a8279002e 0x6a0e2c17d01b2 0x134a00dc4610242 0x5dc24e848b07de))) (q (q (w 0x111c042825d066e 0x176c172846b0b9a 0x13f2090c35908ea 0x48436e827d0c66) (w 0xd940e782290b66 0x114423b83990052 0xb9436c85bf02fa 0x8c423a85db05c2)) (q (w 0x7c1ac846b0b9a 0x484036853c8243 0x3f4279406d803e 0x5f401483650482) (w 0xb9436c846b0b7e 0xd6423a85db05c2 0x1b429c859b003e 0x16fc0e2406d874a)))) (q (q (q (w 0xd6423b846b076e 0x17e408581a281fb 0x42e0d2849d0372 0xb7c085837f06e1) (w 0xb8407e82850176 0x11d42e685db0462 0xa41b2835908d6 0x64400f81d7027a)) (q (w 0xc34310401f80da 0x7e1d2801e80db 0x3a05dc0c708d5 0x82411e81fd03da) (w 0x7bc02f81b50366 0xe042a8832a81fb 0x63406281090782 0x5a40cc81610316))) (q (q (w 0x111c0e6819501aa 0xe641db83fd010a 0x36a085c35508ee 0xedc042810b014e) (w 0x29e1aa84770732 0x1734297810d09c5 0x922085c35308d6 0xf5427b841d09fe)) (q (w 0xcfc190831f07b6 0xd2c0b54121867a 0x6540e586f502fb 0xff41cc8451030a) (w 0x6ce1a9847708d6 0x14a2085c5090215 0x13ba085c10b0a12 0x11ac2e6858d021a))))))) (q (q (q (q (q (q (w 0x11c20e2c01f06a2 0xacc06b85b504c2 0x11dc1fe81cd0372 0x131c0e2810b06a6) (w 0x75e2e6810c839f 0x274274819d0d3d 0x17c2da84e104c6 0xd4423581d70352)) (q (w 0x434256419d8566 0x75e1a8846b0b9a 0xb3407b817f0c9d 0x81c31a86d103ee) (w 0x11442e684150a8a 0x6f4197846b08e6 0x6740eb41ed8382 0x6760e2810b039e))) (q (q (w 0x16320e2c2590d9d 0x18c430941cf803e 0x3c40dd807701ee 0x81c27e844d0dfa) (w 0x5ac15985bf08da 0xd64235845105da 0x12742ae819d039e 0x13d40f641cf8b32)) (q (w 0x11442a085b9027a 0x2aa0ebc35908d6 0x7dc18b812102be 0x171436886350cce) (w 0x75c19782070a8a 0x10542e6813d003e 0x11ac228854108e6 0x73c2dc84f106b2)))) (q (q (q (w 0xcf2055c10b033a 0x2ec1a8410b82fe 0x7c0b7858c8177 0x7c159868c803f) (w 0x168400fc19d0156 0x2ac25084f28157 0x169424a401f803e 0x48618d83688157)) (q (w 0x19e4117834904e5 0x7c014840a82df 0x36400b80d482ff 0x115409f82f6833b) (w 0x1894246848f089a 0xc7417686f1065e 0x6be0d781b6827f 0xc220dbc289041d))) (q (q (w 0x197406c802d005e 0x120c34883d8805b 0xd7401941cf8bc2 0x48418041d786be) (w 0x6640ca8115068e 0xa400f85628243 0x7de11d836a83db 0x38403480a9020d)) (q (w 0x1cc01d80e70d3e 0xc340f781b50412 0x1382070c05f0352 0xa141b640e78386) (w 0x69c351410784de 0x78c179810683fb 0x146c073849c820f 0x73e18e81ce81cf))))) (q (q (q (q (w 0x39c2ab420f83c6 0x2600680110012 0x1a5c03b83e303ed 0x1dc31e400d8816) (w 0xc7408d812f0a06 0xe642e0800d080a 0x423b846d0816 0x85420981df06a6)) (q (w 0x3600482190426 0x1032008c2510879 0x104c2ab817f001a 0x2410c8213042a) (w 0x39e0ef8268801b 0x35401680bf01d9 0x17aa05fc2ed0a32 0x5e40c080d5858a))) (q (q (w 0x19bc1a082e50512 0x352097c247010e 0xb940b182990512 0x35619d83410bd2) (w 0x7a4076807b017d 0xbb4309802d0036 0x11dc1db8243082e 0x4bc2358451089a)) (q (w 0x105423685c10dde 0xd5c23a85db08e6 0x104c0bf840d063a 0x85410c821b03aa) (w 0x6e00680090426 0x6c1a0832701a9 0x176c22681d50436 0x1bbc239841508ea)))) (q (q (q (w 0xc741ab846d0b82 0x854209817f081a 0x6e00482190426 0x2fe317811f0e11) (w 0x47c1ae82a501a5 0x1bbc31d836d0676 0x11342e084150d1e 0xd4c18e846d08e6)) (q (w 0x35600480e681a7 0x84c10a801b0779 0x94a00dc0090432 0x39e101820900ba) (w 0x1064186801b0809 0x155c0bf82bd0152 0x104c0f081df01ce 0x2410982150432))) (q (q (w 0x35412d800d07e2 0x101406985568037 0x814104823f061a 0x103400a80b900be) (w 0x9b400d86a1056a 0x6440f081df03aa 0x2406a800d07e2 0x5618682fa801b)) (q (w 0x104a006c00d082d 0x84c10a82190002 0x118c006840b0012 0x2410982150432) (w 0x154c00a8592801b 0x9a4142835108da 0x5fc20680050816 0x104c0ef821b0aae)))))) (q (q (q (q (q (w 0x2410982150432 0x441024005801a 0xaf428c8041008e 0x9b420c8077016a) (w 0x7840ef82190c92 0x420583f10426 0xd94002800d086e 0x86410982150826)) (q (w 0x4205868d0012 0x84c10a82190826 0x18a420840058012 0x17040028405063a) (w 0x864231835708da 0x160048213042a 0x155c00082690815 0x104c0ef8005050a))) (q (q (w 0x2410982150432 0x10340bf8462800b 0x85410c8413000a 0x9da002c0090426) (w 0x2b4136400d868a 0xbb40b586768023 0x2e0058004802b 0x6e12783670026)) (q (w 0x11e1b685d90c35 0x2b62fa85c10865 0x166205cc3f50c35 0x113a069c5b10876) (w 0x3562cc85a105da 0x16c2073c155088d 0x15fc2b7801f063a 0xf940e340ed8b5e)))) (q (q (q (w 0xe140fc83eb00de 0x7440d6816507ba 0xac0a38141008a 0xd3408a855d0b52) (w 0xf4c1db83fd030a 0xd5423585bf08ee 0x16bc07385af0afe 0x71c26585ca8057)) (q (w 0xe140fc83eb018a 0x74c0e6816107ba 0x2b4044822501ce 0x14f40c6818b0332) (w 0x1664015852f0256 0x4542ae85a901da 0x11dc1cc83fd08da 0x16c41aa846b0b7e))) (q (q (w 0x16bc2bf856f003e 0x11b42e0834706d2 0x15bc00f85b106aa 0x16ba015c5af0afe) (w 0x34a022c185088e 0x1134022852f0256 0x14f41aa846d0b82 0x7c08a802b0d6a)) (q (w 0xae2d7857f0ade 0x9ca022c1af00e9 0xf742f584cb03ea 0x16840aa82250522) (w 0xd1c1a683690c2a 0x11b42e0855d0b52 0x1be1aa846b0b7e 0x1b8409280450821))))) (q (q (q (q (w 0x1ad429e81270252 0x35c27e866300de 0xac26381150352 0x7340b081b901de) (w 0x111c1aa847707fa 0x15fc2b7801f0b62 0x1162d7871d0b5e 0x11d42ed83a505c1)) (q (w 0xa1415a858d06aa 0x8dc0f180d480df 0x45403780a90d36 0x16bc2b7802b098e) (w 0x482015c04509be 0x11dc23683990b82 0x460f88010808b 0x1be10882170579))) (q (q (w 0xa1414e84cf04d5 0x29406e407584b6 0xcf409980f6814b 0x173420a86350cce) (w 0xfe416982db08a2 0x70c0e885cf07e6 0x54c34740d3830a 0x53a06ac3210c9e)) (q (w 0x1aec27240d787b6 0x14f41a8847707fa 0x17041ec40ed8a76 0xb403f411f889a) (w 0x1512016c2ed02be 0x5ba03fc09f0912 0xb1c111409f845a 0x33c066840a8243)))) (q (q (q (w 0x2f40608386824b 0x6fc0dd832a817b 0x156400f853e824f 0x4be32a84ee8253) (w 0x5060e182d90b9d 0x15ea0a3c3590b59 0x17aa0a7c56b0052 0x7341b68161043e)) (q (w 0x57e33285ed03a6 0x58e0f38043070d 0x59615682b108c5 0x15920afc55f02bd) (w 0x2ac32a416b8052 0x5be0a982f68157 0x5e6014801f0acd 0x5fe12382c90cf9))) (q (q (w 0x1a3202bc0570149 0x112409040a5855a 0x9720c0c3b1076e 0x2641c3838f0b0e) (w 0xccc09983068133 0xfec2ed8120831b 0x57c173419187e6 0x7140ce808a82bf)) (q (w 0x6b616485bb0186 0x18ca0d7c01f02d5 0x13c002401d803a 0x3d202bc05701ba) (w 0x1b64116802f035a 0xb2421385bb05ca 0x11d42ed846b0b7e 0x11dc1db819d01b2)))))))) (q (q (q (q (q (q (q (w 0x12dc00084b881bb 0x676000856e81eb 0x55c0cc41ad8afe 0x6e636c81e482af) (w 0x15c20bcc1790ae9 0x6bc2b941c783da 0x7460c285fa835f 0x4ba0eac34706d1)) (q (w 0x7140b1412f8b9a 0x7560ea819483bf 0x67a055c0ab09e1 0xcb208dc11b0bea) (w 0x67e18e844d0b82 0x67a0f0c02909d9 0x170418e811f020e 0x4c007800a820f))) (q (q (w 0x3e15782b70017 0x4e378847d0a9d 0x2ca039c1f100e5 0x30c06e40b38576) (w 0x11ac2df81c506aa 0x3b206ec2c906aa 0x18c0ca40b5816a 0x7340e9816102d2)) (q (w 0xd74144839080c7 0x169c00f8568823f 0xda40a9870882d3 0x3b2073c0e703a6) (w 0x2bc07641538342 0x26e04d80ec815f 0x3b2051c0a301d9 0x69407640b7816e)))) (q (q (q (w 0x6860d380ec833f 0x3b2095c12b01d9 0x56407641a58c92 0x5460a880ec82b3) (w 0x3b20d3c52701d9 0x1a9c07641e58bae 0x7b629980ec83d3 0x3b20f8c5c701d9)) (q (w 0x1abc076412d825a 0x40e08180ec83ef 0x3b2101c67101d9 0x840cc40ed83fa) (w 0x11dc1cc846d012a 0x25600f81368043 0x155a09bc1e109d5 0x18720f0c04b0d52))) (q (q (w 0x11e430d41fd87ea 0x6e125801a8423 0x80c2ab80b704d9 0x16fc1d981de8427) (w 0x65c0efc3f307ee 0xa2c16383db07d2 0x20c09141978536 0x13dc1cb8043070e)) (q (w 0x8d40b981e7037a 0x65c0c88181039a 0x1e40914083858e 0x15540ef861a80f3) (w 0x17d42e081d48247 0x5be0aa816e8303 0x15fa0cbc2cb0bd5 0x77e276857b0942))))) (q (q (q (q (w 0x84210ac0a90d2d 0x2b41fa4217853a 0x5fc27d40ad8306 0x5fe2be84a70b16) (w 0x65408c834b0319 0x16140d94117822e 0x8ca08cc5250b06 0xa741c9417582ea)) (q (w 0x5e408b8522831b 0x1524129806f003e 0x11dc1cc823f044e 0x11cc20a846b08a2) (w 0x6342be411786a6 0x129a0d9c57109aa 0xd4c23683930c02 0x8140fd800f0232))) (q (q (w 0x45e0138285022e 0xac41b385210015 0x13c34681ef014a 0x2e008868b000a) (w 0x132210cc24d0a41 0xb8416484fb031a 0x86400781b30232 0xd4c23684750bb6)) (q (w 0xa1403b80f9022e 0x532013c04f004e 0x9a034c0e300d2 0x2c34b81a501c2) (w 0x1a34008868b000a 0x1a2013c1ef042a 0xec01e82530352 0x6d4104806f044e)))) (q (q (q (w 0x2c027830d01fa 0x1a34008868b000a 0x16b201dc1ef042a 0x136c2c4800f042e) (w 0x5d4030400f8a5a 0x112422183bb082a 0x13e42d182c905c6 0x3c115824d094a)) (q (w 0x16242ce84db0a5a 0x1dc0d280f9047e 0x9c2bd82850d2e 0x7bc10a868d0016) (w 0x7ec007403d8076 0x9c01d803d040a 0x1a2c002804f0016 0x4410a81ef034a))) (q (q (w 0x3e346869700ee 0x461ac86f309d9 0x7a40f880a30aad 0xee0508696804f) (w 0x129418d82ff0159 0x7fc29681e1008e 0x16b417d8201061a 0x7bc14282b90576)) (q (w 0xee0f782690076 0xee01d80b50d2d 0xfec30d861d0d91 0x10404280db076a) (w 0x3c261803b09b6 0x14b40288026807b 0x19c0798086804f 0xecc1d185db0c1a)))))) (q (q (q (q (q (w 0x6141fb83f907f6 0x262027c61d048e 0x79c06d804303b2 0xfdc1fd83b30bb6) (w 0x12c2ab806b0c36 0x9c02784a500a6 0x1042d1855504b6 0x3c261803b09b6)) (q (w 0x1872013c57b007a 0x6c201ec38307f2 0x60c02383f503ae 0x8ac01e81450266) (w 0xa1415981650b5a 0x1042ce81870aaa 0x129434680270b12 0x8c36580050096))) (q (q (w 0xe4c0fe40238d2e 0xa1400784c3010a 0x136c35085ad04d2 0x7bc01182030076) (w 0x1b2201ec0270b12 0x130c042803d0422 0x16b41348285001e 0x80c01d84db0d42)) (q (w 0x9c2c481ef0046 0x5940fd82128047 0x7bc052801b040a 0x1f4222401b8046) (w 0x4ac0364023850a 0x14b40c28022804f 0x15ec00d80270b12 0x4cc37a401b8d1a)))) (q (q (q (w 0x121c1858399026a 0xd6c1c9836b08a6 0x19840cb4023865e 0x111c14c828902aa) (w 0xd6c328836900ca 0x11ac2e6847707fa 0x9e1aa84750bb6 0x14b427184a10a5d)) (q (w 0xde01b82cc8077 0x1b5201ec6c30a89 0x1bc410e86eb0382 0x11ac2e6832f0ca6) (w 0xd6c23685c10c5e 0x12e0fb803a808f 0x13e2b780290afd 0x170423b83fd02bd))) (q (q (w 0x14623a85db08da 0x54a029c12b0075 0x13401d40618136 0x13b404a84f8809b) (w 0xa4094406789f6 0x1ae014816880d3 0x34a032c35b00c9 0xc3401d406d865e)) (q (w 0x16602c803a80df 0xea02ec05d0075 0x15401d405f80be 0x1f60d4803a80ab) (w 0xea043c19f0075 0x4ec01d40958272 0xee0a4803a8133 0xc3a04dc13d0221))))) (q (q (q (q (w 0x11bc01340a1827a 0x12542f240a586aa 0x128427d40ad8862 0x2540b681a2816b) (w 0x124c22c801c81a7 0x1e0038072803b 0x178c07180cf0009 0x131400f84b680e7)) (q (w 0x36e0238356819f 0x1ca070c1cf0b01 0x4bc235407381ca 0x3ce029815281cb) (w 0x71c2c580e506a9 0x2bc014856281cb 0x4461a8858881fb 0x44423b83fd0295))) (q (q (w 0x64a088c4ef037e 0x11ac1cc84510c0a 0x158a08bc35708ee 0x16042c48001001e) (w 0xdb40f1863c8233 0xc742e082ef01c2 0x11b4000856301fa 0x71c2c5811906a2)) (q (w 0x81c2c140e18b12 0x2fc110835d0bd6 0x384340836d06d2 0xe6408885850a8e) (w 0x11ac228844d08ee 0xd4423685c10dde 0x71c2c58119063a 0x15400240bf8b12)))) (q (q (q (w 0x2fc2b84055809a 0x640608048817f 0xe6428c81990baa 0x45a00cc35308ee) (w 0x183c084865f005e 0x2240fc80bd005a 0xf0c1e5801900f6 0x6ec38c83dd0742)) (q (w 0x11ac2288477076e 0x50a00cc16106a6 0xb60ad819502fa 0x2f612082c505c9) (w 0xea00cc1890031 0x72020c1710082 0xc840b080c9006e 0x1a7421f85db06c6))) (q (q (w 0xb942ef80b1007e 0x240a8403f865e 0x2600482628163 0x16ca04ec09d00a9) (w 0xf400e8345085e 0x2b200ec2c703ea 0xcbc26184f90b4a 0xf62bd859d0b5e)) (q (w 0x43a02ac0cd00a9 0x1cc08284a50312 0x17c03e857b0b5e 0x53c01e80970b12) (w 0x306159814e815b 0xd1c00581ab0b29 0xa40e185790ad6 0x162401e84f905b2))))))) (q (q (q (q (q (w 0x61c2bd85af012e 0x15a064c0ad094a 0x2cc09880a908f6 0x46c05c4057829e) (w 0x53c060800b0b2a 0xf404b8589015a 0x7cc011859c8153 0x17f413281e3040a)) (q (w 0x95404982a307ce 0x119c2ca800b0ad6 0x155426d80a90b5a 0x15ec2d780ad0b46) (w 0x16c04b858904a2 0x16b2005c03d0192 0x13e2011c03d00ae 0x2b4005802303a2))) (q (q (w 0x324082857b0b5e 0x2e01e80970b12 0x8e262800f0b2d 0xf6082805900e5) (w 0x47a02bc1b905c1 0x5e42cf40598582 0x16f4048819880b7 0xc1401b83068123)) (q (w 0x72c0bb83350127 0x1362016c34b005a 0xd1c31d800b014e 0xf942784097832a) (w 0x2b630e84988153 0x1612059c001019d 0x75205cc3130d66 0x142400540c182ae)))) (q (q (q (w 0x33603585768193 0x386005801f0021 0x38407ec4a1026d 0x7c2bf40e18016) (w 0x13e070804f0016 0x16c402780b50015 0x1534052404f809e 0xd5423685c10e0e)) (q (w 0x2d62d0800b009e 0x9a070c06f0d31 0x2c383803109ce 0x38418e8598804f) (w 0x1b9c37781150636 0x11b42e084770732 0xc6005856f06aa 0xc40a180190015))) (q (q (w 0x39c0b080270a86 0xe240e68707088e 0x11dc1cc83fd009e 0x2d41aa846d0b82) (w 0x2e405240198016 0x17342df82df031e 0x9e005835508d6 0xb92018c299036d)) (q (w 0x30204fc2c5013e 0x11b42e084770732 0xd2404080d8814b 0x22c10587010dda) (w 0xedc14c82890062 0x27c03d808908ee 0x16fc22884750bb6 0x1c1c005835508d6))))) (q (q (q (q (w 0x2c1aa846d0b82 0x76c0ee839a8063 0x56c2f6835f0062 0x3740b081430316) (w 0x734383844701ce 0xe642e08019004e 0x11dc236846b07fa 0x13c00580b506aa)) (q (w 0xb5c01983688033 0xc0178279001a 0x5dc093839d0092 0x5c22380e7039a) (w 0x198c1f280c301e2 0x16fc1cc83b70dae 0x11b42e0870708d6 0xd5423b83fd0c3a))) (q (q (w 0x3140f540038016 0xb3c12b819b04e6 0x84048400d841a 0x100c00682a7011a) (w 0x18bc053832307fe 0x18fc2a786df00e2 0xe641fe835b00ca 0x11ac2e685bf08ee)) (q (w 0xd5423685c10e0e 0x196c27840178016 0x132415a869b04de 0x8623685c1089a) (w 0xc7408a80e10151 0x1dc0c081990636 0x11b41cc83b70042 0x42b7835508ee)))) (q (q (q (w 0x25a010c0030016 0xe6401080ef010a 0xd5423685c108ee 0xc00b84ef0016) (w 0x11442a08046802f 0x11b42e0870708d6 0xad434d84f08043 0x174037815c804f)) (q (w 0x41c01380ad09ae 0x11dc1fe846d00ee 0x2940168194804f 0xe641fe818102b6) (w 0x1c1c235845108ee 0x9a016c46d0b82 0x15bc01684ef010a 0xd5400b80010042))) (q (w 0x13c00c80030016 0x13b4250800a8007 0x83c2cc40178006 0x15bc15a869b04de) (w 0x13c005801709be 0x15c4042808d00ee 0xcc0030032 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8120885333),(1,47832312905753),(2,9798992004),(3,127557644124293),(4,66498779220526458886750340),(5,983093),(6,103375185426200086941720601),(7,15369674905),(8,8523817046),(9,572025879065829470),(10,1612464595372122159),(11,69822545461273),(12,29139742695445),(13,125908376551476),(14,4685936921015692746831),(15,139102516093015),(17,1135024212408041496),(20,712789),(21,11073994836),(26,8456429653),(27,32039153918680209994088487),(28,5839167518),(29,6789194543930004275240),(30,8301994201055266742312),(31,314468810313190573576662155304),(32,6789149506826500636681),(33,1261055727171215367),(34,113949818819361076144414740),(37,125906698272808),(38,84121834545192),(39,1015861),(40,113945870621596974534213698),(41,125905154768936),(42,84122774085672),(43,58488547095799759462919609156178034716),(44,68725987041367),(45,8322490470),(47,10268778536),(48,828752501658509364),(49,6491133676272589314955955927425044),(51,1015838),(52,68177841807427),(53,68177841971287),(54,4685936921013611995167),(55,15638241320),(57,959367886438342792),(58,7859002094869243732020),(60,423386195674996755),(62,12416393256),(63,4685936921015491280927),(65,2576128492271973256361501207535641),(67,12415565864),(71,4685936921015491215398),(73,7261375016956275485885103471951912),(74,11745419304),(76,11208286248),(77,1026915284114505769),(78,959350843269783592),(79,108211848903624906580353103),(80,15638233129),(81,117107988783156),(82,1697925782552551444),(85,1026890542418264151),(87,117108257234996),(88,139100905914420),(89,684615321202122776),(91,117107988668468),(93,6788973842805157511255),(94,193520556761167),(95,15033639008),(99,15237839337041427152983),(100,434217),(101,69826169782320),(102,8322490475),(103,5608368711287790272536),(105,828759649960509480),(106,13578406989543475290157),(107,96718751519596099962241090),(109,38388007003776739625852994),(114,1008876143640313943),(118,117108995465268),(121,1031425479670136872),(122,116558434082840),(123,32946955232168386186657838),(124,67),(126,14228119673),(129,1139527816062410804),(131,1878118152534990949),(133,202317522370605),(134,1720444883556818975),(137,8412287321291396669465),(142,10920927381589449711621),(144,15238595941778422685775),(145,119990315238715832362311705),(146,954847243776589908),(150,125904350126132),(159,4686036001307275018281),(160,572017631654445087),(163,25234997372),(169,101166076821556),(172,101166680801332),(177,983009019209995691254937231378),(181,125358553464919),(183,1603336999258169389),(185,175930383654953),(191,1135030261064368249),(192,1878069771338424340),(200,1445725305884565583),(206,116556689252439),(208,12416393268),(211,1026922426577354792),(214,14228111481),(215,139103522725988),(226,1540282755445891091),(228,13909417048110218911785),(236,193520556679197),(239,86),(242,120960574496820),(246,1153060607123234868),(259,1612345298226176079),(284,1585320401255981085),(303,1720444883556851799),(353,1585336894333083677),(396,954832948111769641),(404,1769950938648330244),(439,1720444883154198590),(459,1783483730447679532),(460,3547445),(470,101166210342935),(473,3449113),(475,3547417),(479,3547423),(489,3547433),(500,14610298737421724516418),(510,3547457),(522,3481969),(546,53332622934064),(547,991280),(550,3416421),(552,3383655),(590,991294),(644,991273),(648,991249),(651,8523808831),(652,66522131365896),(677,25503432811),(679,208915733127269),(700,69827176415294),(730,120960574496901),(735,3383639),(736,3416445),(737,4612235516962065334364),(742,3383679),(746,66522131382292),(749,3514721),(757,262470492037476332793191841836),(781,2621481),(789,68727664902206),(803,116556756279380),(843,15369674900),(853,4686036004055785652309),(876,193520556818509),(885,210015244632123)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2735972,get4 s2735972 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2735972 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x65419a834b0125 0x6ec1cc818108a2 0x11b423580a502ee 0xd4c223849d08ee) (w 0x2c2bb84ed0b42 0x13c0018019002e 0x5e25c80038192 0xc7408380770301)) (q (w 0x11403b86968033 0x3d400c84bd03de 0x11b40018001019e 0x86005801706a6) (w 0x8403780190979 0x4067835308da 0xc005801701ea 0x128a000c00b0a12))) (q (q (w 0xd4c23680190a22 0x5e28884a68007 0x406f809d01c5 0x66000807300aa) (w 0x16d403180770011 0x3e402882850532 0x11dc1cc83fd0002 0x17042ed854b017a)) (q (w 0xd5402c846d08ea 0x1f4005805f003e 0x3c00140098002 0x2405f807d007a) (w 0x5fa001c0010016 0x2600580010202 0x5bc2f581bb09f5 0x8e422381cd03b2)))) (q (q (q (w 0xb7c04f800909ba 0x11b422682ed01f2 0x5423a85db0b7e 0x114402d847707fa) (w 0x2c00f835308d6 0x2fc01e80168013 0x8c03e80190012 0x40688003019a)) (q (w 0x15fc000c00b003e 0x6000800b0022 0x407e800b033a 0x3f42bf40038016) (w 0x32400580010006 0x7bc03782fc8003 0x1752001c00100a6 0x1462004c49d075a))) (q (q (w 0xff404381d30082 0x2e000835508ee 0x11dc1fe861b0005 0xe000801b06b2) (w 0x28a007c00102a5 0x405b40178002 0x6e00081588033 0x69a010c0010161)) (q (w 0x40f640238002 0xb6000812c804f 0x3b2017c00100e9 0x408140318002) (w 0xf600081a08067 0x14a020c001015d 0x40f240458002 0x1260008086808f))))) (q (q (q (q (w 0x12a027c00100c1 0x4079404b8002 0xb402780048003 0xea027c049008a) (w 0x13c092804d01a6 0x1240228003005a 0x2425b402d812a 0x8404a856b005a)) (q (w 0x12400080770096 0x36c2b740018006 0x158429f85690ad6 0xc000856d0ace) (w 0x401481de8003 0x50401486468003 0x40c281df0006 0xc01a856e8003))) (q (q (w 0x13b4000c00103be 0xc00084ea8013 0xc00080388007 0x6400240018012) (w 0x442bd4003802e 0x26000858e800b 0xa402b816307d1 0x20c22240118db2)) (q (w 0xe5a00bc2c702f6 0x15e200cc1c1037a 0xdbc008402186c6 0x6442e683b30bb6) (w 0x5cc1f983f707f6 0xb1c03c8021072e 0x48c00b8019002e 0x5e2d18555058e)))) (q (q (q (w 0x165a00cc0b30985 0x860008595035e 0x16b4016c0bb00b5 0xb0c06b40358092) (w 0x7412183f3087e 0x124163803f018e 0x15542d184db0b3a 0xb1c01a801f004e)) (q (w 0x76002802106fe 0x9400080a1000d 0xc401e801b0136 0x1e00080190082) (w 0x44204825f0019 0x4740e281210652 0x16fc2e685db0086 0x11ac23a83b707a6))) (q (q (w 0x842ac814708ee 0x3616381850196 0x7c013801709b5 0xdfc00e8007001a) (w 0x1240164007800a 0xa4003856b0632 0x2ea003c005058e 0xb1c2ca80090046)) (q (w 0x17042a740098002 0x170a006c35908da 0xc7400684c3005e 0xd6c00282c70012) (w 0x44c2ca4009800e 0x4c2ce40118002 0xb1c0048011001a 0x1652004c007000a)))))) (q (q (q (q (w 0x1672008c0010a12 0xb1c008813f001a 0x2600380050012 0x5aa008c6ab0ad5) (w 0x3400840138002 0x1c0048013063a 0x394003c005058e 0x1e0038589000a)) (q (w 0x24a004c0010155 0xbb400a80d50dd6 0x1144236844d065e 0x11cc20a846b0b9a) (w 0x145c315401186a6 0x4e2ca831d06b6 0x97c37580f70391 0x173400a8011040e))) (q (q (w 0x11dc23583fd08a2 0x84035806906a6 0x4602d8005065e 0x3400880090009) (w 0x42c01b40098022 0x3ac074816701ee 0xefc20a80fb01fe 0x23c24a849103ea)) (q (w 0x1674197810d00fe 0x136c2ca85550b46 0x30c0e182d90066 0x13e415980470032) (w 0x16b4014856b0092 0x40028009000e 0x16740368066800b 0x2400285950aaa)))) (q (q (w 0x2400940058002 0x131c000c001000a 0x140158030800b 0x77c0ce800104b6) (w 0x26400540058002 0xac00780770006 0x14000825b0092 0x42d78001035a)) (w 0x85af0a12 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h27 h28 h30 h32 h36 h44 h52 h56 h58 h59 h64 h79 h91 h100 h108 h122 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2735972 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u100 Z1863 100),Z3632,(R u1 Z5 1)⟩,⟨Z469,(R u37 Z2287 37),Z3875,Z469⟩,⟨Z814,(R Z2593 u122 122),Z3984,Z814⟩,⟨(R u56 Z1198 56),Z3317,Z4133,(R u56 Z1198 56)⟩⟩,⟨⟨(R u1 Z45 1),(R u37 Z1910 37),Z3708,(R u1 Z45 1)⟩,⟨Z492,Z2347,Z3905,Z492⟩,⟨Z903,(R u56 Z2766 56),Z4021,Z903⟩,⟨(R (R Z1338 u89 89) u122 122),Z3353,(R (R Z4153 u115 115) u127 127),(R (R Z1338 u89 89) u122 122)⟩⟩,⟨⟨Z141,(R u56 Z2019 56),Z3759,Z141⟩,⟨Z517,Z2383,Z3934,Z517⟩,⟨(R (R Z1011 u28 28) u52 52),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z4082,(R (R Z1011 u28 28) u52 52)⟩,⟨(R u32 Z1562 32),Z3488,(R u32 Z1562 32),(R u32 Z1562 32)⟩⟩,⟨⟨Z261,(R (R Z2140 u44 44) u58 58),Z3829,Z261⟩,⟨(R Z615 u108 108),(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z3962 u79 79),(R Z615 u108 108)⟩,⟨(R u21 Z1131 21),(R u57 Z3117 57),(R Z4114 u107 107),(R u21 Z1131 21)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3561,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R u100 Z1868 100) u108 108),Z3644,(R u65 Z22 65)⟩,⟨Z473,Z2332,Z3880,Z473⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z2618 u52 52) u59 59),Z4000,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u56 (R u32 Z1202 32) 56),Z3322,(R Z4138 u124 124),(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨(R u1 Z89 1),(R u101 Z1939 101),Z3718,(R u1 Z89 1)⟩,⟨Z498,Z2353,(R Z3917 u127 127),Z498⟩,⟨Z923,Z2778,(R Z4027 u115 115),Z923⟩,⟨(R u91 Z1428 91),Z3424,(R Z4160 u127 127),(R u91 Z1428 91)⟩⟩,⟨⟨(R Z164 u36 36),(R Z2033 u36 36),Z3764,(R Z164 u36 36)⟩,⟨Z530,Z2389,(R Z3940 u79 79),Z530⟩,⟨Z1036,(R u57 Z2926 57),Z4086,Z1036⟩,⟨(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32),Z3500,(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32),(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32)⟩⟩,⟨⟨Z399,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3854,Z399⟩,⟨Z621,Z2477,(R Z3968 u79 79),Z621⟩,⟨(R u21 Z1142 21),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4118,(R u21 Z1142 21)⟩,⟨(R Z1734 u36 36),Z3570,(R Z1734 u36 36),(R Z1734 u36 36)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u101 Z1889 101),Z3661,(R u65 Z31 65)⟩,⟨Z477,Z2339,Z3884,Z477⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R u21 Z2710 21) 37),Z4007,(R u85 (R u65 Z862 65) 85)⟩,⟨Z1288,Z3328,Z4142,Z1288⟩⟩,⟨⟨(R u1 Z99 1),(R u37 Z1961 37),Z3724,(R u1 Z99 1)⟩,⟨Z502,Z2366,Z3922,Z502⟩,⟨Z936,(R u56 Z2812 56),Z4036,Z936⟩,⟨Z1533,Z3432,(R Z4167 u127 127),Z1533⟩⟩,⟨⟨(R u100 Z177 100),(R u100 Z2055 100),Z3784,(R u100 Z177 100)⟩,⟨Z565,Z2395,Z3948,Z565⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4091,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z3512,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64)⟩⟩,⟨⟨(R u1 Z420 1),Z2188,Z3861,(R u1 Z420 1)⟩,⟨Z678,Z2547,(R Z3973 u79 79),Z678⟩,⟨Z1182,(R (R Z3207 u122 122) u125 125),(R Z4124 u107 107),Z1182⟩,⟨(R u100 Z1753 100),Z3613,(R u100 Z1753 100),(R u100 Z1753 100)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u101 Z1898 101),Z3668,(R u1 Z38 1)⟩,⟨Z484,Z2343,Z3896,Z484⟩,⟨Z897,(R u101 (R u85 Z2736 85) 101),(R Z4015 u127 127),Z897⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z3339,(R Z4147 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u65 Z116 65),(R u37 Z1972 37),Z3749,(R u65 Z116 65)⟩,⟨Z506,Z2373,(R Z3930 u107 107),Z506⟩,⟨(R u91 Z967 91),(R u56 Z2875 56),(R Z4043 u115 115),(R u91 Z967 91)⟩,⟨Z1553,Z3449,Z1553,Z1553⟩⟩,⟨⟨Z184,(R u57 Z2080 57),Z3791,Z184⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z2401,(R Z3954 u115 115),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨(R u85 Z1107 85),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4099,(R u85 Z1107 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3521,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨Z460,(R (R Z2195 u44 44) u59 59),Z3866,Z460⟩,⟨Z743,(R (R Z2565 u52 52) u58 58),(R (R Z3978 u79 79) u124 124),Z743⟩,⟨(R u56 Z1192 56),(R (R Z3233 u59 59) u64 64),(R Z4128 u107 107),(R u56 Z1192 56)⟩,⟨(R Z1788 u36 36),Z3617,(R Z1788 u36 36),(R Z1788 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R u100 Z1865 100) u108 108),Z3635,(R u1 Z11 1)⟩,⟨Z470,(R u37 Z2290 37),Z3876,Z470⟩,⟨Z816,Z2606,Z3991,Z816⟩,⟨(R u32 Z1199 32),Z3318,(R Z4134 u115 115),(R u32 Z1199 32)⟩⟩,⟨⟨(R u65 Z63 65),(R u37 Z1911 37),Z3710,(R u65 Z63 65)⟩,⟨Z495,Z2348,Z3910,Z495⟩,⟨Z904,(R u56 Z2767 56),(R Z4024 u107 107),Z904⟩,⟨(R u91 (R Z1388 u89 89) 91),Z3395,(R Z4156 u124 124),(R u91 (R Z1388 u89 89) 91)⟩⟩,⟨⟨Z149,(R u56 Z2025 56),Z3761,Z149⟩,⟨Z519,Z2385,(R Z3937 u124 124),Z519⟩,⟨(R (R Z1013 u28 28) u52 52),(R u57 Z2923 57),(R Z4083 u107 107),(R (R Z1013 u28 28) u52 52)⟩,⟨(R u32 Z1563 32),Z3491,(R u32 Z1563 32),(R u32 Z1563 32)⟩⟩,⟨⟨Z262,(R (R Z2141 u44 44) u58 58),Z3830,Z262⟩,⟨(R Z616 u108 108),(R (R Z2459 u16 16) u64 64),(R Z3963 u79 79),(R Z616 u108 108)⟩,⟨(R u21 Z1133 21),(R u57 Z3118 57),Z4115,(R u21 Z1133 21)⟩,⟨Z1712,Z3564,Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R u100 Z1870 100) u108 108),Z3645,(R u65 Z23 65)⟩,⟨Z474,Z2333,Z3881,Z474⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z2619 u52 52) u59 59),Z4002,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u57 Z1242 57),Z3323,Z4139,(R u57 Z1242 57)⟩⟩,⟨⟨(R u1 Z90 1),Z1958,Z3719,(R u1 Z90 1)⟩,⟨Z499,Z2354,Z3918,Z499⟩,⟨Z924,(R Z2802 u120 120),Z4028,Z924⟩,⟨Z1434,Z3425,(R Z4161 u127 127),Z1434⟩⟩,⟨⟨(R u100 Z174 100),(R u100 Z2042 100),Z3775,(R u100 Z174 100)⟩,⟨(R Z533 u27 27),Z2390,Z3942,(R Z533 u27 27)⟩,⟨Z1039,(R u57 Z2927 57),Z4088,Z1039⟩,⟨(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z3501,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64)⟩⟩,⟨⟨Z406,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3858,Z406⟩,⟨Z622,(R Z2483 u108 108),(R Z3970 u79 79),Z622⟩,⟨(R u21 Z1144 21),(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z4121 u124 124),(R u21 Z1144 21)⟩,⟨(R Z1735 u36 36),Z3608,(R Z1735 u36 36),(R Z1735 u36 36)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u101 Z1890 101),Z3663,(R u65 Z32 65)⟩,⟨Z478,Z2340,Z3885,Z478⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R u21 Z2716 21) 37),(R Z4011 u124 124),(R u85 (R u65 Z868 65) 85)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z3331,Z4143,(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u1 Z102 1),(R u37 Z1969 37),Z3742,(R u1 Z102 1)⟩,⟨Z503,Z2367,Z3923,Z503⟩,⟨Z943,(R u56 Z2813 56),Z4037,Z943⟩,⟨Z1544,Z3434,Z1544,Z1544⟩⟩,⟨⟨(R u100 Z180 100),(R Z2061 u120 120),Z3786,(R u100 Z180 100)⟩,⟨(R (R Z587 u16 16) u44 44),Z2398,Z3950,(R (R Z587 u16 16) u44 44)⟩,⟨(R u21 Z1077 21),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4093,(R u21 Z1077 21)⟩,⟨(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),Z3515,(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z2191 u44 44) u59 59),Z3862,(R u65 Z434 65)⟩,⟨Z689,Z2560,(R (R Z3974 u79 79) u115 115),Z689⟩,⟨(R u32 Z1187 32),(R (R Z3209 u122 122) u125 125),(R Z4125 u107 107),(R u32 Z1187 32)⟩,⟨Z1765,Z3614,Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u101 (R Z1904 u69 69) 101),Z3670,(R u1 Z39 1)⟩,⟨Z488,Z2344,(R Z3897 u79 79),Z488⟩,⟨Z898,Z2753,(R Z4016 u127 127),Z898⟩,⟨Z1331,Z3341,(R Z4148 u115 115),Z1331⟩⟩,⟨⟨(R u65 Z129 65),(R u37 Z1974 37),Z3752,(R u65 Z129 65)⟩,⟨Z512,Z2374,Z3931,Z512⟩,⟨(R u91 Z970 91),(R (R u56 (R Z2880 u52 52) 56) u64 64),(R Z4047 u124 124),(R u91 Z970 91)⟩,⟨(R u32 Z1556 32),Z3458,(R u32 Z1556 32),(R u32 Z1556 32)⟩⟩,⟨⟨(R u100 Z185 100),Z2117,Z3816,(R u100 Z185 100)⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z2402,(R Z3958 u124 124),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨(R u85 Z1109 85),(R u57 Z3106 57),Z4100,(R u85 Z1109 85)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z3522,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨Z462,(R u37 Z2278 37),Z3868,Z462⟩,⟨(R Z747 u16 16),(R (R Z2588 u113 113) u122 122),(R Z3979 u79 79),(R Z747 u16 16)⟩,⟨(R u32 Z1193 32),(R (R Z3234 u59 59) u64 64),(R (R Z4130 u107 107) u124 124),(R u32 Z1193 32)⟩,⟨(R u100 Z1798 100),Z3618,(R u100 Z1798 100),(R u100 Z1798 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R u100 Z1866 100) u108 108),Z3639,(R (R u1 Z18 1) u5 5)⟩,⟨Z471,Z2329,Z3878,Z471⟩,⟨Z821,(R (R Z2615 u52 52) u59 59),Z3996,Z821⟩,⟨(R u56 (R u32 Z1200 32) 56),Z3319,Z4135,(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨(R u65 Z64 65),(R u37 Z1913 37),Z3713,(R u65 Z64 65)⟩,⟨Z496,Z2349,(R Z3915 u124 124),Z496⟩,⟨Z906,(R u56 Z2768 56),Z4025,Z906⟩,⟨(R u91 Z1422 91),Z3412,(R Z4157 u124 124),(R u91 Z1422 91)⟩⟩,⟨⟨Z155,Z2026,Z3762,Z155⟩,⟨Z521,Z2387,Z3938,Z521⟩,⟨(R (R Z1014 u28 28) u52 52),(R u57 Z2924 57),(R Z4084 u107 107),(R (R Z1014 u28 28) u52 52)⟩,⟨Z1569,Z3495,Z1569,Z1569⟩⟩,⟨⟨(R (R Z350 u69 69) u79 79),(R Z2142 u58 58),Z3833,(R (R Z350 u69 69) u79 79)⟩,⟨(R Z617 u108 108),(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z3964 u79 79),(R Z617 u108 108)⟩,⟨(R u21 Z1140 21),Z3158,Z4116,(R u21 Z1140 21)⟩,⟨Z1729,Z3566,Z1729,Z1729⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u37 Z1879 37),Z3649,(R u65 Z26 65)⟩,⟨Z475,Z2335,Z3882,Z475⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z2689 100),(R Z4003 u115 115),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u57 Z1245 57),Z3325,(R Z4140 u127 127),(R u57 Z1245 57)⟩⟩,⟨⟨(R u1 Z91 1),(R u37 Z1959 37),Z3721,(R u1 Z91 1)⟩,⟨Z500,Z2356,(R Z3919 u79 79),Z500⟩,⟨Z929,(R Z2803 u120 120),(R Z4031 u124 124),Z929⟩,⟨(R u21 Z1458 21),Z3427,(R Z4165 u124 124),(R u21 Z1458 21)⟩⟩,⟨⟨Z175,(R u100 Z2044 100),Z3776,Z175⟩,⟨(R u91 Z541 91),Z2392,Z3943,(R u91 Z541 91)⟩,⟨Z1040,(R u57 Z2928 57),(R Z4089 u115 115),Z1040⟩,⟨(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),Z3505,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3859,(R u1 Z408 1)⟩,⟨(R Z643 u5 5),(R u57 Z2490 57),(R (R Z3971 u79 79) u107 107),(R Z643 u5 5)⟩,⟨(R u85 Z1157 85),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4122,(R u85 Z1157 85)⟩,⟨(R u100 Z1749 100),Z3610,(R u100 Z1749 100),(R u100 Z1749 100)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u101 Z1894 101),Z3665,(R (R u65 Z34 65) u69 69)⟩,⟨Z479,Z2341,Z3886,Z479⟩,⟨Z883,(R u37 (R u21 Z2719 21) 37),(R Z4012 u124 124),Z883⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z3333,(R Z4145 u124 124),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u1 Z103 1),(R u37 Z1970 37),Z3746,(R u1 Z103 1)⟩,⟨Z504,Z2368,Z3927,Z504⟩,⟨Z946,(R u56 Z2863 56),Z4039,Z946⟩,⟨Z1545,Z3437,Z1545,Z1545⟩⟩,⟨⟨Z181,(R u57 Z2067 57),Z3787,Z181⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z2399,(R Z3951 u107 107),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨(R u21 Z1080 21),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z4097 u124 124),(R u21 Z1080 21)⟩,⟨Z1659,Z3517,Z1659,Z1659⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R (R Z2193 u44 44) u59 59),Z3863,(R (R Z455 u89 89) u105 105)⟩,⟨(R (R Z694 u16 16) u30 30),(R (R Z2562 u52 52) u58 58),(R Z3975 u79 79),(R (R Z694 u16 16) u30 30)⟩,⟨(R u56 Z1189 56),Z3231,(R (R Z4126 u107 107) u115 115),(R u56 Z1189 56)⟩,⟨Z1782,Z3615,Z1782,Z1782⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u37 Z1907 37),Z3690,(R u1 Z43 1)⟩,⟨Z489,Z2345,Z3899,Z489⟩,⟨Z899,(R u56 Z2764 56),Z4017,Z899⟩,⟨(R (R Z1336 u89 89) u122 122),Z3351,(R (R Z4151 u115 115) u124 124),(R (R Z1336 u89 89) u122 122)⟩⟩,⟨⟨(R u65 Z130 65),(R u101 Z1985 101),Z3756,(R u65 Z130 65)⟩,⟨Z513,Z2379,Z3932,Z513⟩,⟨Z989,(R (R u56 (R Z2881 u52 52) 56) u64 64),(R Z4049 u127 127),Z989⟩,⟨(R u32 Z1557 32),Z3460,(R u32 Z1557 32),(R u32 Z1557 32)⟩⟩,⟨⟨(R u100 Z186 100),Z2135,Z3823,(R u100 Z186 100)⟩,⟨(R Z613 u108 108),Z2406,Z3959,(R Z613 u108 108)⟩,⟨Z1129,(R u57 Z3111 57),(R Z4101 u127 127),Z1129⟩,⟨(R u37 (R u1 Z1678 1) 37),Z3524,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨Z463,(R u37 Z2284 37),Z3873,Z463⟩,⟨(R Z748 u16 16),(R (R Z2591 u113 113) u122 122),(R (R Z3980 u79 79) u127 127),(R Z748 u16 16)⟩,⟨(R u32 Z1196 32),(R (R Z3236 u59 59) u64 64),(R Z4131 u107 107),(R u32 Z1196 32)⟩,⟨(R (R Z1817 u107 107) u115 115),Z3619,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u100 Z1867 100),Z3641,(R u65 Z19 65)⟩,⟨Z472,Z2330,Z3879,Z472⟩,⟨(R (R Z827 u79 79) u96 96),(R (R Z2616 u52 52) u59 59),(R Z3998 u107 107),(R (R Z827 u79 79) u96 96)⟩,⟨(R u56 Z1201 56),Z3321,Z4136,(R u56 Z1201 56)⟩⟩,⟨⟨Z88,(R u101 Z1933 101),Z3716,Z88⟩,⟨Z497,Z2351,Z3916,Z497⟩,⟨Z920,Z2771,Z4026,Z920⟩,⟨(R u91 Z1423 91),Z3417,Z4158,(R u91 Z1423 91)⟩⟩,⟨⟨Z158,(R u56 Z2031 56),Z3763,Z158⟩,⟨Z525,Z2388,(R Z3939 u127 127),Z525⟩,⟨(R (R Z1015 u28 28) u52 52),(R u57 Z2925 57),Z4085,(R (R Z1015 u28 28) u52 52)⟩,⟨(R Z1579 u27 27),Z3496,(R Z1579 u27 27),(R Z1579 u27 27)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z2143 u44 44) u58 58),Z3835,(R Z379 u16 16)⟩,⟨Z619,(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z3967 u79 79),Z619⟩,⟨(R u21 Z1141 21),(R (R Z3179 u58 58) u64 64),(R Z4117 u115 115),(R u21 Z1141 21)⟩,⟨Z1732,Z3569,Z1732,Z1732⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u37 (R Z1888 u5 5) 37),Z3651,(R u65 Z27 65)⟩,⟨Z476,Z2336,Z3883,Z476⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R Z2695 u115 115) u120 120) u124 124),(R Z4004 u115 115),(R u21 (R u1 Z849 1) 21)⟩,⟨(R Z1256 u27 27),Z3327,(R Z4141 u115 115),(R Z1256 u27 27)⟩⟩,⟨⟨(R u1 Z92 1),(R u37 Z1960 37),Z3722,(R u1 Z92 1)⟩,⟨Z501,Z2361,Z3921,Z501⟩,⟨Z932,(R u56 Z2811 56),(R Z4033 u127 127),Z932⟩,⟨(R u85 Z1481 85),Z3430,(R (R Z4166 u124 124) u127 127),(R u85 Z1481 85)⟩⟩,⟨⟨(R u100 Z176 100),(R u100 Z2048 100),Z3780,(R u100 Z176 100)⟩,⟨(R u91 Z546 91),Z2394,Z3944,(R u91 Z546 91)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4090 u115 115),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),Z3506,(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z2169 u108 108) u122 122),Z3860,(R u1 Z414 1)⟩,⟨Z671,Z2541,(R Z3972 u79 79),Z671⟩,⟨(R u85 Z1169 85),(R (R Z3206 u122 122) u125 125),(R Z4123 u127 127),(R u85 Z1169 85)⟩,⟨(R u100 Z1752 100),Z3612,(R u100 Z1752 100),(R u100 Z1752 100)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u101 Z1895 101),Z3666,(R u1 Z37 1)⟩,⟨Z480,Z2342,Z3895,Z480⟩,⟨Z894,(R u37 (R u21 Z2720 21) 37),Z4014,Z894⟩,⟨(R (R Z1312 u28 28) u58 58),Z3337,Z4146,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z104 1),(R u37 Z1971 37),Z3747,(R u1 Z104 1)⟩,⟨Z505,Z2372,Z3929,Z505⟩,⟨(R Z957 u27 27),(R u56 Z2869 56),Z4042,(R Z957 u27 27)⟩,⟨(R Z1550 u96 96),Z3439,(R Z1550 u96 96),(R Z1550 u96 96)⟩⟩,⟨⟨(R u100 Z182 100),(R u57 Z2076 57),Z3789,(R u100 Z182 100)⟩,⟨(R (R Z589 u28 28) u44 44),Z2400,Z3953,(R (R Z589 u28 28) u44 44)⟩,⟨(R u21 Z1083 21),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R Z4098 u124 124),(R u21 Z1083 21)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3519,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨Z459,(R (R Z2194 u44 44) u59 59),Z3864,Z459⟩,⟨(R (R Z697 u16 16) u30 30),(R (R Z2563 u52 52) u58 58),(R Z3976 u79 79),(R (R Z697 u16 16) u30 30)⟩,⟨(R u56 (R u32 Z1191 32) 56),(R (R Z3232 u59 59) u64 64),(R Z4127 u107 107),(R u56 (R u32 Z1191 32) 56)⟩,⟨Z1785,Z3616,Z1785,Z1785⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u37 Z1908 37),Z3707,(R u1 Z44 1)⟩,⟨Z491,Z2346,Z3900,Z491⟩,⟨Z901,(R u56 Z2765 56),Z4020,Z901⟩,⟨(R (R Z1337 u89 89) u122 122),Z3352,(R Z4152 u115 115),(R (R Z1337 u89 89) u122 122)⟩⟩,⟨⟨Z139,Z2011,Z3758,Z139⟩,⟨Z516,Z2382,(R Z3933 u115 115),Z516⟩,⟨Z990,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z4081,Z990⟩,⟨(R u32 Z1561 32),Z3467,(R u32 Z1561 32),(R u32 Z1561 32)⟩⟩,⟨⟨(R u100 Z187 100),(R (R Z2138 u44 44) u58 58),Z3826,(R u100 Z187 100)⟩,⟨(R Z614 u108 108),Z2435,(R Z3960 u127 127),(R Z614 u108 108)⟩,⟨(R u21 Z1130 21),(R u57 Z3112 57),(R Z4102 u127 127),(R u21 Z1130 21)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3560,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨Z465,(R u37 Z2285 37),Z3874,Z465⟩,⟨(R Z749 u16 16),(R (R Z2592 u113 113) u122 122),Z3982,(R Z749 u16 16)⟩,⟨(R u56 (R u32 Z1197 32) 56),(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),(R (R Z4132 u107 107) u127 127),(R u56 (R u32 Z1197 32) 56)⟩,⟨(R u100 Z1854 100),Z3620,(R u100 Z1854 100),(R u100 Z1854 100)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
