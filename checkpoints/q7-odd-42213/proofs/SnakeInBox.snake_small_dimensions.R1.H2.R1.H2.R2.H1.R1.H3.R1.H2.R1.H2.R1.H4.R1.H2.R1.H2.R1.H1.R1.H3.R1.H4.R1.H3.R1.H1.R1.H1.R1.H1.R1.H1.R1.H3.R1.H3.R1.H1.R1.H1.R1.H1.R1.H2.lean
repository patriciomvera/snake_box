import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2753252 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 846777897163571364) (lf 12913288357932669026382) (lf 3457353)) (node (lf 10134659219) (lf 6778691653) (lf 1892521) (lf 3539315)) (node (lf 2214830097) (lf 7449731087) (lf 1859795) (lf 125358687682646)) (node (lf 3288703013) (lf 999917878962176198) (lf 3293443) (lf 3288703013))) (node (node (lf 13221568645) (lf 855785096552530070) (lf 17114587343) (lf 3359063)) (node (lf 117110136283283) (lf 5839052807) (lf 139104396091621) (lf 3473791)) (node (lf 10773132750418941878276) (lf 62128917192783) (lf 16980599003) (lf 10773132750418941878276)) (node (lf 4228243495) (lf 1810525) (lf 3522845) (lf 4228243495))) (node (node (lf 13355786375) (lf 139100906021045) (lf 8302034753247350751392) (lf 3490145)) (node (lf 14429642887) (lf 180324605132808) (lf 69826438291503) (lf 1884262)) (node (lf 56628540153895) (lf 1080978823360118928) (lf 1139548160517701820) (lf 56628540153895)) (node (lf 3288703017) (lf 68725718491165) (lf 3244331) (lf 3288703017))) (node (node (lf 95118293082253) (lf 12819325111) (lf 15906676933) (lf 3539303)) (node (lf 8117288054694580748428) (lf 14832771277) (lf 1657386792662171696) (lf 131952670539816)) (node (lf 26940786663461) (lf 1531270608053633044) (lf 141304359002337) (lf 26940786663461)) (node (lf 3959873587) (lf 139103322218653) (lf 3350935) (lf 3959873587)))) (node (node (node (lf 9798992004) (lf 846777897163456660) (lf 123710025162959) (lf 3195211)) (node (lf 1220629) (lf 55531042021381) (lf 131956832239784) (lf 3219847)) (node (lf 10805813393) (lf 16040730831) (lf 2105561) (lf 131956428636256)) (node (lf 12685025453) (lf 999917328870719638) (lf 3449251) (lf 12685025453))) (node (node (lf 13221666949) (lf 101717107974313) (lf 53332555735073) (lf 3490135)) (node (lf 117110136283269) (lf 56630687883271) (lf 139104127590605) (lf 123154966773776)) (node (lf 99517145063557) (lf 7584096337) (lf 2072701) (lf 99517145063557)) (node (lf 12819243183) (lf 68725718605909) (lf 3326245) (lf 12819243183))) (node (node (lf 13355901063) (lf 139100905971869) (lf 9445746396616225063072) (lf 3342691)) (node (lf 10537361555) (lf 181425459019852) (lf 140203907735759) (lf 92369446043676)) (node (lf 10846928735012546469894) (lf 5704933395) (lf 1720444884832075870) (lf 10846928735012546469894)) (node (lf 7583703081) (lf 105181121531399715324264476) (lf 3391797) (lf 7583703081))) (node (node (lf 11745239183) (lf 140200551833775) (lf 1062975421309026468) (lf 3211631)) (node (lf 14966595735) (lf 13758931085) (lf 16175177937) (lf 125356540198966)) (node (lf 1333091880732508168) (lf 990910679573217476) (lf 17249050865) (lf 1333091880732508168)) (node (lf 12148170899) (lf 139103053652125) (lf 3473729) (lf 12148170899)))) (node (node (node (lf 4630585349) (lf 1396149973036711958) (lf 15101321423) (lf 3342667)) (node (lf 29139004465157) (lf 125907840311429) (lf 62129722662957) (lf 3441021)) (node (lf 1351717) (lf 13893165199) (lf 17181638840) (lf 138553766936676)) (node (lf 15906218149) (lf 15101272277) (lf 3383707) (lf 15906218149))) (node (node (lf 1543577607) (lf 101717040857256) (lf 1585320401457250336) (lf 3293533)) (node (lf 47832446984211) (lf 127008023044231) (lf 1080994217999302828) (lf 1277980)) (node (lf 125906229502117) (lf 132506252353743) (lf 208915598884956) (lf 125906229502117)) (node (lf 16040452263) (lf 68725987057749) (lf 3326247) (lf 16040452263))) (node (node (lf 2751537159) (lf 1135011022429847708) (lf 15436906723) (lf 3457381)) (node (lf 51129505521685) (lf 14631420108) (lf 140203773452463) (lf 123155772080156)) (node (lf 100616656707719) (lf 14698586323) (lf 14093884496544365527102) (lf 100616656707719)) (node (lf 132503030849681) (lf 139103053766869) (lf 3522869) (lf 132503030849681))) (node (node (lf 6493974569610265067656) (lf 21475344432) (lf 1612345298024710182) (lf 3408241)) (node (lf 12819030159) (lf 1695823) (lf 1007667) (lf 139650191573046)) (node (lf 385069) (lf 990910679573102740) (lf 1157564759124345056) (lf 385069)) (node (lf 29140480991253) (lf 1826911) (lf 3178821) (lf 29140480991253)))) (node (node (node (lf 4630814725) (lf 105015777091735) (lf 17114587355) (lf 3424597)) (node (lf 10182836931262867980292) (lf 1630279) (lf 68726792429613) (lf 3359103)) (node (lf 55528894308389) (lf 8781650092566125265038) (lf 8389615675) (lf 139653412798566)) (node (lf 1433647) (lf 8255168603) (lf 3211543) (lf 1433647))) (node (node (lf 4764917767) (lf 12685107355) (lf 141302345474257) (lf 3375457)) (node (lf 12282159251) (lf 5436399625) (lf 62129856897071) (lf 1736788)) (node (lf 1368103) (lf 123709085556881) (lf 141304224522429) (lf 1368103)) (node (lf 1450033) (lf 68725987057693) (lf 3457321) (lf 1450033))) (node (node (lf 92918464454791) (lf 4228309039) (lf 1603340847750594628) (lf 3408231)) (node (lf 88521223348365) (lf 6241755205) (lf 62129856946257) (lf 138548935098396)) (node (lf 127005875298439) (lf 1744981) (lf 1153061708313116862) (lf 127005875298439)) (node (lf 1466419) (lf 139103322218709) (lf 3473719) (lf 1466419))) (node (node (lf 7674638256168252850312) (lf 21475229728) (lf 15503777959) (lf 3506545)) (node (lf 999903581619568790) (lf 6375989319) (lf 1666398938913718322) (lf 126458065109076)) (node (lf 1532077) (lf 1540282755446358038) (lf 3219847) (lf 1532077)) (node (lf 1387137825643986964) (lf 69825498701911) (lf 3342663) (lf 1387137825643986964))))) (node (node (node (node (lf 1106053) (lf 846777897163571348) (lf 123710025195735) (lf 3490121)) (node (lf 14161191059) (lf 5704818693) (lf 1974501) (lf 3252619)) (node (lf 6509830173) (lf 100949364644900102929432590) (lf 1859763) (lf 126458199326806)) (node (lf 7315267629) (lf 999917878962176150) (lf 3326211) (lf 7315267629))) (node (node (lf 11074117765) (lf 828762948696850582) (lf 9371954918371161194702) (lf 3408215)) (node (lf 99516339626117) (lf 6912794631) (lf 139104396091597) (lf 3506559)) (node (lf 10773348923201055662084) (lf 6510223437) (lf 16980598971) (lf 10773348923201055662084)) (node (lf 7449468967) (lf 53332555817045) (lf 3326241) (lf 7449468967))) (node (node (lf 11208351879) (lf 139100906021021) (lf 9445746397716005191840) (lf 3514795)) (node (lf 14429905047) (lf 180325276237832) (lf 13503584177088541343790) (lf 1966192)) (node (lf 56627600613383) (lf 1728595) (lf 1153060608667254972) (lf 56627600613383)) (node (lf 62125695672361) (lf 105180088500219139439820828) (lf 3309867) (lf 62125695672361))) (node (node (lf 112710479126669) (lf 140200551866551) (lf 15906676901) (lf 3178861)) (node (lf 8117414157133615939732) (lf 15906513101) (lf 1657386792661942320) (lf 139649252048936)) (node (lf 22542605918217) (lf 12544200348022960848916) (lf 17249067249) (lf 22542605918217)) (node (lf 3691405331) (lf 139103053717709) (lf 3375425) (lf 3691405331)))) (node (node (node (lf 1089541) (lf 1499191) (lf 140202833862871) (lf 3244363)) (node (lf 29139004465171) (lf 11953940565911115702276) (lf 1941613) (lf 3375485)) (node (lf 15100813469) (lf 14027448463) (lf 2105529) (lf 139653010145376)) (node (lf 15906250925) (lf 123709622509781) (lf 3482023) (lf 15906250925))) (node (node (lf 13221798021) (lf 12416639157) (lf 1585320401457348688) (lf 3539287)) (node (lf 810733704834072708) (lf 12027736550504854511622) (lf 139104127590573) (lf 125353990062096)) (node (lf 125906229469349) (lf 6510223377) (lf 68727732019293) (lf 125906229469349)) (node (lf 11879702671) (lf 51133398294557) (lf 3211559) (lf 11879702671))) (node (node (lf 13356032135) (lf 139100905906333) (lf 1859683) (lf 3375461)) (node (lf 12550643867) (lf 1695949) (lf 140203907735727) (lf 100066027552796)) (node (lf 10847144907794660253702) (lf 6107619411) (lf 1720444884832075838) (lf 10847144907794660253702)) (node (lf 62125695639569) (lf 123709890978005) (lf 3424565) (lf 62125695639569))) (node (node (lf 13892722831) (lf 17114325175) (lf 1892455) (lf 3285391)) (node (lf 10403111055) (lf 15906611405) (lf 16175177905) (lf 126456051843126)) (node (lf 1333091880732491784) (lf 990910679573217428) (lf 17249050849) (lf 1333091880732491784)) (node (lf 12550856883) (lf 8265136760400524181660) (lf 3506497) (lf 12550856883)))) (node (node (node (lf 2483134469) (lf 1396146124410372118) (lf 17114603743) (lf 3359055)) (node (lf 46731190509573) (lf 125908377182341) (lf 68727060930637) (lf 3473789)) (node (lf 29140078370853) (lf 16040845519) (lf 2056315) (lf 139653278580836)) (node (lf 15906349229) (lf 123159866687700) (lf 3178761) (lf 15906349229))) (node (node (lf 2617319431) (lf 1531963) (lf 1585320401323032608) (lf 3211615)) (node (lf 47832446984199) (lf 126457663250566) (lf 1957999) (lf 1376296)) (node (lf 125905692565637) (lf 123709085573265) (lf 1711436586065690716) (lf 125905692565637)) (node (lf 16040583343) (lf 53332555767837) (lf 3375401) (lf 16040583343))) (node (node (lf 2751537157) (lf 1564735) (lf 1876069) (lf 3506533)) (node (lf 10477894764999764770828) (lf 1679437) (lf 140203773255855) (lf 125354795368476)) (node (lf 127005875314855) (lf 14295916691) (lf 1153061709118554334) (lf 127005875314855)) (node (lf 97318390276241) (lf 121510733455517) (lf 3359031) (lf 97318390276241))) (node (node (lf 7674566190327676371080) (lf 21475344416) (lf 1612349146650951718) (lf 3441009)) (node (lf 14966841495) (lf 5436465223) (lf 811091) (lf 117661971955796)) (node (lf 483373) (lf 1761367) (lf 3162371) (lf 483373)) (node (lf 169328347856932) (lf 53332690034775) (lf 3227973) (lf 169328347856932)))) (node (node (node (lf 9463472261) (lf 100617327796375) (lf 140202699579599) (lf 3473749)) (node (lf 10182981046450943836164) (lf 5839118407) (lf 13429734148748914294828) (lf 3383707)) (node (lf 55528088969221) (lf 1712209) (lf 8523833435) (lf 138554572243056)) (node (lf 3288719399) (lf 14967087323) (lf 3277079) (lf 3288719399))) (node (node (lf 4765048839) (lf 16845873339) (lf 123709890896033) (lf 3408225)) (node (lf 14429642899) (lf 180325276237892) (lf 69826572574799) (lf 1753174)) (node (lf 30239724216359) (lf 132505178579089) (lf 1153060609606910172) (lf 30239724216359)) (node (lf 3288719401) (lf 68725718556749) (lf 3506473) (lf 3288719401))) (node (node (lf 92918464454789) (lf 8523341879) (lf 1603340847750594596) (lf 3424615)) (node (lf 103914654638229) (lf 7315497029) (lf 62129856946225) (lf 139648446742556)) (node (lf 1035927981531660455) (lf 51132995510293) (lf 1148555359906676926) (lf 1035927981531660455)) (node (lf 3691421747) (lf 123709890928797) (lf 3506487) (lf 3691421747))) (node (node (lf 7674638256168252833928) (lf 1613893) (lf 1071983720075411622) (lf 3539313)) (node (lf 999903581619568782) (lf 7449731143) (lf 2056419) (lf 131955623329876)) (node (lf 1532079) (lf 1540278906820018198) (lf 3227907) (lf 1532079)) (node (lf 169328347742228) (lf 69825498701903) (lf 3375433) (lf 169328347742228))))) (node (node (node (node (lf 1204357) (lf 828761849185206420) (lf 140202833862875) (lf 3539273)) (node (lf 14161207443) (lf 6778560517) (lf 1876137) (lf 3449251)) (node (lf 6509830161) (lf 14027448519) (lf 1728691) (lf 125359358771296)) (node (lf 7315234853) (lf 972895731106496662) (lf 3350935) (lf 7315234853))) (node (node (lf 13221601413) (lf 855785096552431766) (lf 1843297) (lf 3424599)) (node (lf 117108525670533) (lf 56630687948871) (lf 139104396091565) (lf 3539327)) (node (lf 99517413531813) (lf 7583965261) (lf 17114816731) (lf 99517413531813)) (node (lf 7449600047) (lf 68725987057755) (lf 3227941) (lf 7449600047))) (node (node (lf 13355835527) (lf 103915996946589) (lf 9445746397716005126304) (lf 3539297)) (node (lf 118209782145159) (lf 180325276221448) (lf 13503584176538181550126) (lf 2064508)) (node (lf 56628540203047) (lf 5839167571) (lf 2089087) (lf 56628540203047)) (node (lf 7583703085) (lf 105181121531399715726983196) (lf 3326251) (lf 7583703085))) (node (node (lf 95118293049477) (lf 17114325179) (lf 15369543845) (lf 3309933)) (node (lf 8117414157133615890572) (lf 14832738501) (lf 1657386792527724592) (lf 116560447045686)) (node (lf 1333091880732508196) (lf 1531274456545656852) (lf 17249067233) (lf 1333091880732508196)) (node (lf 12282405043) (lf 121510330736797) (lf 3408193) (lf 12282405043)))) (node (node (node (lf 1409359877) (lf 34638307581975) (lf 15101321431) (lf 3260747)) (node (lf 46731190509587) (lf 125908377247941) (lf 68727060930661) (lf 3391869)) (node (lf 15100813457) (lf 14966972615) (lf 17248755897) (lf 126459138850916)) (node (lf 12684992677) (lf 14564384981) (lf 3514795) (lf 12684992677))) (node (node (lf 7231862348606289805445) (lf 12416639145) (lf 1585320401457348640) (lf 3178845)) (node (lf 954848892909928580) (lf 127008023109831) (lf 130307497500845) (lf 126453501706256)) (node (lf 125905424130181) (lf 7583965201) (lf 1711436586065690716) (lf 125905424130181)) (node (lf 12819226791) (lf 68725718605853) (lf 3227943) (lf 12819226791))) (node (node (lf 7305658333200028598407) (lf 851282596235411612) (lf 6913040483) (lf 3391845)) (node (lf 14698127515) (lf 1794253) (lf 132507191861423) (lf 116558702215196)) (node (lf 10847144912193109417990) (lf 5839151123) (lf 1720444884831944766) (lf 10847144912193109417990)) (node (lf 7583703057) (lf 139103322218715) (lf 3473717) (lf 7583703057))) (node (node (lf 11745222791) (lf 17114325167) (lf 1612349146651181126) (lf 3342703)) (node (lf 12819062935) (lf 15906480269) (lf 1007715) (lf 131953610063926)) (node (lf 12416589993) (lf 972894631594852500) (lf 141304224686305) (lf 12416589993)) (node (lf 12282388627) (lf 9298167940976811278492) (lf 3522881) (lf 12282388627)))) (node (node (node (lf 2483200005) (lf 1396149973036613654) (lf 140202699612375) (lf 3375445)) (node (lf 46732801187861) (lf 116561924366468) (lf 68727060930605) (lf 3506557)) (node (lf 55528357437477) (lf 14966972559) (lf 8523849851) (lf 131956831289446)) (node (lf 15906218125) (lf 1794139) (lf 3211529) (lf 15906218125))) (node (node (lf 4764803079) (lf 12819341499) (lf 123710025212121) (lf 3244383)) (node (lf 1252030384766599174) (lf 5436399685) (lf 69826572574823) (lf 1474612)) (node (lf 125906229436549) (lf 132505178595473) (lf 208915598770268) (lf 125906229436549)) (node (lf 16040452239) (lf 68725987057741) (lf 3408169) (lf 16040452239))) (node (node (lf 2751602697) (lf 4228341815) (lf 59930162520101) (lf 3539301)) (node (lf 10478164982626875768844) (lf 6241787981) (lf 1080995317645164718) (lf 126454307012636)) (node (lf 100617059360903) (lf 14698602707) (lf 1153061709118554302) (lf 100617059360903)) (node (lf 132503030833297) (lf 139103053766813) (lf 3408183) (lf 132503030833297))) (node (node (lf 7674638247921714299016) (lf 175926021586976) (lf 15504007367) (lf 3457393)) (node (lf 855771900466610318) (lf 6376005711) (lf 811059) (lf 123159530176596)) (node (lf 163831125229612) (lf 52232641372183) (lf 3187075) (lf 163831125229612)) (node (lf 169328347856916) (lf 69825498701915) (lf 3342661) (lf 169328347856916)))) (node (node (node (lf 10000343173) (lf 105015642742935) (lf 14967038159) (lf 3490133)) (node (lf 99516339626131) (lf 6912860231) (lf 13429788193594314162220) (lf 3408255)) (node (lf 55528894341157) (lf 6510223439) (lf 8523833403) (lf 139654083887216)) (node (lf 4228259887) (lf 14967070875) (lf 3293467) (lf 4228259887))) (node (node (lf 10134560903) (lf 9224227824150620029082) (lf 141302345474209) (lf 3440993)) (node (lf 118209782145171) (lf 1477224662940811272) (lf 69826572574767) (lf 1835104)) (node (lf 56628003282983) (lf 132506252353681) (lf 1153060609606910140) (lf 56628003282983)) (node (lf 62125695688745) (lf 51132995575837) (lf 3522857) (lf 62125695688745))) (node (node (lf 86321394720901) (lf 8523341871) (lf 1603336999258325028) (lf 3457383)) (node (lf 121508719763613) (lf 7315628109) (lf 62129722499121) (lf 125355600674856)) (node (lf 1035923583082487942) (lf 1531274456545771588) (lf 17249067261) (lf 1035923583082487942)) (node (lf 3959857203) (lf 139103322218701) (lf 3522871) (lf 3959857203))) (node (node (lf 1543675923) (lf 5704884293) (lf 1892581) (lf 3359091)) (node (lf 999903581619536014) (lf 5302181903) (lf 2056403) (lf 138552693194836)) (node (lf 12483674284) (lf 1540282755446259734) (lf 3252619) (lf 12483674284)) (node (lf 103916265447603) (lf 69825364451415) (lf 3408201) (lf 103916265447603))))) (node (node (node (node (lf 1204359) (lf 846776247694688404) (lf 15101321435) (lf 3162443)) (node (lf 7748434236364146507923) (lf 55531042086981) (lf 1974441) (lf 3187075)) (node (lf 1297089471455658000) (lf 14966989007) (lf 137454121795762) (lf 126458870415456)) (node (lf 11879686309) (lf 999917878962077846) (lf 3416479) (lf 11879686309))) (node (node (lf 11074183301) (lf 855784546461073558) (lf 53332690051105) (lf 3473751)) (node (lf 117110136348821) (lf 47834057990151) (lf 132507057627309) (lf 1179664)) (node (lf 95119098552453) (lf 62128917192781) (lf 17114816699) (lf 95119098552453)) (node (lf 11879702695) (lf 53332555816989) (lf 3309861) (lf 11879702695))) (node (node (lf 11208417415) (lf 139100905971885) (lf 9445746397715736690848) (lf 3228003)) (node (lf 1270064576834265106) (lf 745549) (lf 140203907735783) (lf 2080894)) (node (lf 56628540137479) (lf 6107603027) (lf 69826438225983) (lf 56628540137479)) (node (lf 3288670225) (lf 105181121531399715726917660) (lf 3375413) (lf 3288670225))) (node (node (lf 9731956871) (lf 12819292335) (lf 130307497435301) (lf 3342701)) (node (lf 12819112087) (lf 15906480325) (lf 16175194349) (lf 123157516910646)) (node (lf 1333088032240467976) (lf 121510599237781) (lf 141304358904033) (lf 1333088032240467976)) (node (lf 12550840499) (lf 139103053717661) (lf 3440961) (lf 12550840499)))) (node (node (node (lf 2483101701) (lf 1396149973036711974) (lf 140202833862863) (lf 3293515)) (node (lf 46732801122323) (lf 117111747289221) (lf 62129722662989) (lf 3416479)) (node (lf 123705863938193) (lf 16040714439) (lf 1777849) (lf 131956697071716)) (node (lf 11611185293) (lf 15101272279) (lf 3547567) (lf 11611185293))) (node (node (lf 1105927) (lf 12416622761) (lf 12986944728738600452128) (lf 3277149)) (node (lf 1237015) (lf 118211393151111) (lf 139104127393965) (lf 131951059927056)) (node (lf 99517413499013) (lf 62128917192721) (lf 208915598884972) (lf 99517413499013)) (node (lf 11745419407) (lf 53332555767885) (lf 3309863) (lf 11745419407))) (node (node (lf 1122313) (lf 1135011022429913260) (lf 194620404039779) (lf 3424613)) (node (lf 1286173) (lf 1794255) (lf 140203773452495) (lf 117658213859356)) (node (lf 100617059377319) (lf 14430150867) (lf 1720444884026638398) (lf 100617059377319)) (node (lf 97318524493969) (lf 123709890977949) (lf 3506485) (lf 97318524493969))) (node (node (lf 927837190414786694) (lf 4228259873) (lf 1612349146651181094) (lf 3375473)) (node (lf 14966546583) (lf 8707854109071898083468) (lf 1007699) (lf 138550679928886)) (node (lf 6789194545579406164104) (lf 990909030104334484) (lf 17248952545) (lf 6789194545579406164104)) (node (lf 1482805) (lf 9298154428528259072156) (lf 3547567) (lf 1482805)))) (node (node (node (lf 4630683653) (lf 11437260579116744491030) (lf 14967070935) (lf 3391829)) (node (lf 46732801122309) (lf 125358017388676) (lf 68726792429645) (lf 3539325)) (node (lf 29139809902597) (lf 16040714383) (lf 8389615707) (lf 138553901154406)) (node (lf 8707709976289488437388) (lf 6376104027) (lf 3178773) (lf 8707709976289488437388))) (node (node (lf 2617434119) (lf 12685107379) (lf 123709890961617) (lf 3318163)) (node (lf 1252047976952643590) (lf 4765294601) (lf 62129856897103) (lf 1490998)) (node (lf 1026915284316102788) (lf 132506252353741) (lf 139105067049149) (lf 1026915284316102788)) (node (lf 8781505959783715618958) (lf 53332555702301) (lf 3424553) (lf 8781505959783715618958))) (node (node (lf 9740061023700435124228) (lf 8523341883) (lf 59930162274341) (lf 3359079)) (node (lf 121508719730843) (lf 7315529805) (lf 1974385) (lf 131951865233436)) (node (lf 127005875364007) (lf 14430134419) (lf 1153061709118423230) (lf 127005875364007)) (node (lf 1080961229026328744) (lf 123709890928845) (lf 3424567) (lf 1080961229026328744))) (node (node (lf 7674638256168252850316) (lf 175926021586976) (lf 16040911047) (lf 3482023)) (node (lf 999887088542466190) (lf 7449747535) (lf 679987) (lf 125358553464916)) (node (lf 1433773) (lf 1540282755446358086) (lf 3195139) (lf 1433773)) (node (lf 1387137825643986964) (lf 53332690001999) (lf 3227975) (lf 1387137825643986964)))) (node (node (node (lf 11074084997) (lf 855785096552530086) (lf 17114587351) (lf 3539285)) (node (lf 117108525670547) (lf 6912925767) (lf 13429788191944442740780) (lf 3441023)) (node (lf 55528894275589) (lf 7583965263) (lf 17114833147) (lf 139654889193596)) (node (lf 7449485359) (lf 9224371956933029675162) (lf 3391773) (lf 7449485359))) (node (node (lf 11208302727) (lf 103916399665309) (lf 9445746397716005191888) (lf 3473761)) (node (lf 12282159239) (lf 1477224662940811272) (lf 69826438291535) (lf 1867876)) (node (lf 30239321546759) (lf 1080987069898670284) (lf 1153060609606779068) (lf 30239321546759)) (node (lf 7583703087) (lf 68725718556701) (lf 3195179) (lf 7583703087))) (node (node (lf 95117487743109) (lf 11732696719070832541742) (lf 1603340847750348836) (lf 3506535)) (node (lf 6936696433977169445004) (lf 14027432133) (lf 1657386792662171728) (lf 126455112319016)) (node (lf 1384489) (lf 1531274456545771540) (lf 141304359002353) (lf 1384489)) (node (lf 3557187603) (lf 123709890863261) (lf 3211583) (lf 3557187603))) (node (node (lf 3422724115) (lf 6778626117) (lf 1974503) (lf 3391859)) (node (lf 1318945) (lf 7449862223) (lf 2056371) (lf 139652204838996)) (node (lf 1417261) (lf 122610110881943) (lf 3260675) (lf 1417261)) (node (lf 103916265447573) (lf 69825364418639) (lf 3424585) (lf 103916265447573))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xdda390c29f06ed 0x18f2391c2a507ee 0x91410447258d0a 0x882393c0a3025e) (w 0x14542a6472983ca 0x1cb61a283788e57 0x1cbe29684ef06b9 0x16242c586910c36)) (q (w 0xa0422f864f0ca2 0x13bc2a6458b891a 0x1cce347864c8e63 0x106c1c047358ce2) (w 0x1ce634d86208e6f 0xb041be873b8bf6 0x1a6c2e9473d853e 0x1cfe347868c8ba7))) (q (q (w 0x12d42a547418c76 0x1d1627e85528e87 0xdac2508029052d 0xd44290853b06d2) (w 0x153427882108e8f 0x16242c6869f0bb6 0x223a4c6250c52 0x13f41b5474b813e)) (q (w 0x147c29d474d8a76 0x1d461a2835e8e9f 0x1a2c3a9c69b0d31 0x1d5e39f86708eab) (w 0x1d3a3acc4df0a5a 0x1134236475b8aba 0x167e347859e8ebb 0x1d7e310869b0c29)))) (q (q (q (w 0x14fa3b0c68f0bc9 0x1a6c31c47638a3e 0x10c43b3c6990ecb 0x1dae3af83608ed3) (w 0x19f62c8867d09f1 0x172a3b6c26d02f9 0x19dc313476f8d0a 0x9ac11247718cba)) (q (w 0x1dd6279845c8ee7 0x185a3bbc26b0441 0x1dee31d87798d1e 0x18823bec7770d8d) (w 0x1dfe1bb87658eca 0x17ac3c0c6430c81 0x9d43c2c4310f07 0x1e263b085c88f0f))) (q (q (w 0x18623bec77d0d6d 0x10341c1478b8d0a 0xddc27785488f1b 0x1e462c686a28f1f) (w 0x15323c9c51f0a79 0x1a6c2f1479584b6 0x1e662b087628f2f 0x2d23cdc69b0d15)) (q (w 0x174c2f1479d8b32 0x1e86092817c8f3f 0x97a3d1c599016d 0x97e27881dd0a92) (w 0x195c3d2c69b0cdd 0x1ea639a84e48f4f 0x183a3d5c6390861 0x5d416485c30c6e))))) (q (q (q (q (w 0x1ebe0f482028f5b 0x28400447b18142 0xbf4180878e8f67 0x5d42c285c485fb) (w 0x171639883768603 0x11723c7c63b0865 0x92429f47b589ea 0x1ee612982768f6f)) (q (w 0xb423ddc3e706d5 0x17223dec3d307ca 0x128c2a147bf8d1e 0x190c2e747c187d2) (w 0x1f160fb87c38c3a 0x1f260ed87c786c2 0x1f2e32886770c35 0x10ca3e6c45d06c2))) (q (q (w 0x92410147cf8ef6 0x1f4e0a782248fa3 0x1a62131c26302f9 0x1e2413c47978f2e) (w 0x1f5e3e783648fab 0x1b123ecc6430c39 0x10341c347db8762 0x1f7e34d86568fbb)) (q (w 0x146c2a647e18c96 0x1f9628282228fc7 0xb423f3c3dd087d 0x13dc1b047e987aa) (w 0x170e2e181748fd7 0x138c34cc7a50d31 0x1eda3f6c54f0f4b 0xb9416847ef87c2)))) (q (q (q (w 0x1fce3cb87428fe3 0x1f423fac73106f1 0x1e7c13947d183ca 0x1dbe3b786908f3f) (w 0x14c23fbc6850d21 0x1fe60fd876f8ede 0x7ea3d9c0a90f65 0x1f5608c81c90faa)) (q (w 0x14c410785d30d15 0x1ada3fdc51504b6 0x83a3fec6b50456 0x178c13947ff84b6) (w 0x96c3cf820e9003 0x1d863b0868c9007 0x1a3c2da480584e6 0x7240f981650b92))) (q (q (w 0x1a142f348078232 0xe7421148098b6e 0x14c42c78696873b 0x1dbe3b781f29017) (w 0x22406c4f703e9 0x18a42e2480f8102 0x176c2c4858d0d3e 0x96c1fc820f0bae)) (q (w 0x189634286248b8b 0x204e1bb88118d3e 0x171427884f70f2a 0x1a142ff45c587f2) (w 0xb0c40bc63d102b 0x147c2a948198862 0x1a7c34285d69037 0x20762a6820f0baf)))))) (q (q (q (q (q (w 0x15ea40fc0550d4d 0x42e088218d06 0x2096123817c9047 0x19cc413c6850b6d) (w 0x20ae1d0836e9053 0x182a412c2411049 0x208616480011042 0x42bb85790f39)) (q (w 0x161c34685308af3 0x20b63a085308f3b 0x812417c3b90866 0x80435a47a18f42) (w 0x20ce05c80089063 0x182a41ac1db03e5 0x13b429748378d06 0x161c326868d08b2))) (q (q (w 0x20ee276845a9073 0xdda41ec1e50409 0x1a3c2fe483f87f2 0x13d410748418c2e) (w 0x21160ed820e9087 0x5f2423c06300e5 0x1fa2121c2430496 0x46422e47e987d2)) (q (w 0x160e2c285829093 0xd742c2c4f308b1 0x19362c386170c9a 0x80c130818d02f9) (w 0x212e0f28729040a 0x2136051809d0011 0x1a8c427c7810855 0x214e39c868a90a3)))) (q (q (q (w 0x176c42ac6430c51 0x1644310837690af 0x1ebe04e87ae90b3 0x5f242dc11902c9) (w 0x28c3e8485d83d6 0x1644345853090bf 0x14541a283770c42 0x96c42245918762)) (q (w 0xecc04a835e90c3 0x21963a0843290c7 0x10b2433c22f0d69 0x13dc1ae477f8efe) (w 0x1ba424686ec90d3 0x21b61a2837690d7 0x9ca402c8050a61 0x21c60fa886f8f12))) (q (q (w 0x10b2439c3290865 0x1d942164875905a 0x21e6293817c90ef 0x9e443dc7610a5d) (w 0x16ec0e4816890fb 0xca416186030b1a 0x220642b821290ff 0x180a441c4950a5d)) (q (w 0x221e2dd88858c86 0x14ba444c1690586 0x105c1c1488b89b6 0x223e1408364911b) (w 0xd7215ec2810579 0x1e2c34848918502 0x14c4277835e9127 0x16242c686910c3a))))) (q (q (q (q (w 0x22c6c5cb0b9e 0xd7a2bdc57d0af6 0x13dc2bec5890c32 0x163429881f50d22) (w 0x186606580f88b97 0x8522c8c3f90b21 0xb6c2964895815e 0x55c42e8220912f)) (q (w 0x16242ff82ba90bb 0x8022c4c4330c7a 0x1c942db489983ca 0x16f62c785bc8b6f) (w 0xb0a2eec58f0bb9 0x163c2e847258652 0x208e41181749137 0x20f244ec1311131))) (q (q (w 0x205c219489f8456 0x22862c681f4902f 0xca415d48a389e2 0x17062e08174914b) (w 0x14b4453c89306bd 0x22ae27684589153 0x5f2305c60b0591 0x14d211fc245047e)) (q (w 0x8ec3d048ad8ec2 0x13bc298423b89fe 0x161c30b868d06ba 0x19d633b86748f43) (w 0x10cc27288af8c7e 0xca414085889163 0x22d614082ba9167 0x22de2ae85630e35)))) (q (q (q (w 0x22dc38f85690e39 0x1064066839e916f 0xecc3eb439f8a4a 0x22ee19487d69173) (w 0x216a45ec7330bf9 0x221415d48bf8392 0x1ccc2da48c18502 0x13942c7867a9187)) (q (w 0x9c101458f8bda 0x231e0c68202918b 0xd82300c6770c01 0x8ac44c48c99082) (w 0x8f6065823c9197 0x1532466c22b0e51 0xebc1ae48cf89e2 0x15d42b9800091a3))) (q (q (w 0x161c30b835e8ae7 0x234e2f282788aeb 0x10b22dcc6770b71 0x22041bd48d58766) (w 0x235e31d88729103 0x20fa46cc0cd05a1 0x179243bc3f910ee 0x15522bac2770aea)) (q (w 0x76c10948db8a3e 0x202e40585ec91bb 0x211246fc11902cd 0x18403b479f8f3e) (w 0x238e278853091c3 0x161c2e4868d03ea 0xdf43b284308b0f 0x1a360ea80768b93))))))) (q (q (q (q (q (q (w 0x141a472c29306e1 0x21a473c35303da 0x23ae04f88e98192 0x10ca476c4f103e9) (w 0xca42e448ef8f06 0x23c62fd88b48b93 0x23ce321865308bd 0x218a47ac69b0b65)) (q (w 0x1f3e1a283b30f9e 0x7ca450c0951141 0x1234296486f90de 0x23e61a7838291ef) (w 0x190c19586410865 0x23ee0e382790bd6 0x93a47ec7650855 0x6bc037424f8472))) (q (q (w 0x23fe0e6827480df 0x190432185eb04f1 0x215c1bd46418866 0x6341284857842e) (w 0x152434c84e09203 0x240e28a87948d33 0x9ec1b8490587f2 0x24261828440920f)) (q (w 0xa0429a889306b9 0x20a641481689217 0x2282486c34f06d9 0x1a6c32548a1877e) (w 0x244627a845a921f 0x1a142e8864f03ee 0x174634b86910bde 0xefc3a888930a61)))) (q (q (q (w 0x13b42a84913812a 0x13cc236455188da 0x1d4248bc37b122b 0xe3c2884919877e) (w 0x247603480789237 0xd7a48fc4b50a91 0x1e942a44921877e 0x248e342869e8f4b)) (q (w 0x1caa492c3910a21 0x210416247918f22 0x1fde3fb864e924f 0x24ae22f89298a5e) (w 0x23160f288c51195 0x24b61aa84030701 0x24be140877506c1 0x24c6396875f06bd))) (q (q (w 0x155a499c6430cbd 0x1e6c32b49358826 0x1134246846f0a5e 0x229e45385308f37) (w 0xdea49bc515077e 0x180a49cc4730ee2 0x4dc10046039266 0x19620bcc17903ce)) (q (w 0x12c11149338d1e 0xfbc21f493b8092 0x12fc26087ac927b 0x25062798470927f) (w 0x19ca39dc73b0581 0x196c27089438d0a 0x8840d6815c928b 0x138a4a3c5050fca))))) (q (q (q (q (w 0x251423749498cde 0x145425a879a928b 0x1d443af837a8f37 0x13824a5c345053e) (w 0x197c238494d8e6a 0x190e31484f50c86 0x215a4a7c4ed08d9 0x14ca321c37b0c86)) (q (w 0x125c1b1c3631126 0x1a143274857850e 0x25463e584588c9f 0x196a4a9c48b0a79) (w 0x14543d249239246 0x197633b865c8f4b 0x111a30bc9330c2d 0x103422349338662))) (q (q (w 0xcc4204844692ab 0x25661ef844892af 0x14ba32bc8f50cad 0xa6423d48f5891a) (w 0x24aa23dc1390966 0x1872495c281091a 0x1fdc299461d91e6 0x11e4111453388be)) (q (w 0x2bc1114479870a 0x19dc32848f38272 0x80c11a89008ca3 0x250c2ff4677840a) (w 0x15419682c509ca 0x240603481b68bff 0x22429f84ff0405 0x250e1ae83610742)))) (q (q (q (w 0x44427f895308bd 0x87a4a9c2090406 0x25041bd495b82ae 0x23e61c588f892bb) (w 0x257e00e801f0411 0xdec22e890f0c41 0x1886226829f0502 0x1392487c4b50f49)) (q (w 0xb124b0c52d0eae 0x160c0004963865a 0x259628a89608b07 0x88a4b3c0550589) (w 0xa7c239496982b2 0x25b603480fc92d7 0x942131c26904c5 0x4d4102496f82f6))) (q (q (w 0x25ce0d8821e92e3 0x25d628f82690aaa 0x79439481ad0445 0x25e63cb854e92ef) (w 0x25ee291897702f9 0x8124bec44d08dd 0x232416048c7918e 0x4e412982249193)) (q (w 0x260625a84e092ff 0x260e0e481c70d5d 0x13922f6c5ef0bd9 0x11342384985865a) (w 0x61c0eb4987853e 0x212e4bb884a9313 0x24e24c5c5150a61 0x20924c6c4b5053e)))))) (q (q (q (q (q (w 0x18a24c7c1e512ea 0x10c03846298f22 0xc0564791807e 0x87a4c9c0071323) (w 0x248c2a74995808e 0x196e342865a932f 0xdaa342c32d0d4d 0x13fc2aa499987b2)) (q (w 0x24c61a289309337 0xd724cec5151255 0x118429d461d8c3a 0x268628a854a933f) (w 0x15642ab84cb10f1 0xb2441b85f29347 0x26962f68276906f 0x155a4d3c4fb08d1))) (q (q (w 0x26a643c817d04ca 0x63e011818f026d 0x2312037c04300dd 0xeec42b48c58456) (w 0xbf61ff82fc90af 0x97a0e5c1cb0bfd 0x1604000425f83b6 0x15de2bb80008b03)) (q (w 0x5d2000c57f0001 0x181c16441758b7e 0x16fe30482c88aff 0xb222ffc60d0591) (w 0x184416446078c1e 0xc0e30983028593 0x113a304c647089d 0x19fc27c444f8c92)))) (q (q (q (w 0x13e634084f88c1b 0x1832181c69b0605 0x17bc2d0460d8d1e 0x15fe343857e8b43) (w 0x5d22bbc6890aed 0x1a242df41758d12 0x169634185a48b7f 0x17ca2d6c6830b59)) (q (w 0x1a0c2fb45ef8d06 0x17de34186088be7 0x17fa000c66b0001 0x18dc2ce45ff8cd6) (w 0x182631b86308b3b 0x181a2c0c6370b01 0x17842d446078c6e 0x16c62f085b08b53))) (q (q (w 0x8922d1c5e10b45 0xb343a345e190ba 0x14d424584688c1f 0xdc41b683a10a02) (w 0x4643da81f28c23 0x77c0ee88228c27 0x7ec0fa81170c63 0x231c00f81368c6f)) (q (w 0x1ccc3094647840a 0x24440f946138f7e 0x1a5c348889b0c9e 0x192608c848d0a5e) (w 0x12c4335c1930a7d 0xdc417384fd0cff 0x1a061ec874d06d6 0x149c46382510405))))) (q (q (q (q (w 0x98c110452789fe 0x73424689848d07 0xd34150857a8d0f 0x812344c37906fa) (w 0x1a6e0f2868f8252 0x10fa33fc67f0a75 0x19fa3a3c40f0662 0x1cb23dac36905ce)) (q (w 0x194422d485d8e92 0x7cc27685cd1223 0x261624681190c92 0x26124d5c27b06dd) (w 0x1e52324c64909e2 0x107c40d49858a3a 0x26be0138200935b 0x13920bcc17903ce))) (q (q (w 0x9e42f486750652 0x14b24d8c1c9091a 0x1ccc39f845b09da 0xd241a388209367) (w 0x26de19482c4936b 0x117240bc8170589 0x22427982090222 0x12c24dcc36506ba)) (q (w 0x1fac0fa49bb8322 0x172a3f5c7bf0ef2 0xe3428845cb9146 0x4f40a188229147) (w 0x26fe28f8556937b 0x80c0138191026d 0x150c29f84ff0402 0x79c0bc82028403)))) (q (q (q (w 0x5ac027807a82f3 0x1f8e1fa87e29383 0x270e19083270591 0x25f24e2c4ff0a81) (w 0x79c11e49c78282 0x12cc1f88552847b 0x138c2a384309393 0x27360e482789397)) (q (w 0x7a41ab80bb010d 0x272a043c09d0192 0x127a4e5c6450cf6 0x8424e7c6070cca) (w 0xe8c1ae49d183c6 0x27561fa842c93a7 0xb424ebc41f137d 0x148c29f49d9882a))) (q (q (w 0x27561d389d493b7 0xa5a0c3c187026d 0x11c24eec2e70056 0x29c1b549df8282) (w 0x14fa4f1c3e713c3 0x12d423642eb85d6 0x17b413c49e5889a 0x27a6278820e93cf)) (q (w 0x1c24f5c13f0425 0x20aa4f6c06700c2 0x145447a482b8112 0xba4012829693df) (w 0xba605380e506de 0x224f8c5190a61 0x152a4f9c0bb0182 0x12720cfc19d033e)))))))) (q (q (q (q (q (q (q (w 0x198e0c1857f0cc6 0x206a480c2671201 0x9ac4df49f58abe 0x31405e800893ef) (w 0x125c143864c93f3 0x27f601c847093f7 0x27fe17c82ff08d9 0x155a4fec03713f9)) (q (w 0x107c38f4a01883e 0x281622684589407 0x281e10384ff0a7d 0x1532504c3010ccd) (w 0x1162505c2570a3a 0x11344fe4a0d85ba 0x2846245853a941f 0x1bc2509c4990a5d))) (q (q (w 0xac0044a15883e 0x28660c18534942f 0x286e14c83f1070d 0xfb250ec51d0a95) (w 0x1e4a50fc36d05ca 0x1da510c247094a 0x1d8a511c06b066a 0x199424d4a258abe)) (q (w 0x7042e14a278c0e 0x20240b44a298376 0x282c3d6480984ee 0x28ae1a3835c9417) (w 0x5a24bcc97904ed 0x230c0b34a2d8cae 0x230e226814108ba 0xd723fbc7f708b1)))) (q (q (q (w 0xa641c34a2f8686 0xa5a519c0af1463 0x28d61b5836d05ca 0x1ca002c0050142) (w 0x1ac19a83ed0212 0x6cc4d44a37859e 0x288651089bf1036 0x8ac44c88c5026d)) (q (w 0x45424c85329473 0x1dd63ba835c8a67 0xdb251dc51510e9 0x19823f8c36b0fe2) (w 0x9b44d14a3d8bba 0x2906122823f147f 0x9ca402c3b91009 0xfd4303487b90f6))) (q (q (w 0xfd43054a4387f6 0x1de41b04a4587f6 0x274e1a389d2948f 0x29261a7838d06d5) (w 0x1f02525c7830859 0x11c2526c5690492 0x28b62268141145a 0x1e4a527c0c30eed)) (q (w 0xe843264a518aba 0x147c528853f0916 0x295624684e494a7 0x81252bc305067d) (w 0xa641c44a5989fe 0x12343264a5b815e 0x1ccc22c4a5d8762 0x29860e8807694bf))))) (q (q (q (q (w 0x298e2f185d30421 0xd92532c5170a59 0x178c13b4a678ef6 0x16de2db816894d3) (w 0xd7a535c1411011 0x26bc1014a6d8ef6 0x29be0d984d4935f 0x2942538c9bf1036)) (q (w 0x1fcc13b42eb85d6 0xd5c00447f38a2a 0x29d628a854894e7 0x29de25183e30e9d) (w 0x74453cc06900ed 0x132c136855494f7 0x8ac4c78a3894fb 0x29fe133895a9473))) (q (q (w 0x2a06053823f0405 0x28e429e81911195 0x8ac2ae851f131e 0x63c28282069473) (w 0x162e1d8858a9507 0x2a1613f849708b1 0x83a543c2e7052d 0x11b20a2c259028a)) (q (w 0x130a544c2f705e6 0x6c03b4a8b8cd2 0x53c10f401b80f2 0x2a3620a838080ef) (w 0x13b42ad84b308dd 0xaca547c5310a26 0x11de23b8a91861e 0x2352549c32b0861)))) (q (q (q (w 0x2bc11248d58206 0x12d428a8758952b 0x12d428a8698952f 0x2a662b585108d33) (w 0x14ea54dc5650a21 0xf641b84a9d8ada 0x2a86351854e953f 0xd8a551c67509c5)) (q (w 0x154a1b1c4ed09e6 0xa7c40c447788ee 0x12343fb8534954b 0x10b43b28378954f) (w 0x2aae39c87209553 0xaca556c5690a21 0x11b2557c383061a 0x153a558c4b7053a))) (q (q (w 0x22bc2194ab3896a 0xa043eb4ab589c6 0x21964328534956f 0x2ae610288c7026d) (w 0x11ca55dc06100f5 0x25043904abd8f4e 0x1876140861c9283 0x2a823e7c1030f9d)) (q (w 0x2a8639084b510aa 0x2afe390875f1121 0x2b0603481a700e1 0x224b9c1b312e5) (w 0x2b1605c8ac3817e 0x2332563c34f0709 0x5724cac1e5132a 0xbf41814ac9808e)))))) (q (q (q (q (q (w 0x1d4c39c84bb0536 0xc0e3b8846c85fb 0x1dc42384acb86fa 0x2b3e16583ea959b) (w 0x2b4622682810f99 0x245e39c87df122d 0x152a569c3d90a85 0x25441b04ad59246)) (q (w 0x2276122889c95af 0x25c256cc3451319 0x3145634adb8146 0x2b7e05f822295bb) (w 0x24ec1c780c50fb9 0x16141b047dd83ca 0x2b86226845a8b0b 0x3a607480ef01c1))) (q (q (w 0x124c43987410a69 0x286413c40ef876a 0x28660ed81f48e83 0xa61b4802906d5) (w 0x82410181e9142d 0x96c3a44a1786de 0x222c2a5474987f2 0xfe446a488b84e2)) (q (w 0x2b8e3e181f491ab 0x3f2572c4cb0ab1 0x154a573c559036a 0x10244844ae9898e) (w 0x132420785589213 0x2bb618580fc95d7 0xdba577c09503e9 0x104c2ac4af188ce)))) (q (q (q (w 0x1324210855895e7 0x2bde1f3854095eb 0x7d257cc51f0fdd 0x147c53e4afb9136) (w 0x147c136893494fb 0x15ac3f74afd8ad6 0x2bfe19984468fdf 0xe12580c89b0ca9)) (q (w 0xe0a186c383061a 0xe3c3c64b03871a 0x2c1e1f18a48960b 0xdb2584c55d137d) (w 0xdaa585c36b05ca 0x194422e4a1f943e 0x106c5814b0d8b9a 0x2c465318272961f))) (q (q (w 0x1952589c4b308d9 0x4342234b158bda 0xe040248382962f 0x30415783869633) (w 0xd3c1c68b189637 0x2c7e0238384963b 0x2c8622c873509bd 0x842591c10b0885)) (q (w 0x10fa592c1db04b6 0x118454f4b278822 0x128c14b4b298e9a 0x29bc2ab44a18942) (w 0x17743ff4b2b8aa6 0x1712597c661165b 0x13f458c45c58282 0x2cce205843e9663))))) (q (q (q (q (w 0xd8259ac35306d5 0xc242ac4ae395c6 0x13f429d4b37860e 0xb7c17183691673) (w 0xf7c08584409677 0x2c5e2098b16967b 0x2cfe0e6832d09c5 0x138a5a0c3551631)) (q (w 0x180415d4b438392 0x1da42a74b458c4e 0xcec031807a968f 0x29f62af8a7c9693) (w 0x9ca510c55f1441 0xacc1c04b4b8206 0x22361aa888c969b 0x279a5a7c253044d))) (q (q (w 0x9ac1134b518392 0x2d56129827096a7 0xe841f8831b0889 0x2d662ae851096af) (w 0x284622c83a11421 0xaca5adc1f10c19 0x71c0b54b5d8096 0x2d861ec836896bf)) (q (w 0x26925b1c1530445 0x7640fa49a584a6 0x8a41014b658442 0x8a4095883c96cf) (w 0x8fc132823c907b 0x74411ec17d10f2 0xac4539487983aa 0x2072539c3870706)))) (q (q (q (w 0x145440187fb084e 0x58c16047fb84b6 0xb225b4c987053e 0x5225b5c2dd072e) (w 0x2db623684710346 0x79411580a70409 0x23c04b858296df 0x9b42ae8a0096e3)) (q (w 0xec43d04a018a3e 0x2dd613188da96e7 0x14ec0c9823502f9 0x740b741938a7e) (w 0x18c40fa4b77804e 0x2a361aa8a8c8c63 0x48a5bcc4ad08d1 0x16042d280b313d6))) (q (q (w 0x14d25bdc5c30b82 0xc5c26a4b7d830a 0x2df40f941b5836a 0x11725bec73f0f7e) (w 0xd143104b7f8502 0x261c3b8837c8c43 0xee443a4b81853e 0x2dde0c48b7690eb)) (q (w 0x36603c80d900e9 0x116a347c0a90d1d 0x14141024b838916 0x131e26388da970b) (w 0x138a4cbc99708dd 0x13f41c44b878652 0xe3c54d4b898ab6 0x14541fc85489717))))))) (q (q (q (q (q (q (w 0x2e3e1d88750971b 0x12c25c8c32b0865 0xdba0cac2ed032a 0x2244834b9389fa) (w 0xfc41358b08920f 0x2e5e32b8986972b 0x11225ccc4130885 0xe2c4cc4b9b860e)) (q (w 0x8ac4ca4999869e 0x2c0e1a78b02932b 0x1a6a263c55f098d 0x159c3a3469b8452) (w 0x2c3e1a78b0e8e8f 0x183a59dc2e11675 0x147c293460f87a2 0x27ee1dd89fa8a4f))) (q (q (w 0x2012175c51f05d5 0xb2c51b48058206 0xbf61ff82fc946f 0x12529c55d14a5) (w 0x1574175400586a6 0xbf618f82fc85d7 0xb223eec22b0fb9 0x21225cec3a3075e)) (q (w 0x13f45784849889a 0xf9c29f8543140e 0xdba578c0a70492 0x281c2a184fd13ba) (w 0xf9c05382490f6e 0x2e7e5ad836093bb 0x6562a1819501c9 0x2e860ed889b03e5)))) (q (q (q (w 0x2e8432a82b708b9 0x11340a0847102ce 0x2e8608f81f6856f 0xd14140892706b9) (w 0x2e8e2b0881a924f 0x2e960c7810b01c9 0x2e9e29083d50f6d 0x11725d4c617130d)) (q (w 0x1f7c300865116d2 0xd1444886150c36 0xb9c2a14bab889a 0x2ebe1158510975b) (w 0xd845d8cb711739 0x2c340fb4bb39122 0x210e421846e961b 0x11960158465052d))) (q (q (w 0x2ed6194848d10c9 0x1134236c29f08d9 0x12941238542976f 0x2eee1ee82d09773) (w 0xcc0a44bbd879a 0x16fc3198400977f 0x2f0614f837a8c67 0x13cc13f848f08b1)) (q (w 0x2f161aa83889787 0x2c45e3c1e30425 0x2f2e0d184c49793 0x2662b985970131) (w 0xa6c43682f50585 0xca419586ae979b 0x2f3e41d88f48d5f 0x1fea0dbc4b3036d))))) (q (q (q (q (w 0x2e6c22147fb83b6 0x2f462ae881a9737 0x2f4e05880b30131 0x2f5619b83df0889) (w 0x66e0cd81a309c5 0x273a5ebc38b16c1 0x2f6626f84e30306 0x2d9a3b4c769123d)) (q (w 0x298c1384b6783ca 0x83c01b80b694c7 0xff42a44bdb8422 0x43407b4bdd8a36) (w 0xff41ff87ac81ef 0x2f862f6827097bf 0xccc1684be38d2e 0x15844fb4be58672))) (q (q (w 0x19fc255853a97cf 0x2fae1c686ba97d3 0x11c25f6c4850da5 0x2fac35c4bef8546) (w 0x2fce2b9859297e3 0x169e09185810b4d 0x52238dc4870e35 0x153a0a4c5c10b5a)) (q (w 0xe3c54c4bf587fe 0x2fe619487ec97ef 0x9cc13c82551451 0xc7414d82ba97f7) (w 0x84c27a846e97fb 0xb945d64bff8fbe 0x7de08c81f6975b 0x14ea600c6511091)))) (q (q (q (w 0x1a143614c0389fe 0x244c27888a08d0b 0x15fc31683c29143 0x7d400a85a68787) (w 0x2dc422745a783e6 0x932316c29f0542 0x22620bdc17702f6 0x1f404c4c058452)) (q (w 0xfdc1f9860a980f 0x302e131855a9813 0x1a3a606c27d1041 0x4642c5468f8452) (w 0x303e0a088448b17 0x2d32608c5150e85 0x11ca609cb1d069e 0x12543d64a319462))) (q (q (w 0x305e27a846c982b 0x882427c84f0cf1 0x1c82564c21f1592 0xa045d54c198ee2) (w 0x306e14f82ba9757 0xde260ec48d09c1 0xef43054c1f8162 0x30862bd80990756)) (q (w 0xa25ebc34f17ad 0xe0a611c3d9069e 0xa7c48b4c258fca 0x30a625a8b86984f) (w 0x1ce43a987310e41 0x1e263c482708e63 0x51c25f8b7116d5 0x1e540fa852f1316)))))) (q (q (q (q (q (w 0x1efc39f88450a96 0x178c2f285d30ea6 0x145412d81db04e2 0x7740ef89bc9857) (w 0x30be1408848985b 0x25023d1c5770f45 0x2cc4ae4941853e 0x9ac49a495d8552)) (q (w 0x30ce04785789863 0x2c7a54ac2531529 0x1f7c4a04b1f8096 0x12e43d649418e72) (w 0x216c32b897c986b 0x30e63ef89c6986f 0x18e427687df08d9 0x12d419484310ed2))) (q (q (w 0x123c4584c3b87f2 0x30fe246890a987b 0x7d4108807d0b4d 0x23d40a381db181e) (w 0x177428a88611106 0x1a7439f86a51136 0x16ba620c25b1822 0xe9449f4c438b02)) (q (w 0x1c84279846c927f 0x1a7c312865b188b 0x10aa5c6c3f9171a 0x23d2623c32907f2) (w 0x312628a86590e7e 0x22f622c88bd0575 0x1eb2525ca4b04f1 0x2242625c491091e)))) (q (q (q (w 0x204c48f48939126 0x313662489e49027 0x1a7c279865b08d9 0xa7c25a891f1026) (w 0x314608c81f2989f 0x23d2535c25b14d5 0x1e5c1384c5397c6 0x1141594c559822)) (q (w 0x315e1c380fd008b 0x7ca62cc28106c1 0x7841074c5b83ba 0xfec25f854898bb) (w 0xa041d48a2a98bf 0xd2c1fe837698c3 0x26f42384c63853e 0x4540e0816a98cb))) (q (q (w 0x7b405c88ea98cf 0xa2422e48eb86a6 0x95c50e4c698236 0x31ae09c821e943b) (w 0x15ea636c3290855 0x1392637c5c1027e 0x7241384c718392 0x31d61a6857a98e7)) (q (w 0x1ca263bc5190a5d 0x145448f4c798452 0x31f60e2827098f7 0x137a63fc9c30861) (w 0x10ca640c4e30306 0x5d42d54c83875e 0x321e1298272990b 0x170a644c0c311f1))))) (q (q (q (q (w 0x290c645c25d04ae 0x323e25a8472991b 0x12d4648c94f0e85 0x7ec08986369927) (w 0x239605288e4992b 0x89464bc13908e5 0x326e276846e9933 0x250264ec4b5123e)) (q (w 0xc8c2194c9f8282 0x2cc2bd4ca1876a 0x9c40b088449947 0x25760a3895c82c3) (w 0x6960d081a508dd 0x65ed80010b35 0x218a2cdc1ed11d1 0x226c3bc8aef09ee))) (q (q (w 0x329604b857a97b7 0x181c653c1150b85 0xbfc17a84e29953 0x2f9e2098be69957) (w 0x572656c561137d 0x6be07e8043035e 0x28361438a0d06b9 0xffc1bb82fb14e9)) (q (w 0x17fc31783c6995f 0x17fe1a28c58878f 0x3184164462f8ef2 0x32ce1508cb18b06) (w 0x7ea65ac03b02cd 0xa1c4684cb78232 0x32e608e81fa91a3 0x1ac4362856115f1)))) (q (q (q (w 0x2be635a86bd0d8e 0x32ee268826d11b5 0x208265ec40505a1 0x2aca65fc2830536) (w 0x20824bfcc9d12fe 0xeae04983ab077a 0xef6006801502d5 0xbce17982fb09bd)) (q (w 0x30ca660c11303f5 0x146c1644c33812e 0xbee2a7854d05f6 0x19f22a6c18302d5) (w 0x9f465f862d0a36 0x18b604783450502 0x32c62c18cb1089d 0x1c4a026c0670099))) (q (q (w 0x182a5f3c70517ce 0x15e2661c3bb0752 0x8341384cc580fa 0x9f41508cbe998f) (w 0x32d601a8cb49993 0xdec01b803102cd 0xb6c2724cb5996a 0xdea16dc9c30592)) (q (w 0x151c2394ccb8162 0xb02666c141181e 0x11ca667c2a100a2 0x2341d54cd18282) (w 0x33562688ba299a7 0xaea4e8c0b113a1 0x9642e14cd785ea 0x336e3bc889099b3))))))))) (q (q (q (q (q (q (q (q (w 0x335a653c581194d 0x1d7c5e042f985f2 0xe644ff863299af 0x19d4270439989da) (w 0x20941368ae493ff 0x2db64fe8b6c99bb 0x7ca66fc05d0059 0x6041384ce189e2)) (q (w 0x14c20c0c1f30b4e 0x2eec0c94ce399c2 0x2e8c4df84d1099e 0xb425ddc5610a3e) (w 0x9b44df4ce58952 0xa841bd4ce7904a 0x113422e4ce98166 0x2b9e1368ae699d7))) (q (q (w 0x33b635880950d69 0x1d8a677cae71351 0x33745124cf18486 0x123422f4a258abe) (w 0x3376057877688bf 0x1c2679c10b19d9 0x15846784cf580d2 0x184065817c99e3)) (q (w 0x38e12180e501c6 0x5f2095c12b1809 0x154a67bc26704c2 0x4946024cf9861e) (w 0x33ee412853e980b 0x8fa67ec84d0d61 0x4740f94cff84da 0x2f2c12c88449a03)))) (q (q (q (w 0xecc36d4845898a 0x341625c84e29a07 0x192a5b1c1e516c5 0x33dc3e94aab9556) (w 0xa0c60647d3904a 0x231c56287d2981b 0x794362869b16ce 0xb5616a82ba8fa7)) (q (w 0x28325b3c0310581 0x28363998779089a 0x341e23980371865 0x322c2a584db04e1) (w 0x136e28a852f1106 0x186667b861902f9 0x9c264cc2531931 0x12f4270419f833e))) (q (q (w 0x25c2bd8cc29a13 0x342e1b0835d011e 0x231c11f8cf700ed 0x261a03bc1e50406) (w 0x2f02686cbc10ee2 0x22bc2714d0f8ee2 0x344e04480769a23 0x14a433b89951065)) (q (w 0x212c0f2889f0252 0x1ad40448d130fa6 0x141c04280088fa7 0x8fc602408588a2) (w 0x29b2602c26719ee 0x23561a288d50766 0xfc43ef8695151d 0x248449886150fb2))))) (q (q (q (q (w 0x28c5614921877e 0x233203bc077013a 0x33da03bc077180a 0x21204ec1e5118e) (w 0x2160a781530476 0x4a404e8995043e 0x79441e889f0406 0x8745bb8cf6813b)) (q (w 0x2bc68686d28477 0xd1449b84850daa 0x1c5c56c871a9263 0x53c0a988251262) (w 0x231411d821f0272 0xd6404e8081015a 0x2bc03b81e50fa6 0x30444918472813b))) (q (q (w 0x24dc358471b896a 0x141a498c6c5068a 0x494228808312f6 0x2314465812b015a) (w 0x25dc4258931104a 0x1f4c1ac809d16c6 0x1c62041c07703ca 0x98c240871315a2)) (q (w 0x20f41a2821f013b 0x227c08881e5118e 0x794101883d010a 0x2652042c89f0252) (w 0x231c0888085013a 0x7941a2883d113e 0x20411d80ac810b 0x4ae4628008813b)))) (q (q (q (w 0x2040f2821f013a 0x1c641df894a813b 0x2fb211dc6db0e3e 0xd1436089211a1a) (w 0x34342428710907b 0x8ec41e8717068a 0x53c09c80af104a 0x21404e821d02a6)) (q (w 0xd6403b80830fa6 0x20c04280810256 0x2044c8409d8fa6 0x1f4c1ac8085013a) (w 0x19da03bc08300ee 0x1b1a042c203104a 0x20c03b88cd04d6 0x19603280de80ef))) (q (q (w 0x1ad2041c55d0ec5 0x185c4f2407780ee 0x4ae3bc88d6813b 0x2f7a03bc22d00ed) (w 0xce4168415383c2 0x185e0828b908477 0x11221ccc39910d9 0xb4238bc56d067a)) (q (w 0x4ac44847638822 0x1f4e20c82d08257 0x20f61fc87490e59 0x235e1a28cd71121) (w 0x253a490c05913d9 0x12ac0be4931896a 0x25ee0588c0c929f 0x14c24c8cce70411)))))) (q (q (q (q (q (w 0x22ac47b48939126 0x1f7c1cc867c9157 0x2f4a1ccc64b0e72 0xd8422e8bc1002a) (w 0x17ec3bc87330e72 0x113414f82bb0bfa 0x40c095467d868a 0x1a2c3a98c108257)) (q (w 0x4ae1d9812a93db 0x11641f888590c95 0x14ec165848b1656 0xd8242cc55d0cfe) (w 0x17b433d409d813a 0x254c3e5894294db 0xbe40068c208f97 0x1f6443682c11122))) (q (q (w 0x192c3298739110a 0x188422e80b10166 0xd14226829f15a2 0x12c452849438502) (w 0x1dec448495385d6 0x1dee3bd8c46951f 0x1d9441f4ad99122 0x14543624765988e)) (q (w 0x1b0c4f286590c1a 0x764360829f089a 0x27943614b63840a 0xa7c1b086150fbe) (w 0x1b045bbc3450502 0xd145b14b918112 0x2d8e35f84871722 0x5c412d814b042d)))) (q (q (q (w 0x16c400a812117a6 0x33a416483610b52 0x177439c82fd0f16 0x1a441df83bb0752) (w 0x23d444986970d16 0xa041a28515133a 0x8140ec86c30d8a 0x1b0c4f786c48243)) (q (w 0xa041b087d90d2a 0x1adc0908089068a 0x11fc235807702be 0x1b52090c6bf16c6) (w 0x242c1df893519fe 0x52e1a28715091a 0x242c22c83bb0731 0x113414f86c3091a))) (q (q (w 0x8140ec84ff0296 0xa0421283450412 0x116424686c28297 0x186c32886c1089a) (w 0xd140a5808906c2 0x159424386c50502 0x48435f84810d8e 0x52e3b88bb68243)) (q (w 0x5c6194848d1179 0x1b0c35e844d053e 0x1b1410bc2810d82 0x48424384810d7e) (w 0x12044a186c08243 0x48408880770d6e 0x120436041218d7e 0x33a45fa83aa8733))))) (q (q (q (q (w 0x1de442a86a11122 0x279432c865f0cba 0xa7c1a2825b096a 0x10d44c843ab811a) (w 0x1b0c1d586c710b2 0x13fc3588a99090e 0x2243e582050492 0x15ac2408281068a)) (q (w 0xeae1cc829f089a 0x13642c086650939 0xaec058800f05ae 0x33a45e08bb70582) (w 0x61439c87df0c02 0xd8456b86150c36 0xd144a181110756 0xa7c22682810a52))) (q (q (w 0x34433e41858732 0x2ddc61d87650652 0xd1435e86c70d86 0x1204360829f0502) (w 0x6141c98b59090e 0x1dc1b983590d6e 0x1de24286bf0242 0x48615481470c85)) (q (w 0x61610884f10a95 0x30521d5c1d31241 0x1dc35a44358926 0xf3c1ef82d080ef) (w 0x12764a8835c879f 0x2ff226cca6d04ed 0xd722d8c2fd0bf6 0x8bc03b46439422)))) (q (q (q (w 0x22443af8ce880ef 0x1a54296422f868a 0xd7424e87d909da 0x156a332c497050e) (w 0xa8439d467d89a6 0x1dc35a471599d2 0x1cee51f89a880ef 0x215432e86a30aa1)) (q (w 0xffc25f83770c4e 0x133c5d14551854a 0x1f2e140849c8ee3 0x177432e8c170421) (w 0x24865e0862b0c4e 0x18843118779173d 0x113414083451782 0xd840f8845c8c43))) (q (q (w 0x7c63bc87330c1a 0x1de442a8ce91a15 0x21742ea85db07fe 0x250e0ed825b0422) (w 0x15ec5b8811f0f91 0xea41dd8cc30592 0x240c408886c8f93 0x2cc3e483ff0536)) (q (w 0xd144a148118162 0xa041a288109287 0x67e12e819e9023 0xbcc150808f1961) (w 0x19d41bd836108b2 0x1a4c39c878b0c9e 0x188408f868b0d22 0xeec140892b11ea))))))) (q (q (q (q (q (q (w 0x24ae1a2848d1216 0x19c41bd82f31965 0x194c39987390fb2 0x116404780970c96) (w 0xeec49584ed15ae 0x12341a282811216 0xc7c14d88c09257 0x242c22c87c90ca6)) (q (w 0x230624683450502 0xdda4a8c1bf1a11 0x18c45ef87ad054e 0xa9e0fa81dd12a2) (w 0x2d9a4c8c56f0d85 0x224c4088c330542 0x20541a282811256 0x1b1c408c8f50d22))) (q (q (w 0xa9c3634a1180ee 0xd8465c83a90512 0x19d450888a910ae 0x1a4c44d87390f16) (w 0x23d434b868b0d22 0xa2603b848d068a 0xa2614485150d8d 0x20424c8c5651322)) (q (w 0xa9a408c0770a2a 0x174465c83a9023e 0x19d440885cb10ae 0x1a2c349889b0e72) (w 0xd1428a88f50d2e 0x1b0a153c48d00ee 0xa7c4f242898512 0x1afc4c886c48ba3)))) (q (q (q (w 0x3f40da855a9023 0x182c5e085f690af 0xffc1fe860d10aa 0x21742ea85db04fa) (w 0x76c1a282111286 0x18ca2fbc25b0a2a 0x1ce41bd872d0536 0x7d41dd83a90b8e)) (q (w 0x15a42ec3450b96 0x2f3417f8595167e 0x32fc606857710da 0x19d43ec83610506) (w 0x6024a1c7390c02 0x32aa0c0c5ed1136 0x19e42d3886d038a 0x17ec442889b0e72))) (q (q (w 0xc7c14d82bb0c0a 0x57c5b8835b0592 0x173a2d3c07703b6 0x7d42e385cd1286) (w 0xd141dd83a90b4e 0x169e03b81db02be 0x6045b8844f09f1 0x76c12d8c410166)) (q (w 0x14541a2808f0d6e 0x1a942f2888a889f 0x7d40c087bf0d2e 0x76c12d80b30162) (w 0x121440841818a2a 0x17f45fe82c889f3 0x8bc5b9851716e2 0xec433282811126))))) (q (q (q (q (w 0x1cb2117c5cb068a 0xec41fc898b10a6 0x1a44619857c8ccb 0xd142c8898b0072) (w 0x115429740398762 0x1efc39f860d03e6 0x15f62fe88b488ab 0x1f2422a831f0536)) (q (w 0x2304140890b09da 0x2cc24681db068a 0x1f261408ad68c1b 0x199227cc4f90d79) (w 0x30fc36140398072 0x82c01c86c70ac6 0xe603b83b1068a 0x1dc01c822f0d6d))) (q (q (w 0xe627c86bf0762 0x220a5c14b0e41 0xd1455f422f9276 0x218c3e18aee89f3) (w 0xdd4238466583b6 0x121401c86c48f87 0x169e05885a68073 0x1eb2408c47d0d81)) (q (w 0x126a429c3bb0752 0x23f4390449b9412 0x13b418148638652 0xc0e627829f0e42) (w 0x2cfa445c4b507f2 0x11542ea48938cea 0x14541a285f70422 0x89a22ac25b03b6)))) (q (q (q (w 0xcdc22445f784ce 0x121c14486be9183 0x2bc6134289890a 0x12043bb868b0d82) (w 0x13fc28984b311ea 0x24d42ac86c30d7e 0x1214116841304d6 0xe624382890072)) (q (w 0x1adc22a82a7089d 0x1dc0af86c30d8e 0x115415381808513 0x1b0c36386b70512) (w 0x24aa0c0c07702be 0x121435f42898c1a 0x1b0c0478289054f 0x33a42d3428980ee))) (q (q (w 0x171c39c828110ba 0xa2457185cb03ea 0x151436186b703b6 0x109403b83450302) (w 0xe636284870072 0x17420c0c4131645 0xec461f42899892 0x121c2408216889f)) (q (w 0x1b1401c84850d7e 0x85e1df86b08073 0x2eca22ac9231565 0x2ff42d3c8b50542) (w 0x3e00782c08c1b 0x313a42ec1db15c5 0x217460683fd0a36 0x154449080b30162)))))) (q (q (q (q (q (w 0x217612d8345096a 0x23f62e985e304e1 0x1eb2490c1db14c5 0x248412a825911a2) (w 0x76c3df87791a02 0x248608288fe91a3 0xf1a491c58f04e1 0x24ae1b0835f04fa)) (q (w 0x1754338884509bd 0xa1c24e864d089a 0x2e744e182c9091e 0x19d4272449d8cda) (w 0x4143c289208cdb 0x6fc2724845865e 0xaa444049218b86 0x96441142a9828e))) (q (q (w 0x95466c493b84aa 0x26461f08cf09287 0x1af2504c4ab0f25 0x1b1a508c0390ad6) (w 0x222c1cc4a3f8aba 0x15a43618a11068a 0xe42ae86c70072 0x2afe24386c29423)) (q (w 0xaec1ae8325078d 0xa7c3ef86150bf6 0x1afc36082810ba2 0x14a41a284850902) (w 0xfe403b80950072 0xf1e55f83fd07fe 0xe64181c4b50605 0xf1e55f83c7068a)))) (q (q (q (w 0x189c3bc86010b4d 0x169e14083450c46 0x121435f82810139 0xf1c1a28399053e) (w 0x1ccc321409d957e 0x188431185130ef2 0x113414083451782 0x7c42898642878f)) (q (w 0x14fa0f8c7790e66 0x264467645d18486 0x188635e8afd0d7a 0xf340c9464383de) (w 0x147c4df8bbb19aa 0x2b5e04a86da957f 0x2edc1f884b317a1 0x7c4311865910da))) (q (q (w 0xa7c1a2844d0502 0x1b1a153c2a710db 0x2844153409d813a 0xe404e839900ee) (w 0x27621089a88073 0xa9e26f88af0861 0x14f43f484ab0139 0x27628f82430a7e)) (q (w 0x7c6226828103e1 0xdda154c0b30551 0x174c39c87df199a 0x46414087c68733) (w 0x1f163e2835e9423 0x311a547ca8f0855 0x2dc43bc8b9d0c76 0x169c41f82a11766))))) (q (q (q (q (w 0xa041a283290b62 0x16c602a89628b4f 0xd7a4b1c32b12cd 0x19b23bdc3450ef6) (w 0x120c386466d8916 0xc4c4df470d88fe 0x2b624b3c51f0aaa 0x30646684ad9868a)) (q (w 0x15544df84b307e2 0x32da571c29f0a3e 0x13d43e64b238f7e 0x4641408a1116c7) (w 0x6c60d882249423 0x9b44128a091351 0x1b40be4a09937e 0x2d9e1cd82d080db))) (q (q (w 0x10aa2fccb710bf1 0x197415b4b778c76 0x2e4608c85d90b72 0x2e7e3ef87531939) (w 0x24725ddc4a502f9 0x2e44607491d83a2 0x1adc3608bcd84b6 0x92c2658b7497db)) (q (w 0x1e5c46744cb8486 0x1e5e12d880304e6 0x2dea273c4e716e9 0x303c0a28bc904aa) (w 0x187c08981170bba 0x76c1a2835f0f8a 0x129427347c58282 0x77c0ee8c6489cf)))) (q (q (q (w 0x15a42734bf589ea 0x187608c861c89cf 0x2eca132c2650ed9 0x1db63ec8bfd199e) (w 0x30ca5d9c29f0b89 0xf1c0f885fd199e 0x2844140847f0d82 0x1afc1058569068a)) (q (w 0x122c1d0861c878f 0x187628f8a510a7e 0x1b025f6c47f17d9 0x15a423f86c710da) (w 0x1ad435f83c717da 0x2fb667b80fc878f 0xf1a602c20b0ff9 0x20fc37143c78906))) (q (q (w 0xa7c0f8886d0c46 0xf1c35941f1868a 0xd14442876c878f 0x32ec121476d8502) (w 0x32d2607c53f10db 0x30565b885bd0e72 0x264260bc4d116e9 0x135446d499195fa)) (q (w 0x25364a68ae09833 0x75a4fbc3f113ed 0x6ae03d80730356 0x1cb20ebccf70bc1) (w 0x1efc39c85e5198e 0x7240f988070b8e 0x22fa2f0c1db0232 0x2cc09f88d10b6a)))))))) (q (q (q (q (q (q (q (w 0xfdc1f9849d16e2 0x12760e483450bc2 0xde425d8aa30c4d 0x2dc46198b9d1386) (w 0x23461d183f9068a 0x2a8e2da86231969 0xd141ad88d10c26 0xfe408c85e10392)) (q (w 0x253e291894e91a3 0xfa625483e90a75 0x27fa408c4b51021 0xb5c4e749ff896a) (w 0x309e5a184e11843 0x265c35284f51659 0x189c336853a932f 0x1b0443187210742))) (q (q (w 0x1afc363847d0a3e 0x284436181c90652 0x310c0a6466d868a 0x22fc0b5819b00a2) (w 0x12743b685bb0cf2 0x23c04b87130232 0x10aa24ec1c90652 0x18ec6678bfd1762)) (q (w 0xca414086130bfa 0xe8443681948b77 0x656218842b01fe 0x1db62598b5511b5) (w 0x18fc2f6867509c6 0x16ec36981950c8a 0xca404a8089093a 0x2ec20cac46b0392)))) (q (q (q (w 0x12761ad8ccf17fa 0x12240cac47d0329 0x1c841ad8b448b77 0xca41a28863053e) (w 0xe8442784e490db 0x147c528853f0916 0x2c244b387d2909f 0xfa4427824304da)) (q (w 0x21b438c86d50a3e 0xca40e481950b76 0x65633680950d86 0x187452884ab0e1d) (w 0x19944d486d70496 0x27dc58486ed04da 0x92e1f883450e3a 0x19ea2ddc0511819))) (q (q (w 0x12cc1298b4317c2 0x7243638bd11612 0x6541f8824b0652 0x10ac1d08c0e832b) (w 0xa04306424b8a3e 0x18ec3bc8329068a 0x1b72306c63d102a 0x1b24125860d08fa)) (q (w 0x1eb2125c3290f9e 0x6640e284b703ba 0x90c27284df03ea 0x14fc44d86750916) (w 0xe8c31586270a76 0x1c8443683a1075e 0xd1412586df10c6 0xca43e786c90a3e))))) (q (q (q (q (w 0x133c0f886de8497 0xf5425582d10dba 0x90c0c982eb14a2 0x2f4458481b31352) (w 0x1f3c364824b07e2 0x1b8437183290a3e 0xb8c33f4195832a 0xd145088be683e3)) (q (w 0xe8457e81928497 0x173c49a87d90ea2 0x92c37481db15de 0x147c38289910da6) (w 0x190c23e83451422 0x150a125c6c7032a 0xf56121853f129e 0x5a2306c9910e11))) (q (q (w 0x66431b80510286 0x33043a883a107aa 0x188c2de889b0ef2 0x98c37343d58c56) (w 0xe8452887c50956 0x2c240d981930486 0xf541bb83f117a2 0x147c3828707053e)) (q (w 0x7244c883451422 0xa0c5fa43d58c1a 0x1fac32e8cc115de 0x18ac31186271136) (w 0xb3c1f581928c1b 0x2c2459581b30596 0x18341bb83f117a2 0xd643688707053e)))) (q (q (q (w 0x306230ec51f068a 0x1d7c3a8463792ce 0x64c14f83a106ee 0x18dc28f83450d82) (w 0x1ac2321c61d15fa 0x1f7c23684f515de 0x1d4430f86151136 0x93611a824c8ccb)) (q (w 0x19b628f879917d2 0x19b41d086650d81 0x2c2459584b30596 0x187432183f117a2) (w 0x1b1c310851f07aa 0x65635981950496 0x1afa0f8c1f10a75 0xd14508824b88fa))) (q (q (w 0x187644586c087ab 0x33043d646218d86 0x1882321c89b05fa 0x309a310c3d5068a) (w 0x186c44d86751982 0x1af2336c1c90c3e 0x17da310c1950c42 0x19b4495415782ae)) (q (w 0x12d418183ff07fa 0x284429486c30d82 0x1b2621280cf068a 0x8dc3ef8c97044d) (w 0x12ac270817d0cde 0x14ec29f81930916 0x150c0c68468846f 0x13ec291817d0956)))))) (q (q (q (q (q (w 0x4e455e418d846e 0x13fc245822709c2 0x5ec133853f0a86 0x2f0413d80af031a) (w 0x19b430686b706c2 0xff41d086b110ba 0x12d4181866507fe 0x1b0c0e486c1053e)) (q (w 0x6361a28a110a52 0x1afa11bc1db15dd 0x18841ea86c9031a 0x6360ca83451422) (w 0x1af423e85a70d7d 0x234456c43618d86 0x18b40ed8c3287ab 0x1de439c835d0e5a))) (q (q (w 0x1d9431d86390542 0x11a61fc8345188e 0xa6c18f82fd11e1 0x6541b0818c8537) (w 0x1b0c30e86bc86c3 0x6541b083450957 0x16bc0cd814c86c3 0x5ac1bb85810572)) (q (w 0x188c3388aa3117e 0xd142f086130b6a 0x4640e4808f012e 0x151c27142b98502) (w 0x184c2f2867104e2 0xfc408584450636 0x72435f82810572 0x11f467683e10d86)))) (q (q (q (w 0x11ac1b0818d032a 0xe6468389168573 0xc6c5a1866f0fbe 0xc0c1f8810b088a) (w 0x1b041f0829f096a 0xae41a286c319da 0x1acc0ca818d06c2 0x6560288724831b)) (q (w 0xfdc1f98c0d1992 0x1e0424e835d0856 0x19cc33c8779102a 0x23c19483450ce2) (w 0x95c12e86428573 0x2e1c3f6867b0cde 0xca40e486bf1022 0x1dec1d783a307f2))) (q (q (w 0x28fc35e83451422 0x44c60a43618ad6 0x273c16486050bf6 0xebc1d1849d0976) (w 0xae42348b4309ca 0xca40e48529068a 0x1cd463842b987aa 0xbf425d89488733)) (q (w 0xae435e42fd863e 0x15ac51f86c306c2 0x2d0a0c6c6b3031a 0x186c2f686750eda) (w 0xae62ae81c90c3e 0x6361e3818d0d69 0xef41b0c887136d 0x16f41de43c7801a))))) (q (q (q (q (w 0xb146698605180e 0x30d21dec281124e 0x1e1413c43d5896e 0x7ca24ec10508d3) (w 0x1e240fd44fb8226 0x1efc46781f48a8f 0x9c42f185e50ea6 0x96c3c481f48b4f)) (q (w 0x10545e245e183b6 0x18760f2868e8c1b 0x2882310c38b1845 0xe34609462d883e) (w 0x132e2af84ca8c87 0xada090c0b30241 0x9243d742b78232 0x285c0018a868ccb))) (q (q (w 0x1504282836f08ce 0x8241f3820309fe 0x2492233c249014e 0x2bc44ee466d8ad6) (w 0xeae08483aa8d1f 0x2b7a364c561157d 0x40c2ba46d182b2 0x1af40e483450d62)) (q (w 0xfac1cd89bf04a6 0xd64175853f0742 0x20921cdc55d0a3e 0x11fc36145759976) (w 0x223c19482b88dbb 0x1edc1d086bf15f2 0x147c0f78529019e 0xe6a36fc6dd0aba)))) (q (q (q (w 0x1b221cdc55d0aea 0x1b7c1cd85758826 0x1acc363847d0dba 0x204110439b831a) (w 0x80c09880ad19ee 0x7941158899118a 0x25d41358ac8815b 0x1b1c0f2822b0aba)) (q (w 0x2822364c39b031a 0x209417546df87e2 0x106413686e185a2 0x206c46d870f8842) (w 0x18543ef89c70966 0x1edc35847198aba 0xd7a392c3a10766 0x157439283450e32))) (q (q (w 0x1c3c50447198a3e 0x1c3e2ae87190d7e 0x1c661a28ba918b1 0x15741a2870f15c5) (w 0x104c504470f8d82 0x1c3c35f86bd0e6b 0x1adc36081410e32 0x1b2435986c70aba)) (q (w 0x33f21cdc18d0736 0x235435887d10da2 0x802364c1e50456 0x150a387c24907c2) (w 0x9241f0889908c6 0x12d44cb8ab28ea3 0x2b440b187188ebf 0xe4c5564163868a))))))) (q (q (q (q (q (q (w 0x1af23b2c35906e6 0x1b2623e84890d92 0x12aa3b6c9a50c89 0x1ff43b283450d92) (w 0x2322255c6b703de 0x1b041408163053e 0xd14241847f0d7e 0x262421b89c082c7)) (q (w 0x22641008111031e 0x79453f810d104a 0x16f430085b10d4e 0xa0462c861f0c36) (w 0x2ebc1a2847d0d7e 0x15ac0b186c30392 0x80625581ef0ffa 0x87c05781391319))) (q (q (w 0x91c4128cf712ee 0x12243608751015a 0x7940b186c30402 0x7bc3fe834506b2) (w 0x2b635b84ab0ad6 0x1af45d9847f0d81 0x80662587c882c7 0x10de19280531041)) (q (w 0x180414088b51192 0x138a255cc590c36 0x291c2f245b19842 0xff40588c0d04e2) (w 0x5040908aa1131a 0x1f3409d8ca68d93 0x13b428e87ff18d2 0x120c35f475189e2)))) (q (q (q (w 0x1afc0a087188ecb 0x120c056847f0d82 0x13d40f082008e33 0xff425583750422) (w 0x1d442a58795097a 0x1d4c32889d119d2 0x185430d85dd0e72 0xbf41408c590c3e)) (q (w 0xd1436186bf0392 0x11f438c80ad04b6 0x72417e86c88403 0x96c1a286c30d82) (w 0x1acc05687190402 0x2eea056c18d0736 0x90c29f85430a46 0x2b601c80ac8403))) (q (q (w 0xade3ef85b9056d 0x18621bac4ff044d 0x11c21cdccf712da 0x10dc16044ab947a) (w 0x104c51244378576 0xca40e484688a47 0xfe41d98aa888d3 0x1f441a286c70d62)) (q (w 0x40c35846198112 0x2bc35e86190d93 0x270c61e82c88c33 0x18e463f4719973a) (w 0xde455487390746 0xfcc38c4751868a 0x212a38cc75107ee 0x22411587d10c32))))) (q (q (q (q (w 0xef402980988c33 0xbf423e86bf0256 0x58c36183290392 0x20f4360807d0166) (w 0x1acc36386b71766 0x1af430c81ef068a 0x334a0b1c0ad031a 0x4865d581210aa2)) (q (w 0xef614f8141191d 0x1c9435f8bab0d81 0x15462ae851f08fe 0x224230cca390d6d) (w 0x1afc36183290572 0x147c1a287b70742 0x270a15cc5510aba 0x122c1f588b1072a))) (q (q (w 0x147c3c982eb0a7e 0x12cc4e343958aba 0x178c2aa86c10fbe 0x20945fd826d1976) (w 0x7242c08583072a 0x1ac436180930206 0x1f405987250d7e 0xe562ae851f06b2)) (q (w 0x4fc12988fd0429 0x1c641f885831612 0x23408181c91552 0x1afc35886c30126) (w 0x157428f83450e4a 0x154430c82b9072a 0xb442108a08827f 0x157428f8ba707d2)))) (q (q (q (w 0xe562ae86de8573 0x1b0c1f5c10308d1 0x120c15c83950d62 0x58c0c680ad027e) (w 0x58e1208178827f 0x5aa09fc13f0d65 0x9b433e417986c2 0x4fc35e42418842)) (q (w 0x1b0468686be827f 0x33dc53f821f0272 0x58c46380af02fa 0xd1411581e51096) (w 0x58e0c680ad0112 0xf841248ba5140d 0x58c35b42b98ad6 0xd8625182d082c7))) (q (q (w 0x17921cac0510e29 0xa6c1388cd319b6 0x1b0c14081c9072a 0xd1423f86bf0d62) (w 0x1acc04482b904b6 0x1ac409086c08537 0x96c359829b0d7e 0xd1415c81630d8e)) (q (w 0x63409f80ad0112 0x13fc3fe82028243 0x58e0f787ef0492 0x17ec1fe8c0d086d) (w 0x245c18182fd0286 0xa7c25a81c9131a 0x1ac436086c3011a 0x212c241847d015e)))))) (q (q (q (q (q (w 0x1b1c35986b70456 0x58e044834502c6 0x1f7c23e83bd0d81 0x1b0c0e482710bc6) (w 0x1b1c359825b0906 0x63409f80ad02c6 0x148c42c40ad8242 0xa04226829f0742)) (q (w 0x15d435f86c11756 0x1cd428f83450d66 0x4fc0c680ad0ad6 0x4866258458815b) (w 0x2b209fcc9b0e85 0x6fc18040ad8072 0xb7c14a4163838a 0xa560868716831b))) (q (q (w 0xa6e41289db02f9 0x7ea15cc0af1649 0xd4c47443958f7e 0x7ec08f8630877b) (w 0xe542da44379972 0xcc0a6439582d6 0x147c2ae8c0e8067 0x3212291c6c70947)) (q (w 0x22fc63880330922 0x95c12e85b90cea 0x4640fd85470b9a 0x4641ca83290392) (w 0x1ac41f385230392 0x1ae423587d50206 0x148433f4033815a 0x11245cd8b3b05a2)))) (q (q (q (w 0xf643ea80ff072b 0xcc35e83910ad6 0x1acc35f86c30d72 0xce23f80ad0d6a) (w 0xf44291c3e305a1 0xce23e80328a8f 0x1eea2a8cd110861 0xdc21a9c09f06a6)) (q (w 0x19ac3a74575804e 0x2f9403946198a3e 0x3f2075c0cd01d6 0x1e2335c41100d6) (w 0x1e603580fd060e 0x131a0d4c1a902f9 0x71464543078326 0x17408580ea898f))) (q (q (w 0x9cc263827881d7 0xb7e16f8296898f 0x7d233ec0a50011 0x1204019467f83ba) (w 0x128e1f384a28067 0x8c236fc1c50bc1 0x1ae4105866d0902 0x7242f04715815a)) (q (w 0x1204359847f0d86 0x64a2f0c0330d6a 0x2f4413684cf0a8e 0x2b435c83f11612) (w 0x174238bc55d0a3e 0xc1c36145d187ce 0x10b421883a10652 0x32ec2e886b10206))))) (q (q (q (q (w 0x2b435c85cf0f02 0x1ad40ed81f50a3e 0x178436387170aba 0xce01987150d7a) (w 0x2dea183c28d05a1 0x1a022e7c1190226 0x17862b5839108fa 0x2c943a485d70fe9)) (q (w 0x178238ac3f904b6 0x76c2e745e188fe 0x186460b85d08b9f 0x1f0238cc51f07ce) (w 0x10845e847258996 0x26a3a8c4cf0e93 0x307a04dc5730b2e 0x4240714597869a))) (q (q (w 0xdf401b887e81c7 0xde23bdc2a100a2 0xde604d8cc5069a 0x272a00bc017078d) (w 0xde43fa810313ce 0x1ce43a9877b198a 0x72400b832907f2 0x1440ef8580878f)) (q (w 0x9c40b581f31916 0x204435f81190922 0x171c3378b4318e2 0x5c1e385e30b66) (w 0x1b0c19480ad0392 0x178435e84810d66 0x82c04480ad0d72 0xf1e01986c70d6a)))) (q (q (q (w 0x1f404d81030f0d 0x96c38a80170166 0x1acc19483f90392 0x178435e86c70902) (w 0x1b0c04480ad0d72 0x1ad401983c70d6e 0x11a436e407d88fe 0x1c6435986b10206)) (q (w 0x1a221e3c55d0902 0x7142e0857b0166 0x9cc13c825504b2 0x191431c85ed0e72) (w 0x24404581030862 0xf1c35b84a30d62 0x1b0c19486b50e2e 0xcc04485e10d7a))) (q (q (w 0x11fc05686b900fa 0x1f602a81688067 0x27aa1e3c06700e5 0x2244d544a38166) (w 0x7ea344cb230c26 0x2d8238ac613120e 0x1e246284719852e 0xf441a883688ef7)) (q (w 0x1e1e00981228f0b 0x1e407a839d01f9 0x2bd43e9407980d2 0x29dc28f81931612) (w 0x13243a4439d94fa 0xe741e8874985a2 0x9b40c9439d94ee 0x13dc41f47898a3e)))))))))) (q (q (q (q (q (q (w 0x192c44d873918a2 0x2bc5c047938caa 0x1e6610f82210272 0x195e4c3865711bd) (w 0x220410984f30955 0x1eee1ce86c68957 0x2a723e0cbb919ed 0x314427e84f51706)) (q (w 0x46439983d90d12 0x1f1627e83688d13 0x2ba23e4cb0103f5 0x1efc34447cf880a) (w 0x1f4e0a089868d13 0x1fbe08d828508b9 0x1f7c1be88f3130d 0x1d323fac29f0e72))) (q (q (w 0x1c62307c60f06c2 0x311238cc3d90052 0x20405548118966 0xa6e65d829a8103) (w 0x2d8238cc4fd0e31 0x14fc543882189fa 0x7fc054883d95a6 0x19b41058230909f)) (q (w 0x122c3e48ae090b3 0x9ec600485d8232 0x13f421b83690b9a 0x30b40b34437953a) (w 0x226c40f81f318ce 0x9418a865500ea 0x10fc570800b0042 0xcc424584eb150e)))) (q (q (q (w 0xf64307874d153e 0x1a242da81190722 0x260c40f816a862b 0x183c1988b2682d7) (w 0xf6442744eb87b2 0x7c459d87188c1f 0xf64594474d87b2 0x267c3c2486d8722)) (q (w 0x118441047858a42 0x11861ec8ad30a7e 0xc1c6728b3916c1 0xe44230482187b2) (w 0x1dc6207877088c3 0x3142440c40f088d 0xedc219488789ee 0x6ec13b43b78646))) (q (q (w 0x2d7a445c2590377 0x2245c948b180aa 0x1ac2464cb230a76 0x9740dd48d1814e) (w 0x23560e8817c8377 0xc0a46fc5970135 0x14fa181cc4f09de 0x7144a147c58f8a)) (q (w 0x392474c27904e6 0x3142174c2e91506 0x70c3d648f183ba 0xa943ae48f3837a) (w 0x23c46254907896e 0x23c663888bf0336 0x1e2493c31d0861 0x12d45ee407983a2))))) (q (q (q (q (w 0x24d600a809a9257 0x2a2a4a4c0b11945 0x2edc4c385bf0346 0xaec008828a929f) (w 0x17bc604428b8586 0xd34665496d8516 0x4402b85950aee 0xa7c4ae82bb0586)) (q (w 0x25d601986c092bb 0x15e24c4c33705a1 0xd441cf498d869a 0x15044dd8206873f) (w 0x21be081886e9323 0x1c841be8a0f1319 0xa7c46486230cb2 0xe661cc8ae09193))) (q (q (w 0x1efc413867511e1 0xfcc2f285e70bd2 0xca4234827907ee 0xa7c3c944698392) (w 0x12fc33189e68f27 0x20fc0a583a70c56 0xfe4181829f10ee 0xd2c331414b8206)) (q (w 0x40c0a582f11496 0x198e1fc83028297 0x1b1a43bc39d0911 0x1af435986c11766) (w 0x23c243bc87711e3 0x1b2243bc8770aba 0x122c3a7846907ce 0x1b0c08c83290732)))) (q (q (q (w 0xe7436086b30d7e 0x52c16844698d7a 0xf9c1e883e30d62 0x9ec13f88c90742) (w 0x2b8422e87ef0916 0x113408c83f90f26 0x135c29486bf0d8e 0x1b0a0a5c6b30d82)) (q (w 0x1e4e363874f8cc6 0x11a435e814b0d82 0x15a43c9414b90ee 0x1b040a584698aba) (w 0x10da0a5c6b50d7a 0x261c42e8143027a 0x1a2418a86590112 0x15b435986bf0722))) (q (q (w 0x1b040a5848907b2 0x19b442c87fc862b 0x1f020a5c14b062a 0x1fd431c842d0742) (w 0x1ff435b81e50f32 0x40c3dd83f90b8a 0x1acc35e86bf0d62 0x52c347829f03de)) (q (w 0x11a435e43158912 0x1a0218ac6c1062a 0xe44336860f09d6 0xc542b583150296) (w 0xc561fc83ea8297 0x26fc25983f10aa1 0xca1f5c51f0aaa 0x11fc0a544378d1e)))))) (w 0x10c43b683ea88d3 0xca40e487170206 0x1a3c36186c70d62 0x3eb8066)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,767548818549701475573201682436),(2,1026939476591943827),(7,1477219165248200709),(11,4169401036213244305413),(13,7674638256168252850309),(20,990910679573217413),(25,139103724535895),(28,11342110805),(34,126457663250575),(38,7305658333200229924999),(50,56825896815999337094086789),(54,102266125279367),(55,113260906021007),(59,92914571714612),(60,42207877481547381159018757182532493448),(62,1333091880732508177),(64,810733704968315012),(65,140204712886460),(66,57732997103667068974366868),(67,118209647976595),(76,1918587496001439842308),(77,3099179116718851145732),(78,9445881522747860172957),(86,16979255381),(108,62870636581021727692275848),(113,9335043388883103547537),(116,8228238735114278961292),(117,68007870329103000978653317),(119,563012082338471968),(123,8302034716959037333646),(144,7220817623877866079342034374049838),(149,4169419077552741957661),(159,945894393560868001294238335014),(162,1396172513025081391),(164,17531416839961858464342022),(165,9335088454569949462615),(169,314465485176778209904411656236),(171,1040432131183337622),(176,96725502829749450922336293),(177,224857711657009),(181,1333197440761012260),(184,37783101282035265012547652),(186,216057927548972),(188,34155733378734739530481672),(189,103915929854108),(192,9445881507354093748381),(194,115463853326540416083222550),(195,1026918033095172228),(198,116562259910788),(199,125355601207437),(201,9445872513898734149806),(202,12101573072442370629639),(205,1657386790648406055),(207,1720550988039798831),(210,1612345298024652847),(212,105015844151468),(213,594274089346039146732810502280),(215,69521425837986203972141206),(216,8818399452329718177942),(218,131957436235919),(219,7010555477762455486575),(221,1441221702901375008),(229,508966136084504593),(235,1040432681274671254),(248,77380587633869427754893521),(251,11363649242107862130708),(256,9445872508950931685533),(267,85770296336469),(279,7342632904285098229892),(283,1387155418165714973),(285,1013429776953229457),(286,1148517422460141725),(287,103915996954781),(288,140204511453359),(289,139100905914525),(293,1892452),(294,860291444757594268),(295,1135011022027194523),(303,945882303675396962261567692846),(305,140200551833772),(306,17114325164),(324,4686036006804967432279),(325,99143871148965503710101574),(330,9335137992517053251729),(333,77380661434351573135696044),(339,34156213174251582665654304),(340,3800421137435417001991),(347,128463605808585524549951529),(348,1396198906136027189),(350,12101519022650443743240),(356,224306412503116),(362,1477231810236170308),(365,1010270297401675909507230244912),(367,125358352932996),(372,4624934147632103109475549521879188),(373,140204712763580),(377,1657386792527716423),(380,180326282944580),(381,123324527485173324740878398),(382,572019280922140720),(384,224854020571180),(385,572019281996005463),(387,1031444175731146949),(390,972895731106570390),(394,4685981954812271730717),(425,1139529467276009619),(432,1139543212782469326),(433,37782916805584029322084372),(442,1130507972356915350),(444,6936816843473492809313983179833348),(458,5192923328738667936555834258661536),(460,34156139364759487774007332),(461,67102135271650004267352209),(462,1153061709319905493),(463,1148538865957118109),(469,779215654804922503),(475,1585320400316006429),(478,7859114702455671259283),(481,29017651170518961356374044),(483,7674566190327542120583),(487,123709890871453),(490,34156250045217882449068076),(500,9445872513899338244253),(501,5192923328738778562925395954032681),(538,37783101318059662709833774),(539,9445872503452903645271),(551,4612194980717128228946),(554,13245334264205454065726),(559,13134644792563807584292),(560,9445872502354197782716),(562,13691822245),(563,1139527816062607517),(564,9335137994165850538071),(566,1612349146651181143),(571,9445881521098123174022),(572,571993588077150685763036659862),(573,1040455766186188839),(589,33853944789819433645621292),(590,436900846270545937),(592,1139543212782297220),(593,11437373169107428777991),(597,31133049903827740552118294),(611,1819630179841876000),(613,9408979020801432281245),(620,202864056467488),(621,122115602805093649527840881),(627,1148557009375568055),(636,3800484194429753286741),(637,1387137825644060713),(657,1139532216391082190),(659,9408969982265559056532),(665,37783433323425291303231529),(675,139103053717710),(678,10920963408737201324040),(680,34156213124710336557350944),(697,213856219611140),(698,8117540287062857785477),(699,216055242866692),(700,243207025469734916),(701,218254266122244),(702,1873552976028237894),(703,213861052039244),(704,222652312633348),(705,224851335888900),(706,107606942218116409841975316),(707,1878069770264682516),(708,3579082725450534387744),(709,37783101282034714451288105),(710,1391681010508931092),(711,1445717610041311280),(712,4686035998007800537158),(715,1540282755446136851),(717,7748456756011550802067),(718,3318043),(719,3416349),(720,3547421),(721,3350817),(722,3252517),(723,4685896367175616561172),(724,3350821),(726,3252519),(728,61147003104704681321083656176239247404),(731,1589797059492626440),(732,3481897),(733,27203967239140393892331529),(734,3547433),(735,216060075294796),(736,217707194990636),(737,222105241501740),(740,34155733495849772264980502),(741,563000536660877332),(743,51509349549918677013035279974718914564),(744,9445872513898264248477),(745,3383607),(747,3137847),(750,3547447),(752,1139537714418983060),(758,3547457),(759,3252549),(761,3252551),(763,824256600089084054),(764,1472723810951274502),(767,1531279404482338836),(768,3481929),(769,2941257),(771,222657145061452),(772,3318109),(773,217709342736460),(774,1148538315932745878),(775,5192923325111779756711257459564693),(776,940903648830014760769889140861),(777,1878056574514536489),(779,193520556802065),(780,1153061709319733421),(782,959367338091946117),(784,1139534415213011077),(786,3449175),(788,1544804499565822014),(790,1148557009375387829),(791,1878056575789867028),(792,93089243672388033121927172),(793,4649011904371877331020),(795,77380661434356521609183406),(800,436899746758918176),(801,1035949974516048078),(803,68915560935102388437680265),(804,563012082606710825),(806,15385071001765033975876),(807,3449189),(808,3481957),(811,31133566489221897969254408),(813,3449191),(814,3481959),(817,572019281996030039),(818,1139511872942481555),(821,8301967182756507205777),(822,139103322153144),(826,3481969),(827,76169374120719644240347284),(830,959353042293112966),(831,169328750534676),(832,633901773527669425848832401556),(833,9408668240540568223894),(834,16107307089),(835,1657393389933207569),(838,72845455256526777146785932),(839,1153060607123431581),(844,38388006967749042118574128),(845,824258248953725061),(855,131951059804241),(868,10469777441),(872,1040432681274720391),(878,1892464),(879,4685981931720245878804),(880,9408979008158189396142),(902,16174071908),(903,633901773084934034738583503005),(906,8458527442285836392602038306152484),(908,76473819383094722090934476),(909,38388006967746291124650022),(912,1540287703718486098),(913,12618036870511105556559),(914,77380661434357069687218333),(915,828761848849604741),(916,855785096552554646),(917,1720444885033271358),(918,1540282755446382614),(919,114860497212369227316109380),(920,15237582618667923464254),(921,3416421),(922,9445881522747860590773),(923,9408812373322977894598),(924,3383639),(925,1153061708514443436),(926,3800452665382459850760),(927,3416445),(928,14020966716625668907040),(929,14093884496544566927422),(930,1153061708313116883),(931,9408924968811891458255),(932,1148557009375412428),(933,959353042293014660),(934,633901773527669425848832401617),(935,1080933736470290519),(936,140204712976591),(937,3383679),(938,3137917),(939,3121521),(940,37783433377478385121067088),(941,140204713017564),(942,1612349146651205702),(943,38387564200847577482453030),(944,3121473),(945,123710025187532),(946,1974372),(947,3137889),(948,314473646385412920766806753312),(949,1544781406935744532),(951,4612235508163019161636),(952,1148557008704381135),(953,1148519072331514006),(954,107606942186586264648056868),(955,1148519072331612310),(956,3416405),(957,3726521555206640369705),(958,828760198038405174),(959,29319919527919614859722784),(960,3514721),(961,2892097),(962,77380587539282839859822805),(963,10773348923201055662093),(964,1153061709319733439),(965,3449173),(966,1013428677844287638),(967,1873550777474744352),(968,6494006103054195196039),(970,1720444884831944759),(971,572008833413857312),(972,470472832268456805746699124823),(973,4686036006804967432230),(974,229256563998812),(975,279253417023815712),(976,1878069770264944708),(977,387322213545590788),(978,38388006967750141026107440),(979,3023207),(980,1607847196626649136),(981,1855536379099480096),(982,3320765255823988736044),(983,846777897163399315),(984,959370087072440467),(985,117110136283270),(986,42540427933789595742189732397735125202),(987,9445872513898734067869),(988,175934678630432),(990,121510330744989),(991,3416373),(993,108202661326193491427246103),(994,77380587498748243787415740),(995,25692699239112873404039188),(996,196266382622740),(997,3984951637365872042066),(998,30528992889958886600376340),(999,77380661420846272550281435),(1000,9334881264245931221140),(1001,13208332683068834242601),(1002,4169419053360532946964),(1003,29319845709414273399390228),(1004,3514709),(1005,138544975421525),(1006,1013428125940752519),(1007,3383655),(1008,2941285),(1009,1720444883154198590),(1010,950360688727212182),(1011,77380587521269540660576461),(1012,139103053660317),(1013,1878047778421514260),(1014,38387564232372776082063408),(1016,8043753310768959438996),(1017,38388006967746290587664416),(1019,1715930838434857028),(1020,4612235508163019046932),(1021,4686035998005652791334),(1022,12415582260),(1023,1396185707164614694),(1024,27649359904),(1025,571987392601571360),(1026,563017030140674077),(1027,4169419053361137000486),(1028,2287612460464636952584),(1029,176480005865564),(1030,169330361147412),(1031,83023128215684),(1032,13209409119247152169047),(1033,314473646385412919117069566022),(1034,3449161),(1035,3579082725450399875080),(1036,3579091732649788833800),(1037,1153061709319880926),(1038,38387896201690914952200230),(1039,9664012297),(1040,633901773121827541580049457358),(1041,2140029502323630850052),(1042,139100905971886),(1043,3449129),(1044,1661854653530554376),(1045,959382182504931349),(1046,194072191909980),(1047,4612235510913610022941),(1048,846777896962129972),(1049,100615448477828),(1050,169328482099236),(1051,178676679950412),(1052,1878069771338817604),(1053,1603349094557589540),(1054,5192923325111779774727307115593860),(1055,12618144956902162448454),(1056,2793801),(1057,108210298332287599078989862),(1058,508960090515554321),(1059,62871706505693199774892168),(1060,13134545706772720951337),(1061,828762948898046100),(1062,99516339626118),(1063,42540427879315699914566099890743976085),(1064,1724931989905834064),(1065,37782363340203724858834988),(1066,3514711),(1067,631424986754742959875395158166),(1069,10920927384338698674214),(1071,9334881264245931221125),(1072,1396185707164639270),(1073,34155954870293305429254226),(1074,4612172460519632535584),(1075,12416524340),(1076,1531274456545656883),(1077,8855464076159572877366),(1078,9445872502354197782676),(1079,3578947602616963858461),(1080,279252317310812180),(1081,1585329197751697440),(1082,4612235510914549547037),(1084,9408924944619749482641),(1085,563017030878871584),(1086,563017030878756896),(1087,4169401048307872350216),(1088,77380661308242536427020448),(1089,1711436586065731629),(1090,3514697),(1091,1387164216137785385),(1092,2951794330158475034632),(1093,1441182120482775072),(1094,120411020517526),(1095,1531279404817883156),(1096,1531279404817883218),(1097,233653805105169),(1098,1396198901773951014),(1099,14020088513049064480837),(1100,846777897297813668),(1101,3547445),(1102,8449437548707872874653),(1103,100617461989524),(1104,562997787881807901),(1105,140751918506168),(1106,1477242806694625348),(1107,4612235508165166907412),(1108,37783433354950489835978772),(1109,940942028867029695485570678852),(1110,176480005750876),(1111,3023201),(1112,162730472669201),(1113,34155881083315910609518624),(1114,1477236208819634246),(1115,141295700902000),(1116,29319587432472643843104788),(1117,34155733486841473364394004),(1118,3984951637365066612804),(1119,10920981453922841731110),(1120,77380144799410672119685280),(1121,31133566403654604560826376),(1122,103366375415941),(1123,828761849185280148),(1125,103366375415972),(1126,104465887043734),(1127,1720444882952634419),(1128,117110136283164),(1129,27917680672),(1130,1085469776657350801),(1131,3800484193329906098198),(1132,113263389155483),(1133,1153061709319880894),(1134,1396146124611698710),(1135,6936816843473492813817582807203844),(1136,62870636653085369849487502),(1137,208915598639155),(1138,8449599696438547423365),(1139,1126024165952250003),(1140,1819630178901876768),(1141,117110270566547),(1142,169333045501972),(1143,1445708812874547232),(1145,34155475169369098174210089),(1146,1711436586065731685),(1147,14020088513050473963612),(1148,1013431976379195542),(1149,436899744141541393),(1150,20871364656),(1151,1441214007326539793),(1152,8781474434586324025489),(1153,1720444885033271351),(1154,14093884498192760496183),(1155,13208377720165559361615),(1156,68010194893611054185111712),(1157,4612172462718655832146),(1158,972895731307806868),(1159,38388006967746292735410224),(1160,1914089222039158820),(1161,4612235505416387600413),(1162,1612349146651058246),(1163,15237506057473788264470),(1164,12544348967910376710164),(1165,140752589611192),(1166,8892267488468502978696),(1167,14093884496544566927454),(1168,122115085093681933765263404),(1169,508966136889983024),(1170,140752589594808),(1171,1585320401457242144),(1172,196271215165548),(1173,14093884491596093415511),(1174,1013430327178879174),(1175,13135613059885548470292),(1176,13208440781556264263750),(1177,77380144799411771631329440),(1178,3099219652963989602310),(1179,4686035991410394767380),(1180,33249260460539738727956502),(1181,2324537475457372700676),(1182,42540407589477549259031706479166587036),(1183,2576175538225075449395465706487852),(1184,1860043277261791270),(1185,222105577119788),(1186,34156213174254881468710950),(1187,69521019982603231002017926),(1188,1787976884513071108),(1189,3800443658184345960468),(1190,34156213174254881670037540),(1191,7261414632850921361004237825884236),(1192,1657394489444892719),(1193,9408979020254293754028),(1194,9445746394417134698656),(1195,77380144799408473029337248),(1196,77379554463061318959366301),(1197,8523251547150365376687),(1198,7261949488229886841417075192561680),(1199,846777897163235461),(1200,37783433377477284535599152),(1201,1477234008655208465),(1202,38388006967749041380261936),(1203,1153061709319626942),(1204,8523224525002509566087),(1205,1612349146651090982),(1206,6652877967325561373997792987021382),(1207,1135011021691650204),(1208,8449437547608159715461),(1209,1076461478293684399),(1210,139100301344855),(1211,828762948898250902),(1212,4685968442362444513312),(1213,222855504344242878904793227270),(1214,1612349146651205670),(1215,7748766889280406320438368174661726),(1216,13577375657532561612848),(1217,131951059410985),(1218,1720444882952609847),(1219,1612345298226176038),(1220,1085491219885859022),(1221,208915733127260),(1223,77380661434328480975610037),(1224,42041906563379013144375681031152746644),(1225,116558702747783),(1226,104465887043719),(1228,1139534415213011092),(1229,1153061708312854707),(1230,4686036006804833083428),(1232,1720444885033402430),(1233,9445881516150320775340),(1235,1130533264211607716),(1238,1153061709319880919),(1239,846777897163571333),(1240,4612194980717127868448),(1241,15385147566807594008612),(1242,3136320334185749331972),(1243,1477242806694608904),(1244,7221379674953011468425913254453316),(1246,31131979875570177766735876),(1249,1837530776884428881),(1250,1139540462862303411),(1251,13208364209366676987945),(1252,1153061709117513823),(1254,175929444081696),(1255,37480722248671019093557292),(1257,1531277205727518788),(1258,12987079838376621506589),(1259,1153061709319692478),(1260,1148540514956067020),(1263,13208332681418425950249),(1264,8117540287063797440669),(1265,9335025395928627847325),(1266,13208440776058035019846),(1268,1396183508611162150),(1270,14056991010046415265854),(1271,1711437685778686053),(1272,208915598639163),(1273,14429642884),(1274,1148557009375576286),(1276,118209782145156),(1277,1878069770868924493),(1278,1612345298024325127),(1279,15680304481935450497072),(1280,140204712845487),(1281,1135029716073300092),(1282,1603340847884836932),(1285,945824576877196547209141010476),(1286,15385048483766427336781),(1287,1612345298225651719),(1289,1711436586065633325),(1290,1004420926618452022),(1292,169328482099220),(1293,972895727079120967),(1294,210015244632123),(1295,623989487689483388551901184148),(1297,8892262985418631422092),(1299,33853944789827131569438764),(1300,222105241526313),(1301,1531274456948449348),(1302,31133566412661804285370376),(1303,1531339877957410884),(1304,886432171481282684980134993958),(1305,999917878961037335),(1306,8412688192243149996164),(1307,623994625845600194305648066696),(1308,9408979013654204031144),(1309,4686035998008270356512),(1310,2941239),(1312,77380661380303427724550301),(1313,1824027674583752780),(1314,1783495277937418316),(1316,120960709206164),(1318,1139543210634682525),(1319,1148536114828992690),(1320,140204713017532),(1321,126039925673816749930881092),(1322,13577366650332836921392),(1323,1080987069898653895),(1324,1130504673687797908),(1325,999917328869679127),(1326,126035128889805808591347780),(1327,1878060425020194884),(1328,72845455265533976401526924),(1329,279253416822571030),(1330,1711436585126035547),(1331,1589821251701473300),(1332,226503556464672),(1333,38387195049768031000723464),(1334,3023169),(1335,1080995317645164735),(1336,77380661434356521609445582),(1337,8523395679932774531204),(1338,1720444885033402462),(1339,9445881522748665798861),(1340,7674638264415596716172),(1341,8892267488468502978700),(1343,1040432681274720431),(1344,7859141737249454276765),(1346,1603350193599430733),(1348,1612345298024800335),(1350,1148538315999994054),(1351,30528956037008634526974032),(1352,131407076188294),(1353,1585320401456857105),(1354,828762947890700311),(1355,38388006967749042118557776),(1356,139103322177720),(1357,140202833805496),(1361,15348082927576656674823),(1362,31133418946813199999303688),(1363,4612194980717195395140),(1365,1607841698129043538),(1366,139104395919544),(1367,69521204589670402033369222),(1368,1612350795918622799),(1369,14093884491596093440062),(1370,34156213124709237045723168),(1371,30528956027997586645581844),(1372,68915560935102388437680260),(1373,62870636653085369849487496),(1374,1661888742552027174),(1376,6457112614906776092808),(1377,100615448576132),(1378,12282159236),(1379,972895731307823254),(1380,69520245219352135872135336),(1381,33249260510085932839911446),(1382,1544791303614152742),(1383,8265136760400524206236),(1385,9445872506202488479932),(1386,1616862093402554430),(1387,9371648620261259255829),(1389,8449437547608159789189),(1390,7969961830873688367239),(1392,1603340847884836900),(1394,9445881516150320775343),(1395,9445881505701805949078),(1397,9445881516150522241214),(1398,8191295734861366821014),(1401,1153061708313141438),(1402,1153061708514320574),(1403,9335178530960543547549),(1405,238047824592916),(1407,77379554490087314904318097),(1409,122060220833942),(1410,123709488251030),(1411,1139528917520588948),(1412,140204712902846),(1413,972894631594926228),(1414,30528992813381748808515604),(1415,1148536116775346326),(1416,279253416822439958),(1417,1612420065151172678),(1418,2924865),(1419,9445881507353825247377),(1420,999917878962176135),(1421,999917878962151559),(1422,122060220833927),(1423,972895731106242695),(1424,34156213174253781957345348),(1426,1396185707164639254),(1429,77380661420845722727334094),(1431,1616862088905768998),(1432,1130525566757953671),(1433,77380661308244735987212496),(1434,990910679572709523),(1435,1153061706366836926),(1438,8302034751047790600349),(1439,202317723713553),(1440,999919528296767623),(1441,1657386792661942313),(1443,38387453493361538668937248),(1444,72845344589573134576918664),(1445,175928370511901),(1446,69521425955105635693084806),(1447,824256599484973119),(1448,238051851051040),(1449,1148518522240155798),(1451,9445746363622755115089),(1452,140204712853688),(1453,126035018141776923609833493),(1454,126457663250599),(1457,30528513261094473547677716),(1458,93094298701837402898866196),(1459,122610379243724),(1460,886464203846024866999950450725),(1461,1837528577726980174),(1462,886453927976544622506294968343),(1463,959367338091905181),(1464,1842018980395655174),(1465,1878069770600489028),(1466,9445881522748464226476),(1467,1873550777609060432),(1468,8449626711987856973988),(1470,15385147558008279416877),(1471,1603336999258464292),(1472,3800484194429417340950),(1474,950360688592978068),(1475,1657386792662081584),(1476,77077802650529023699435670),(1477,140202833797304),(1478,4686036005155699957847),(1479,12544348973408069525524),(1480,11474338740137988890665),(1482,140204712583263),(1483,1337625720956575782),(1484,9445881507354093748384),(1485,9445746396616225054880),(1486,1837521980522930254),(1487,15237582624166085640230),(1488,11363649242107861958661),(1489,1148557009174143198),(1491,1153060607526084765),(1493,3800484193329906098217),(1494,1153060606586691772),(1495,140751985369269),(1496,29319882602901320300142598),(1497,4685936918815998140457),(1498,4612194980717128286240),(1499,1612349146651205719),(1500,9445872508950931742893),(1502,139103322218702),(1503,10846928735012546469897),(1504,1540287703248683030),(1505,1603343596529541197),(1506,999919528229519510),(1507,1396146123604934675),(1508,1396163716931960851),(1509,13503584176538181550119),(1510,4685936921012873895977),(1511,114861087508182335874703396),(1512,140204713033950),(1513,26296165952668867930267652),(1514,77380144799411770892746909),(1515,1139534415213011140),(1516,7464233777429770628539699872514124),(1517,15976758422209103831069),(1518,1720444884026613847),(1519,38386900045993434027507756),(1521,25568985136),(1522,123709689569425),(1525,14564368470),(1526,8191178622027588354190),(1527,1612345298024448007),(1528,14563328084),(1529,145686498689028),(1531,139103322169528),(1532,38387564232374426289029168),(1533,1819630175009447968),(1535,124833028351988749761298454),(1537,1153060608667254963),(1538,12416639028),(1539,1918587497101152796676),(1540,1783478785128718412),(1541,9408965508355497320620),(1542,3320796782121629925382),(1544,14093884498193834369086),(1549,1477237308465479748),(1550,13577366650333441073200),(1554,67103352950426848959185046),(1556,13577375657532226019376),(1557,38388006922700398239588400),(1559,13134545706773861802025),(1560,1153061709118447799),(1561,3136189716049103593478),(1563,33249260523574189116170278),(1564,15237506057474727665705),(1567,4612194980716792684626),(1568,4686036006804967055413),(1570,13209409048328652177495),(1572,1616862093603905637),(1573,34156176249234388490338350),(1574,4686036006804967432262),(1576,1387164214124494889),(1577,4612235519711112577072),(1578,4686036006804967112752),(1579,569519521424225365397653946518),(1580,1531279404348096532),(1581,169328750534692),(1582,1396149973305188390),(1583,14093884496543895789647),(1584,1531292599561445461),(1585,1540300898462031959),(1588,13134536697925339521029),(1589,855785096552529959),(1590,1585329197751713884),(1591,143617668984422448746939432964),(1592,1657386792527724585),(1593,175929444253737),(1594,1787976886391980036),(1595,208915598770235),(1596,855784546662424726),(1597,14093884498193834369118),(1598,175929444253741),(1600,1657386792661942317),(1601,12986944723789992796192),(1603,21476401184),(1604,1013431976379195575),(1605,222109872152620),(1606,4685909896117984157740),(1608,945894393560868001294238400574),(1609,115465624213973144219205694),(1610,11363433065476853497862),(1612,886420685468218481171663208511),(1613,1612356293946564646),(1615,15237474527328594223145),(1616,1585335794821341216),(1618,14647097629632178044934),(1620,250091091644622525645348741157),(1621,1657386791655301168),(1622,1148557008301703358),(1623,115465033918169381509677135),(1627,1387164214124421140),(1630,1148541615004565708),(1632,1387137825308483604),(1633,1783494178157273166),(1640,13208364209364596613161),(1642,9408979015306290380975),(1646,1148519072331612183),(1647,59243416400319521383055493),(1648,169333045501988),(1649,14020912673430140526628),(1653,1603338098971279396),(1654,98966516178965),(1655,9445881505701604622486),(1657,1013408883010084885),(1658,6494042131851214160008),(1659,12819292332),(1660,9445881521098123239623),(1661,9445872513898734067886),(1662,99515802632220),(1665,9371648620262064889941),(1666,13577312601638340788271),(1671,1616848896913981462)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753252,get4 s2753252 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753252 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa6a275c7510a8d 0xfac37184eb0c32 0x1af40a584690066 0x1b0c18a86b08537) (w 0x10dc14d86b3062b 0xa6e35e814b08d2 0x141457b82e71321 0x14344f1837109fa)) (q (w 0xf9c05384670492 0x1acc18a86c687d7 0x15740a5803307d6 0xaec23d8b86862b) (w 0x16d42fe867110b6 0x184c46944378652 0x11a418a86bc88f7 0x183c019429b8536))) (q (q (w 0x15ac1c8866d0bc2 0x13520a5c29b0296 0xa0452e429b861e 0x11a60e484e0862b) (w 0xa0458684f70f99 0x2d7411244eb8232 0x171605489708a1b 0x118c0c884e70961)) (q (w 0x263c4658a5105d6 0xd3c1c583808323 0x94c1f8854e88c7 0xe22258c225184a) (w 0x20341af44e78566 0x4ee09d8c6e8bc3 0x10462088aed0881 0x1f1a307c3b91769)))) (q (q (q (w 0x29c2344c1170506 0x13a41a046e38ac2 0xf3429d82cd059e 0x110c086843f0a42) (w 0x12c11343cd879a 0x14863998a0489d3 0xe04283847508a1 0x141e1408a0488eb)) (q (w 0x2bfa38bc30505a1 0x100c1e647518812 0xfec25d854e879b 0xe7e1e9839e8edb) (w 0x32b23c9c94314c5 0x2aac28347bb8816 0x141458547c1868a 0xde646f83788f9b))) (q (q (w 0x35e06b823904a1 0xe0211cc3a50591 0x145462942518a0a 0x199c24f47ef84b6) (w 0x2af45c3449f8602 0x172614f85c88ccf 0xdf23fac1c918a9 0x203639c89171392)) (q (w 0x316242cc5651861 0x276242dc4eb09e6 0x157431b485d8836 0x232619c8b3c90ef) (w 0xf0a16ac2d905a9 0x102c5d143c385ba 0xdc41d0853491a7 0xaea46fc27b08ae))))) (q (q (q (q (w 0x263654488f1853a 0x76c04780970001 0xc4418b8b888003 0x23c652431781fa) (w 0x25c151857a931f 0x13242734991811e 0x139e2ab855909fa 0x245a4cbc3050565)) (q (w 0x1d4c25a8c11152a 0x136626c8b86933f 0xca41d8831516ed 0x26a6533842a934b) (w 0x1cbe13e84930e5d 0x1732488c4ed1221 0x23e215bc5c7056e 0xb8422148f98816))) (q (q (w 0x1a4432785069357 0x112406d883c9377 0xf64340874d0156 0x26fe1e58442907b) (w 0xe2c41e49c18806 0x2726061839a907b 0x14c24e5c38f0701 0x76c58849d18752)) (q (w 0x276e2ae89d693b3 0x1cba15ac2b508b1 0x2ac43d6472f8776 0x279e1c6836c93bb) (w 0xd7c45489110c35 0x220c08e8ce09153 0x6062b281809223 0x15f24f5c3911535)))) (q (q (q (w 0x2c6218ac329062a 0x210460d457d8806 0x1f2a420c34506ba 0x1f2e29684ef09da) (w 0x27324fbc2a31369 0xdb2502c5350ec2 0x338a232cb0b08ca 0x13dc4534a078e7e)) (q (w 0x7e62c681f909e2 0x1efc39f88e318a1 0x229e3df8a068b1b 0x1a061c8886d0d01) (w 0x1dd63bc87330ee9 0x2372471c58117f5 0xac2ba48dd8282 0x1ec18580708aeb))) (q (q (w 0x281e0e481648617 0x12aa504c1c909b1 0x23d2508c141053e 0x226c34981f309e2) (w 0x123457086550ca2 0x28861a789e6942f 0xd3c015802713cd 0xc3c1898386804f)) (q (w 0xc4e2268b0c8057 0x14d2460c3d71181 0x93c07249e7892a 0x40413c40e581c2) (w 0xc4e08c8312849f 0x10fa3c6c34f0f19 0xc1a198c3310ade 0xf4c1b54a25882e)))))) (q (q (q (q (q (w 0x76c15b8c5087a7 0x28fe1498cde856f 0x291e3228bdb0c75 0xfb2525c27b08f5) (w 0x271a1f6c2cb059e 0x22b41274a5d95aa 0xe1c2e98894915b 0x28b40b482990b66)) (q (w 0x19c42768a5e912b 0x1d6624684df0eb2 0x276a457c8af18e1 0x1e0432949db84d6) (w 0x5044f48a5c94bf 0x271e4e386610bba 0x1d7e12d81410ebd 0x29ca4f4c0bb0011))) (q (q (w 0xc05549f393e6 0x26dc02882aa94bb 0x210a155c329116a 0x202421c5dd0cb6) (w 0x1e34340883d013e 0x1e361c7856b0c42 0x1d7241ec40d0885 0x1a443ef864f056a)) (q (w 0x11ca15ac44d0d16 0x20b421546038c06 0x7860f0813a8ebb 0x152c35288430d3d) (w 0x210e19d82d0905b 0x1fda0e1c1c309c9 0x32c06f47f789e6 0x2a345a082b294c7)))) (q (q (q (w 0x29ce061838894cf 0xc1453ec7450e6d 0xd3c1c043058612 0x17bc1454a83871a) (w 0x1f7c3a98c90950f 0x2fcc02b4a89896a 0x141410d83889517 0x1b8e20586e28437)) (q (w 0x1326264841b13e9 0x10aa4e4c1091391 0xd724fac3fb063a 0xac41c24a95981a) (w 0x7b405e82228563 0x1c8463a860a953b 0x19c254fc3f9097e 0x1486343848d0a42))) (q (q (w 0x2c0a516c1c71459 0xac2407cb1d101e 0xf5c1684aa18182 0x29760038a5c9553) (w 0x29da555c5251655 0x6cc40d4a778abe 0x6ce28f85570326 0xe34014880f1491)) (q (w 0x2fac1b54abd869e 0xa04246858486d7 0x181a2c2c7330ef2 0x14c41ff8c8b05ba) (w 0x2f7453a854b0a5e 0x171c44d87530d2e 0x6240d442dd8a2a 0x40c43a4189846a))))) (q (q (q (q (w 0xd2c5078a9e8353 0x1174390837d050a 0x1ccc312865b150a 0x11341fc869d0d3e) (w 0x3a11acb8d053e 0xdc1a58a9f050a 0x1c845db837d150a 0xfe414f8235130e)) (q (w 0x2054312869d0e66 0x3e226869f0cb6 0xdf41bb84f316d9 0xf1211ac7df0e72) (w 0x14b2163c3c9058e 0xf163628cfd077e 0x3da1e4c0ad0d75 0x2de207bc0cd080e))) (q (q (w 0x11a4361454b8262 0xf2435c44698d66 0xda41f28a5c8793 0x2eba312c5050f9a) (w 0x71c127465b8aca 0x67416b87ac8f9b 0x27c413c82730a6a 0xb3421147418e82)) (q (w 0x2c4c2ad42cd8596 0x14ba211c51309da 0x262a0c1c2710306 0x1d8612d82710ec2) (w 0x19aa43ac40d1911 0x15ac436466b821a 0x11862b5846090db 0x1a022bec3550af9)))) (q (q (q (w 0x106c18246818ad6 0x1e161e88784860b 0xc5a0c8c55d0321 0x29451f43178842) (w 0x29d620d8a7c947f 0x1dd21cdc1090735 0x29c17447758502 0x1a2604b868885d3)) (q (w 0x1f3a47dc10511f5 0x268a3e7c5670a4a 0x5dc4b749a384c6 0x145c1cb853092df) (w 0xc8e1918c82872f 0x60247bc51511ed 0x20b253ec3db0722 0x102c58c4a9f84b6))) (q (q (w 0x2b462b68ad2957f 0x255204fc09f1669 0x29824aac40d1356 0x42c41e433d867a) (w 0x20f61c7856b07c2 0x13f41658b311699 0x26fe20389be9357 0x111a530c305088d)) (q (w 0x2f02170c44305c2 0x6123b5c3450ed6 0x198432e85dd0d42 0x12d44e3418584b6) (w 0x2b4e5c88212938f 0x24be3bc8733125d 0x5823e3cb630f8d 0x2a3a0b0c5dd0bda))))))) (q (q (q (q (q (q (w 0x71c4044a8f8652 0x149420c855695ab 0x2b7e08b858295b3 0x194421b844b16fd) (w 0xa0408c861b0ef2 0xd1c1a48c0c8897 0x88a1b2c36506be 0x17b44714ae383ca)) (q (w 0x10cc40b864500a2 0x2a1463489b491c7 0xf542364ae989e6 0x93e0e6824e95db) (w 0x2bbe12b8be318ed 0x2bc625c813d08dd 0x123419287a91509 0x2bde4b98ac88f53))) (q (q (w 0x256246ac1d511a9 0x142c23b49598216 0x26ee4dd87ca88ef 0x1902307c1030c1d) (w 0x277a320c1030772 0x284427a84f71a1e 0x18ec277879c95f3 0x2bf612d8b4a8f3b)) (q (w 0xc8e4fd863b0645 0x162618e829d0b11 0x27ee1f9834b0efd 0x2a4a346c0610d19) (w 0x1d042194a93820a 0xb5c29647418772 0x11c216bc3b50856 0xd0c279821314b6)))) (q (q (q (w 0x12540e1421389ee 0x14b61da85be8387 0x1d02421c3351085 0xb3c55547418206) (w 0x2aae5de81b294b7 0x112046c08d1045 0xb6444b40458622 0xc461c589c085b3)) (q (w 0x1bf2411c5250aad 0x15b43f348978766 0x1f9e08881968adb 0x58644d81611069) (w 0x247a158c2b10011 0x149c35a491f9262 0x7860f181e09263 0x296a007c00f0e55))) (q (q (w 0x2943a549c1882a 0x2c0613d88488e97 0x2b4e0ed814115a5 0x2c4e1d883b90d99) (w 0x8c249fc3b5127d 0xe3c1e64b2383de 0x101441143cd8ad6 0x2c9e52184c69047)) (q (w 0xa641f883430701 0xec418a89a5187e 0x133c1568a74862b 0x2ca619c844894eb) (w 0x214a596c6490d69 0x32bc34a8aef1426 0x1a743ec81c912a2 0x145461f86230ce2))))) (q (q (q (q (w 0x1a12429c5850bfe 0x10e421e89650356 0x2ae40c785750742 0x123444f88c70c8e) (w 0x1b1c5d781e50456 0x1b443d9418f8cb6 0x72411581e5031e 0x1adc240847d0d66)) (q (w 0x6ae32486b2831f 0x63e240818f0d6a 0x1b1a0d5c4810355 0x227c0888439933a) (w 0x10f635a865b0d72 0xefc327836308b1 0x1f741e28cfd0d22 0x1b1c35d82810a2a))) (q (q (w 0xd8e044848d0a52 0x123435988530d8d 0x10f40448363068a 0x12040d586b50cb6) (w 0x1afc35b818f0d72 0xefc61f418f88fa 0x1aec1a2847d0d7e 0x63c1c886b9071e)) (q (w 0x44411f88ca8357 0x2f2c26281650332 0x139417b85bf0cd2 0x7242da867108d2) (w 0x44444f41998d66 0x1ccc2c2845f0112 0x45421c42f78502 0x151417e8aef0f5a)))) (q (q (q (w 0xbdc338819912a2 0x72461f83bb0752 0x2cb41a2848d0d66 0x1aec0d586b10d66) (w 0xe441c786b90d7e 0x120423e846b031e 0x8ec224418f8d6e 0x16d20ccc10f0ea2)) (q (w 0xf840cc816b0c26 0xe3c1e681190502 0x1acc35f86b90d62 0x120423e86b50792) (w 0x6ae0c786c50ad6 0x1c3c36680ad0d9d 0x11f40d5822b17ee 0x1b142b586b70902))) (q (q (w 0x2fdc1e441ab831e 0x1d44168423b8456 0x3fc08086a712aa 0x1afc35c8ced0faa) (w 0xe3c35a80cf0d66 0x6ac11d83c9079a 0x15ac35b848108fa 0x1e320d5c18f0d8a)) (q (w 0x1aec2b58391175e 0x63c36281ab0296 0x63e24086b708fa 0x6ae08c87bf0e29) (w 0x8ee0d583a10b19 0x23143d786d10011 0x7941158a7f047e 0x63e0c786c285ef)))))) (q (q (q (q (q (w 0xac21b1c26912b5 0xd4c01482b193f2 0x7b423c43a987ce 0x1b121ddc9f90562) (w 0x1afc35d86490066 0x8ac35a86c308fa 0xce24086b30d6e 0x1ae41e2c3e71491)) (q (w 0x22c04784398d62 0x25c21c443d8112 0x288221cc0890122 0x112604486b91496) (w 0x11240e4828108f5 0xa0435c44498392 0x5e222fc27b1442 0x1afc0e4811900a2))) (q (q (w 0x1dec0d0814c88d3 0x16042d781c9100e 0x1b1421c843d08d6 0x1b0c23e86bf0c92) (w 0x1ad401984810d66 0x68627a86b70456 0x2e1a22fc45f0d7d 0x19c445f814d0346)) (q (w 0x117432a87330b7a 0x11a42c081a10b5e 0x72408c846b08be 0x1b1421c843d0112) (w 0x1b0c23e86bf0c92 0x1ad401984810d66 0xe220a6c6b70456 0x38c3f482ad083a)))) (q (q (q (w 0x55e281850102ae 0x1ae40d0c44b10b5 0x1b243ea44398d7e 0x2fac1a783a8887b) (w 0x10f421c83a986e6 0x19240e486c5029a 0x120423e86b30d7e 0x1adc11586b50d86)) (q (w 0x133c2a940338066 0x8ae061830c829b 0x1f9221cc4810d65 0x566158800902b2) (w 0x1f2c22782810fed 0xac635f848d0762 0x1ecc35c82811171 0x25a435886c90112))) (q (q (w 0x30c17b83291096 0x68221ec1e50d7e 0x148a224c1c90892 0x1ae41a78029061a) (w 0x10e432486c50892 0x11f435f843d0d6a 0x30c44686c30066 0xd5c1dd44498d6e)) (q (w 0x1dd421b415982b2 0x38e07181570742 0x1ae414081a10112 0x1b2408283a90d4e) (w 0x192436281590892 0x1ad435f81190392 0x1b0c21c847d087a 0x1adc06181d702ee))))) (q (q (q (q (w 0x38c40f41578066 0x6840bc808919da 0x30c35a81190392 0x2fc415886c50502) (w 0x30c0eb817702ae 0x1adc23e843d0d7e 0x10e41b980330d86 0x77412b877a81c7)) (q (w 0x1ae40a586ba82af 0x56432486c482b3 0x1b0c23e848101c6 0x1b120acc47d0d7e) (w 0x1afc2c581798792 0x1b0c071815906b2 0x13cc3e3415988fa 0x56435941a189d6))) (q (q (w 0x22bc21841598902 0x1b1c194848d07f2 0x75e0a586bf0d8a 0x1acc0eb82f70d91) (w 0x2b435c41d78d76 0x1aec1c98baf0ae2 0x22a20ebc6b503ae 0x232c10181110112)) (q (w 0x23cc60e42b183ca 0xfc41f9855b0966 0x8cc1bd872d05e6 0x214293817d015e) (w 0x22414388c71096 0x1e2c33a8b8f06ba 0x1a2c34886930e72 0x1234158823f0a6a)))) (q (q (q (w 0x1afc1d8834503ca 0x8ce36281e506c6 0xac60e483290c81 0x183c35842f38da6) (w 0x1ae454082f305ef 0x28e411981e506c6 0x1aec51c86c50d66 0x38c0ac86b503ae)) (q (w 0x1adc240847d0066 0x2f3a019c6c3031e 0x38e24687330e7e 0xce0c780330d79) (w 0xca0acc2bd0d7d 0x144574403388fe 0xa043008651058a 0xa0408c81a0831f))) (q (q (w 0x75e3de80288343 0x8ce0568b8f0d89 0x205c1a4805311c5 0xca408183b30256) (w 0xab420e8a82857b 0x1ccc39f88aa85e7 0xe341b44363891a 0x75c51a437b869e)) (q (w 0xe4e0e6849c83af 0xa8605982a106f9 0x1d721d4c2d305a1 0x19f21ddc3a50a2e) (w 0x1e8a1a9c3c506a6 0x21bc43880150116 0x1b244018b11006e 0x76c55083530d62)))))))) (q (q (q (q (q (q (q (w 0xcc12d86bb069e 0x10de5508352802b 0x2c92000c0370001 0xfc4057854f0bae) (w 0xe1612d8381070a 0x83a21cc1810d8d 0x60ed82110002 0x19b423e884f0461)) (q (w 0x82c2b583d90d02 0x10f61c8847f0066 0x19d4638810d0d09 0x123407f89cd0bd2) (w 0x1b1c5cc84498d86 0x1afc0e480330fde 0x1acc1c8847f0d86 0x103c57f444b8902))) (q (q (w 0x281436386a701fe 0x1ac41688761115a 0xe841e583db07ae 0x1acc0e480330896) (w 0x1b0c35f848d0902 0x1b1a1e5c39108fe 0xcc1e585650fde 0x11fc36186bf0392)) (q (w 0x1b1423e84810d66 0x17a21e5c481087a 0x208a207c6a71126 0xce449182d104a6) (w 0x104c222831b0666 0xd142248c3f0742 0xe3c0e586bb0d4e 0x1b1c2b28281091a)))) (q (q (q (w 0x1b0c01981c90fde 0x2c5a0e5c4810d66 0x1a1c63886a70636 0xa040e588390ce2) (w 0xcc3f786c70aca 0x1acc361848d0392 0x11f435f847f0902 0x1af41e586b90d8a)) (q (w 0x8440f082148397 0x116458a8c7283c3 0x8440f084f50922 0xab41c380af11fa) (w 0x7860e483dd05a2 0x272c40a829902b1 0x9dc40f84fd0bce 0x3fc086831b03e2))) (q (q (w 0x2c0f08443087e 0xf34019840d13e6 0x1acc23f86c30392 0x11f435f82810902) (w 0x482005c56b071e 0x13b428d84bd0976 0x1d4c3ca854f130a 0x4862f287330bc6)) (q (w 0x1dc42058cd50dc1 0x2c35c4159879a 0x1b1c12d83cb0792 0xf2448d823102b2) (w 0x1af41e581cb0ad6 0x2e24080330416 0x5661278a6d0d0d 0x1ad20e5c3d90729))))) (q (q (q (q (w 0x63c34941e19372 0x113c3ac87cb05fe 0xec42468281134a 0x23441b5418f8652) (w 0x1aec1a783a10772 0x1442fc82aa83e3 0x17f43f489b705e2 0x4640d0877519da)) (q (w 0xe8414086b303de 0xbfe1a883d2855b 0x38a1a8c6c91361 0x1cfc246883911be) (w 0x4241d082e8872b 0x824088816b1366 0xfc40a6416b814e 0x258421582d10a26))) (q (q (w 0xba428583a107ca 0x1ad40e484d702d6 0x19ec2de86710c92 0xca463886790f02) (w 0x1ae41a8839f091a 0x120435986bf031e 0x14242aa414d8016 0xe5413284d10a26)) (q (w 0x534122823f11ea 0x241436389b101fe 0x19c4337873f0ea6 0xca435c8c71014e) (w 0x123435a8351031e 0x2c23e86bf0c92 0x1aec24080330d66 0x128c49d414d8dba)))) (q (q (q (w 0x5860ed85dd02c2 0x8420b5c83b0a5d 0x192412542119286 0x19c413d836285d3) (w 0x7c4053834f06da 0xd4435c8bf118e2 0xca41b9848d031e 0x2d0c5a8867a831f)) (q (w 0x5340c7824a83e3 0x120435986c30016 0x53417486b4829b 0x11fc24086b30d86) (w 0x10545a08476829b 0x76c3bd418f951a 0x15740d942e984b6 0x116c1938ca886a3))) (q (q (w 0x261462584ed09ca 0x1ccc33a87e30f2a 0x17a425e84bb0ea6 0x9dc4bc85e30bca) (w 0x31c213bc25b0392 0x2944529848b0ce2 0x29142f982aa864f 0x484247881507f6)) (q (w 0xa0413889230bce 0x11ac12d83290392 0x1ac412483270d8e 0x1acc0198329057a) (w 0x92c140800b0902 0x53436286b9015a 0x6ca090c6dd0d6a 0x1b1c0d9c55d083e)))))) (q (q (q (q (q (w 0x72415682e904e3 0x2b4090847f0d86 0x2c23586b90792 0x1acc0a686c50066) (w 0x11d2090c24b0902 0xf4429b82d1083a 0x7fc0fe8b071492 0xcc10585110462)) (q (w 0x52c35d834f17d6 0x92c229814d0d8a 0x1b220fec1210902 0xfc435a827707d6) (w 0x14e43638abd002a 0x1acc01981fd0aba 0x11fc361800b0d76 0x114c090814b17d6))) (q (q (w 0x53436284810496 0x9dc21b86c8802b 0xcc0058abd07e2 0x1b0c35d834f0d66) (w 0x4840a58beb08fe 0x1b14240824b08a6 0xb42005c6c7029a 0x2c1e883e305e6)) (q (w 0x114c090814b0d76 0x53436284810496 0x29d40c782d08017 0x2d6428f855d05d6) (w 0x2fac35d80150016 0x120436281210296 0x2e1258453029a 0x56034826d01f5)))) (q (q (q (w 0x5406f80610479 0x4860878b288067 0x2364070805d0681 0x53625d8b4681c3) (w 0x20120c7c4f70ffd 0x14fa0fec25b0a2a 0x147c2ae82eb16ce 0x92e5e189b48463)) (q (w 0x226c328869702d5 0x24820b5c1f30b9a 0x1cfc33a891118ee 0x12342ea85d90f7e) (w 0x110c5cd8cbc83e7 0x33e459542778242 0xb2c184893c8557 0xab652d8b2b0aa6))) (q (q (w 0x31ec15ec75513dd 0xbae206870085d3 0x27a179c44d154d 0x2ec1c1432787b6) (w 0x96c438434186ae 0x1134590435783b6 0x1bac374886b096a 0x4744a643638dda)) (q (w 0x281a1cac1c50922 0x246436243cb8282 0xf7c09043cd815a 0xf4646a801a8243) (w 0xf4e35286611925 0xb421efc62d0d69 0xc1c1b443e392ae 0x2c2028a5a87d7))))) (q (q (q (q (w 0x10de4288c7a880b 0x10f624684930515 0xdea08fc11f1619 0x206a224c547060e) (w 0x112e20d8737061e 0x265a227c9af0d69 0x18447080710082 0xe5c2004459808a)) (q (w 0x8d614f8234872f 0xcc2053c0a70d69 0xcdc2b644018812 0x117e20f873a88bb) (w 0x249a234c3a513f5 0xaa44c7446b87ee 0x11d646686b48553 0x299a23ccad905a1))) (q (q (w 0x1ad223fc2cf082a 0x62403841e983d2 0x158c57a407181f6 0x120646286b481f7) (w 0x19ac07c88c911b1 0x128e1358ad8893b 0x1ad2122c2450d69 0x49435a412f825e)) (q (w 0x81610286b4824b 0x1ad2262c7270d69 0x80c35a44d18e52 0x81e10386b48407) (w 0x2aa104c2090d69 0x28c35a40ab83de 0x28605086b48147 0x1ad20ffc1ff0d69)))) (q (q (q (w 0x4a435a40a98152 0x8a611486b48253 0x1ad20f2c1e50d69 0x4c435a41e783ce) (w 0x4d609a86b48263 0x1ad2124c2490d69 0x1f4435a4247848e 0x140e3db86b489d7)) (q (w 0x1ad2291c8990d69 0x212c35a45279196 0x153e42f86b48a6f 0x1ad211fc23f0d69) (w 0x257c35a456d913e 0x161646386b48aeb 0x1ad22c5c6770d69 0x25dc35a45af904a))) (q (q (w 0x175e4b886b48b7f 0x1ad22f9c9e30d69 0x293435a4087810e 0x1600286b48bf3) (w 0x1ad2316ca410d69 0x1ecc35a46479502 0x19de4ca86b48cb7 0x1ad233ec7dd0d69)) (q (w 0x227435a46cd909a 0x1b4656d86b48d9f 0x1ad236ecb6f0d69 0x2ee435a46e190f2) (w 0x1c3e5d386b48e03 0x1ad2347c68f0d69 0x7bc0bd461d8c3a 0x1c5663c86b482f7))))))) (q (q (q (q (q (q (w 0x1ad2393c1ef19d9 0x8f435a472999fa 0x21604286b4847b 0x1ad2396c7af0d69) (w 0x1cd435a446788ce 0x199633286b48e6b 0x25d2126c1ef0499 0x64435a473b83de)) (q (w 0x1d4667d86b48323 0x2023aacbaf0d69 0x7bc072408183de 0x1d663d886b481cb) (w 0x18923aec1ef0f19 0x152c35a462583de 0x1d860f78cf28a97 0x1ad20f7c1ef14b9))) (q (q (w 0x2b8c35a45c58b8a 0x1dee52c86b48ee3 0x1ad23c6cb850d69 0xcc35a469b8d36) (w 0x1ad64f086b48067 0x2c9a37cc00b0df1 0x2b438147958bda 0x25cc26a47038df2)) (q (w 0xe2c1a783ea89ab 0xcc00a823e8f47 0x1ebe08e8a168067 0x29aa0d4c4ef0351) (w 0x42c5ea47b1838e 0x83c27a89de8f67 0x12845eb47b78fbe 0x1b12250cad10c42)))) (q (q (q (w 0x102c53047d1815a 0x1efc3bc85e08fab 0x1536089854c8bc3 0x1fea3eec25b138d) (w 0x72461447e58282 0x184608886108fdf 0x89412989ed0a5d 0x1454624897d0272)) (q (w 0x30423fbc48d096a 0x2cbc64d42bd857a 0x326a278c82d09e2 0x12d42ec882d0cba) (w 0x2a7a3fdc25b10c2 0xec44dd48058282 0x12344dd4807891a 0x1fa412082429037))) (q (q (w 0x14f628f853b0a7a 0x22442c482a30495 0x33aa125c2811166 0x209c03e48238ca2) (w 0x7a41de407d8bce 0x13d4578863083d3 0x7ec0fa8113022e 0x20960de8d04877b)) (q (w 0x1392274c04909d1 0x4f464a482d939e 0x1a5c239889b0286 0x14542c385310cb2) (w 0x24541bb4839896a 0x12dc15287390fbe 0x4c0fd437787ee 0x4e2cf87bf01a6))))) (q (q (q (q (w 0x2baa069cc050321 0xd42c141918ace 0x91409782068b3f 0x11262258448825f) (w 0x226c16e86971105 0xec0a442dd8a2a 0x20ee18f84de8293 0xe3c496857d0565)) (q (w 0x10fc4d587168afb 0xb0a425c4fd0702 0x22843e8484d977e 0x2c167857c909f) (w 0x6960d289dc859f 0x15a2bec04501f9 0x182c2ca82f91526 0xd4047898f0aee))) (q (q (w 0x274c4db83af0576 0xe843c740358652 0x2b3c1a842f994a6 0x2c2ae89c114e2) (w 0xecc08188ba8b2b 0x11ce51984728f1f 0xf22428c7270d71 0x1b1a429c8670cda)) (q (w 0xfc436183030826 0x121c3a6843f0e76 0x1aec1ec856b0722 0x1c623a6c3c910a6) (w 0xf643e2853f175a 0x1aec0a583c88e33 0x5ec29f414b8e9a 0x18da0bdc51f0c6e)))) (q (q (q (w 0x2dd413184d3099e 0xa04411861a899f 0x273436144d3911e 0x3140aa85f68a7f) (w 0x1f7c3a9813e82ab 0x74486413f896a 0x18de28b89d08bef 0x2fba3a6c05515a9)) (q (w 0x77c08b83bd137a 0x7d40fd84f503ba 0x8643a2838283bf 0x15941c78b8b0816) (w 0x8640158a6e877b 0x2c1c78b8b077a 0xaec006859e8433 0xecc358400d858a))) (q (q (w 0x2c4c44b86d8858b 0x15443ca867a877b 0xa9a2cfc1c91686 0x12cc1f8875b0916) (w 0x19dc41984748db3 0xee01d82c08f2b 0x7823e2ca3d13bd 0x9420f0c78b0c9e)) (q (w 0x4fc33742518566 0x1b8455d823c9047 0x27c40464833923a 0x13fc101408d93ce) (w 0x217e24286b290b7 0x14ea430c1411111 0x2240ef453b8f6a 0x95c0e083008f6b)))))) (q (q (q (q (q (w 0x6ee0dd827304f2 0x31dc44181a51821 0x19bc39f87df0ea6 0x137c1da83a50ce2) (w 0x1454246844d152e 0x2a5a0d2c4b50652 0x2b02435c493076a 0x2411e805d003e)) (q (w 0x1ca405c856d0b0a 0x301433b8475043e 0x3a2437c26b03ca 0x1b22074c4210f7a) (w 0x40c08286a710de 0xe457b486f81fe 0x794602856515e6 0x30144f5403984d6))) (q (q (w 0x113c4b78ac890f3 0x21e435c488983ca 0x1af406186bb0072 0x6bc113403990de) (w 0x104c13580390e2a 0x21bc35e80ff03ca 0x1b2435e40398016 0x1c561a28936835f)) (q (w 0x1742ba80eb01bd 0x3ae01f83c681bf 0x149a1e3c1050d79 0x1841d58791030e) (w 0x28c394823f0d9e 0x14dc11185bf19ee 0x33c07f81e508ea 0x87a2bac3c70d4e)))) (q (q (q (w 0x33dc11f801f1582 0x1614101820500ba 0x33c0f287290012 0x1a9c2ba80bf0172) (w 0x38200fc0ff078e 0xcf41998339079e 0x1a4051805d0036 0x2e405f81a70012)) (q (w 0x6e0f28267043e 0x8fc56280a301bd 0x6e00f80ff0036 0x71c09c8b9702c9) (w 0x44435f86b3043e 0x15b42eb869b19ee 0x1aec39480090b0a 0x1b0406180bf0172))) (q (q (w 0x33c0f286a70016 0x18bc2da401b8036 0x1afc33e86bb02ca 0x1acc3678111038e) (w 0x1ae40a88cf70a4e 0x29c3948139047e 0x14dc11185bf0112 0x33c0f286a708ea)) (q (w 0x2206fc01b003e 0x33dc11f84c50e5a 0x20c2070c4d104ce 0x1b3c1d588e1030e) (w 0x13441338cf7047e 0xc03380f717ca 0x7c00d80df01c2 0x1b0a00dc0ff03ca))))) (q (q (q (q (w 0x1b1436386c10fea 0x249433686b30ade 0x14dc111899302a2 0x25a40d7803904a6) (w 0x134400d80bf03ca 0x1e6c361401f817e 0x121424381390d7e 0x2c143b886c5128e)) (q (w 0x2c36080c317ee 0x57403b86b881bf 0x14dc11185bf0cb6 0x1c52070c00b03ca) (w 0x1a6c36286b90112 0x59635d88530c3a 0x196c336858b1111 0x1c20c3c00b03ca))) (q (q (w 0x3b4078805f003a 0x25bc67b808501e6 0x5940c383c91112 0x38405c8009089e) (w 0x40435380df0d76 0x3fc0f286c70d62 0x2c00f81af0072 0x2cca00dcc050036)) (q (w 0xf9c055401d8ace 0x101200fc36d06d2 0x107458d40398aca 0x2161e386a680e3) (w 0x190a055c5910fa1 0x2c43b40df8016 0x3c605c859a81c3 0x2caa079c9130fa1)))) (q (q (q (w 0x158439a41018016 0x61e087827682cb 0x3a2009c0910025 0x14540cf40e9814a) (w 0x9de1978392833f 0x173a019c1090065 0x76c3c9432f822e 0x141c2958b5a8667)) (q (w 0x1acc03b844d11ae 0x189c32e860116d2 0x188c3998ceb0ed6 0xa043e883451782) (w 0xce624386b280ef 0x1aca0e9c1d30d65 0x4943594127824e 0x8b611686b2824b))) (q (q (w 0x1aca0e7c1cf0d65 0x16c359416d82da 0x16602c86b280b7 0x1aca094c1290d65) (w 0x53c35942298452 0x4b609686b2829f 0x1aca0a8c1510d65 0x5bc359433d90ce)) (q (w 0x56e0af815a82df 0x4da0aec15f02b9 0x57c244413782be 0x57e0af8b228727) (w 0x11344c387e116fd 0xf1e4cd821e8757 0x1016453882b03f5 0x184c3e38aa31865))))))))) (q (q (q (q (q (q (q (q (w 0x464140834500ee 0x15bc4924485979a 0x74c02d807a890f 0x544004448980be) (w 0x13fc051812e89a3 0x3b41228064825f 0x19605180e704ca 0x13143bd82410479)) (q (w 0xec0b340a38146 0xee2fe85b500a2 0x3b6351865f123d 0x338a295c3b10a69) (w 0x187c3ec889b0d2a 0x162e2af87248aeb 0xb844ab82cf05a1 0x1002170c38f0ade))) (q (q (w 0x10343794401871e 0x166e033815c8b23 0x29e22e7c4b71075 0x1e341b745d7839e) (w 0x2b1c186850c8c3b 0x107c581450d869e 0x18be052880e8c3f 0x2b4c55383390e11)) (q (w 0x1b9c1498705089a 0x9ec05d80c30012 0x2af41d0862f121a 0x2c383841f1632) (w 0x2ee30f80af069e 0x35c35480dd0029 0x4bc2908207047a 0x3ec2ad870909fe)))) (q (q (q (w 0x114c51a8065004e 0x9ec294861f0e0e 0xc3c20d80a7121a 0x1ad41f282d10e6e) (w 0x2c23f834f0176 0x1c1414989e8802b 0x29c486861f002a 0xf941688737055e)) (q (w 0x2c23f80bb0d6a 0x9541974015869e 0x22c413d86108177 0x15440a8827057e) (w 0xf94146837081af 0x51405d83ca81bb 0x174c2dc820f1792 0x5040ed85c70b9a))) (q (q (w 0x81e1a784488177 0x87a03ec07d049d 0x2b1a107c96f02ba 0x7bc159423d955e) (w 0x2432127c2cb1616 0x4e451842938526 0x1d4c4bf84b107e2 0xe1a159c4b50fbe)) (q (w 0x286c54442bf8afa 0x5a2187c7531566 0x2b74004432f8b66 0x9c2b6422f845e) (w 0x11544f240278152 0x2b1c581829907e2 0xacc1298a6886e3 0x301400d80c308ea))))) (q (q (q (q (w 0x2ab40af83388797 0x80460181548837 0xa5c17282e703de 0x1c001801f146a) (w 0x7e2b48483069e 0x1b9a11ec34f0479 0x2b1a024c049070a 0x842fb40418082)) (q (w 0x10601e80408043 0x2a7411081ad02b9 0xcba0d6c1ed017a 0x53c0be42e7973e) (w 0x1a0c13181eb044a 0x1dcc0f684d08893 0xa0429041ed8eee 0x32c036800888ab))) (q (q (w 0x1b607c80fd0192 0xb72064c4230a61 0xc944e740cb896a 0xb762d8898081f3) (w 0x12d43ef8c991511 0x316c56f82c8864b 0x3172258c4350926 0x7060e08a291286)) (q (w 0x49400482630ced 0x13044d044d18252 0x5043fd452184ba 0x126408e845a8adb) (w 0x2d3208ec4991252 0x269a22dc40b157e 0x4ce25681330522 0x6442ab852505a1)))) (q (q (q (w 0x126646082d08523 0x1262292c0690b35 0xc461c589570622 0x5ba1c5c9bf0ec5) (w 0x215a24cc15100b2 0x1dc22bec41f04d6 0x8a61148151018a 0xd20b1c1630591)) (q (w 0xd6c006403586b6 0x2a441c0459b811e 0x155c2ac84fd1662 0x17de00d86b68b63) (w 0x11e2308c13912d5 0x268a0c8c5670322 0xb442a18415094a 0x132c2af84c90fd2))) (q (q (w 0x124c29a44798b16 0x129666186370c16 0x32639f87df0191 0x5be10e818902dd) (w 0xc2c0cb82e3067d 0x1aea03dc06100f6 0xc5435f41898fa2 0x158455541978d86)) (q (w 0x6c4605421d8816 0x86a0d8c17704d2 0x894110855b0536 0xa8c0ca41b18362) (w 0x6c627f81b0832b 0x3f41ba852500dd 0x9ac061857d062e 0x15843ea86e280df)))))) (q (q (q (q (q (w 0x2646038bc68437 0xac10e408d811a 0x334019402b91a6 0x32ac1cb40338832) (w 0x4ce09980088133 0x13ea10ec26b0ddd 0x159c148429b83b6 0x11e436942918816)) (q (w 0x204446d43158e22 0x238218bc7df0e72 0x1ac184826503a6 0xe5e59585570aa6) (w 0x16602c805b0011 0x11e5ae80470711 0x28fa02dc1b10441 0x2ed435f412d825a))) (q (q (w 0x6c635e86c30d8a 0x5ce0b98a2718ed 0x29ca02dc0c300b5 0x192435f441988b2) (w 0xca40e181de88f3 0x149668186fe8997 0x21ca162c2c50d71 0xb42292c71d0a4a)) (q (w 0x23b42a44543866a 0x5fc67b8b648a93 0x7645a788ce8ab7 0x1a3420e8bec8abf) (w 0x424061833500d6 0x109c0dd8b9c8ac3 0x16ec161457d87f6 0x303451742bb8576)))) (q (q (q (w 0x1440a181668b17 0xa8c2c583888b77 0x314424d43898532 0xdfc5ac458b89f6) (w 0x5dc070437f86a2 0x8b41bf826b0892 0xdfe0ee887081c3 0x38636383a101c1)) (q (w 0x3843788a1506a1 0x280c02d40e18742 0x8b4377871f043a 0xec407086ef0016) (w 0x1efc2ad87ac80b7 0x131c26c85e5097a 0xa9a070c60702c6 0x322c3d68a430976))) (q (q (w 0x5f42a0817f0916 0x13fc0f5814f0486 0x95c1298221044a 0xfec0a641eb84ba) (w 0x166c1bf80e0829b 0x181c26385e7102a 0xebc1d1814d173a 0x115c24f40e18652)) (q (w 0x6fc26f87eb03f6 0x2fe444d8675038a 0x12ec352869d0d42 0x169a10ec3290eda) (w 0xebc1d1821d02c6 0x2c360421d884e 0x115e33f821c8893 0x1e0422b80970069))))) (q (q (q (q (w 0x1a8c44d8779102a 0x2acc352869d0d3e 0x30c07084270892 0x12d43378b8681c3) (w 0x9bc09c8449173e 0x94c0f58225084e 0xe8c29483a101c2 0x16c0618329075e)) (q (w 0x16e361822d0416 0x1b2070c3a104e1 0x1b602e806104ca 0x205401ac7810069) (w 0x17942f385eb0ef2 0x12f426c41eb812e 0xdfc36f81630f5a 0x53430384c703d6))) (q (q (w 0x53619483af0746 0x8744c28afb0d49 0xd20f5c42703b6 0x17642ed87790c02) (w 0x7ac00080970baa 0xd61b986b7029a 0x38401a825b0d6d 0xce4361805b0a52)) (q (w 0x8b411240358d72 0xdc4129825b0d6e 0x2c7c14686bf0182 0x2c360834f071a) (w 0x16c42f829680b7 0xd4c361827100b7 0xd3c1bd838d0052 0xd61d08339006a)))) (q (q (q (w 0x1d6c1a8841506c1 0x12bc12640e18992 0x20c2ae885d02f6 0x20e005875b06a2) (w 0x20a0a6c0350589 0x7bc11e408381c2 0xe3452480290102 0x2c0a68081869e)) (q (w 0xd8a01ac3a1006a 0x1abc04286c706ae 0x1140b6822d01b2 0xc1c56388a305be) (w 0x107420b80c10ae2 0x10943a58041083e 0xd3c0148abd0016 0x2241bd827b071a))) (q (q (w 0xba436940419492 0x107420b86db060e 0x10436a86d7083e 0x2af41f8837b0016) (w 0x10636283a10772 0xd402083b10d71 0xd619c80350d8a 0x10608c87c91091)) (q (w 0x139c27e804706e9 0x9ac06180fb0aae 0x12c2023c5630016 0xca448740d98286) (w 0x28920a6c6c30392 0x10435f816d883a 0x292413d80890d82 0x1ae40058abd06f6))))))) (q (q (q (q (q (q (w 0x7ae01a83a10762 0x1efc33a8cc11059 0x7be0e485e50bd2 0x2d0a10ec1c908f5) (w 0x17a40f78675096e 0x15741f4885c83df 0x8f2112c51f06a2 0x1ae2126c0c3003e)) (q (w 0x9be1d080891492 0x147c2ae82250a75 0xe4a138c38d069e 0xdec0b6828d8016) (w 0xb1635c83a1157a 0xd2040c00b0101 0x12dc27142c5858a 0x8744c784290c16))) (q (q (w 0x16f433888bf0286 0xe8c42486550e66 0x8760e4835b075e 0x1b1a0d9c1b30e25) (w 0x8740d9c1b3044a 0x87636186c50742 0x247c006829d1739 0x109c3ef8753102a)) (q (w 0x1fbc2cf866f0ce6 0xd6c04783af0652 0x1b0c10e800d896a 0x20c0068ad6843b) (w 0xe8410e83bd0dae 0x684006c3b306b2 0x69e0d3815a843b 0xe8410e81b30d89)))) (q (q (q (w 0x1d4c12f81f6843b 0x2d0c33d866f1136 0x72452189c30fda 0x170c18081750bbe) (w 0x55c1ca8c37027a 0x15220abc1c9096a 0x19bc2be889b0ea6 0xca43f781ef0cf6)) (q (w 0xe8c1d78157096a 0x1b0c10e800d02af 0x20c0ab86da83df 0x340f783bd0dae) (w 0xe8416283590766 0x3622481eb006a 0x20e37e80e10dfd 0x57c02083150e25))) (q (q (w 0x228c13d80890906 0x22dc041837b1492 0x157a041c0cf09ae 0x31458f864b0ea6) (w 0x2437783131092 0x27c5e683f104f6 0x2af41bd838d0052 0x106a04fc6fd069e)) (q (w 0xd4a062c353003e 0x31435c401f803e 0x20c04f837317e2 0x7ac006826f0742) (w 0xdea041c449006a 0x1bf43888abd02da 0xe3400f409f8742 0x31624186f6803f))))) (q (q (q (q (w 0x312070c41b071a 0x3404f80e1003e 0x1ae200fc08303d6 0x7c1d080838102) (w 0x57c20f8046803f 0xec4c68bb0808f 0x194c39987df110a 0x6841ad88490c96)) (q (w 0x7c3b2844d0232 0x3601a8449001a 0x266418880db0941 0x10200fc7050dee) (w 0xdec524827b0112 0xb442c8845c806b 0x1bd4167838f0802 0x120c00f8373006a))) (q (q (w 0x2c36083390ad2 0xd60b68704803f 0x12201dc75d0e09 0xe54645837113f2) (w 0xec3858709096a 0x1d2c138816d0eba 0xdec1c68a490052 0x2c360834f157a)) (q (w 0xb1c304801f0d72 0x33c00683a10a52 0xd424182ea803f 0x22c4356403b86e6) (w 0x15bc18885b9021e 0x1040fd87070b9a 0x9ec044803b0232 0x2c55e837b1492)))) (q (q (q (w 0xb4419b89588077 0x106200856f059e 0xec37a8049871e 0x27e16789888077) (w 0xd201dc03b0671 0x1c2400a870b05d2 0xe34362800b0e0e 0x2af41bd840d07e2)) (q (w 0x30c2088c56802b 0x1b942c882530216 0x2c1b98c410fea 0x8642ab4035871e) (w 0xe4205815f1096 0xd437f8b8b0aca 0xd61c786fb0016 0x11041c38151132d))) (q (q (w 0x8b408580c3184a 0xdcc62086e50b22 0x402062c38f0016 0x102c21f83051096) (w 0x1bfc070c5650072 0x1bd41c78035018a 0x2c00a86f90df6 0xe8400f86c50076)) (q (w 0xae41874015801a 0x1af200fc25b0ba6 0xc6c0f84035801a 0xee221843f01fe) (w 0x6b2062c83d0069 0x2722003c00b000e 0x4241aa84170832 0x1e9418f843482af)))))) (q (q (q (q (q (w 0x1ba0b6c4b50d32 0xe8402041ad883e 0x142c6124041871e 0x30c1c3890916ba) (w 0x10341c784430016 0x1adc61586c083d7 0x7ac1678be51306 0x10341c784410016)) (q (w 0xe3c0c0810b0d8e 0x31436283a10082 0x2d7200ac035002a 0x30c61283871212) (w 0xe3c206800b045a 0x7ae62086b68083 0x42c02080490d86 0x10e2020c00b0d82))) (q (q (w 0x2c0704049871e 0x10402440e1871e 0x3143628035002a 0x5540c940158742) (w 0x13f4282899709d2 0x30c21f8383070e 0x15ac1c7800b081a 0xe843628bf702be)) (q (w 0xcc404f40358d7a 0x159420580e1087e 0x85c01a4041871e 0x7c2e38236806b) (w 0x1b0436186b10d6e 0x2fdc19c822d0d8e 0x1041c7800b0d8a 0x12601a83a10d7a)))) (q (q (q (w 0x30c42f87f70da5 0x1b5c62086cb045a 0xefc36a86db0672 0x1af402080350092) (w 0x2c00683a10106 0x1f3c23f400d802a 0x743a3833705a2 0x1144cb8072802b)) (q (w 0xd60e78cf4803b 0x3b2022c7db0d71 0x2172024cb9f0292 0x20e3ad83510952) (w 0x1474248819d0091 0x15445a386390f02 0x12d42188769054e 0x100c20487a28093))) (q (q (w 0x31610b86b8813f 0xfaa070c329156d 0xd3c186888d0a8e 0x14ec225854681db) (w 0x7c2f18afc8293 0x64e18e88f082ab 0x67662f876713e9 0xd41218a6302f9)) (q (w 0x74c093807a839f 0x17401a81cf0486 0x12d45588bd8806b 0xd7c27983470d82) (w 0x18fc3bc87df0cea 0x10cc13e863b0c72 0x1b0c07083290fae 0x6bc35e88510d72))))) (q (q (q (q (w 0x1b6c523852480f7 0x6bc03d870b0dfe 0x3861c686b880f7 0x2a2a0e7c85f0d7d) (w 0x7341518097011e 0x2ad445987d7102e 0xc020f7c2810652 0xb244be8a1d0336)) (q (w 0xfd43ef87530cea 0x26a430a861b07f6 0xa0425a8329111e 0xf4c52282fa83e3) (w 0x17744c78b710d4a 0x96c3fd8001028e 0xbc01a80088003 0x67407889b500b2))) (q (q (w 0xbe1c784ef0686 0x185452289910649 0x30c0178891151e 0x25c00086b7045a) (w 0x3fc04281f10112 0xe54590848f03de 0x12d40e78281089a 0x2c1b983290d82)) (q (w 0x3407086c3071e 0x1ec363838f0d7a 0xe34005800d0a52 0x6940e7402f871e) (w 0x2c36080358d8a 0xe3c35e802f0d86 0x4f4414402f8d8e 0x19c203dc825037a)))) (q (q (q (w 0x2c36087ef0bc2 0xe2415d40e18d72 0x27d421583f107ea 0x30c3bc88150f02) (w 0x1adc33886730cf2 0x23c194856d0fde 0xe3435c80e181c2 0x180a078c00b0d82)) (q (w 0x263c15181950286 0x10dc4358a450b96 0x1af407886c2827b 0x3401786c7071e) (w 0x1f5c14081ce805f 0x3c63618329001a 0x6bc042841f072d 0x3fc005851f0aba))) (q (q (w 0x51c2e586c4828f 0x259a078c00d01e2 0x15140d987e9190e 0x1de4399824b0aba) (w 0x10cc322863b0bda 0xca400586c1001a 0x201c0e741958d86 0x1b040ca819d8d8a)) (q (w 0x6720cac6c30016 0x214404b8195028e 0x1b043618bf101e2 0xe3c1c6800b06e6) (w 0x6761c786bd005e 0x69621985e10c75 0x6bc04eca010139 0x15740d086bf034a)))))))) (q (q (q (q (q (q (q (w 0x1ee446d41a18652 0x2ad432284b30bda 0x62c47041a58866 0x99453781b50612) (w 0x3fc4eb89ad0a7a 0x1a9c0d08851034a 0x2fc419481c911f6 0xe341b9855d0d86)) (q (w 0x14fa0c5c00b071e 0x1cfc25241a191de 0xa8c14e85b5131e 0x6ce0e4887f02d2) (w 0xccc46e8b7d0ba9 0x15dc2c08599016e 0x50405bc1b300a2 0x107c03786b703b6))) (q (q (w 0x23c04b81a101fe 0x2fc436281c90b96 0x62c36183290d82 0x67435e800b06e6) (w 0xbe006838f005e 0xf9c052805b06d1 0x1b0c01783c506a6 0x8ac35b405b869e)) (q (w 0x1ac404081550a8e 0x1b04017834f00b6 0xe2202dc00b0d86 0x22d40c98a2b07e2) (w 0x17ec30a86390856 0x1adc11680c30566 0x123c0f8808f0002 0x16c35c82811642)))) (q (q (q (w 0x217c35f844d072a 0xca425a802f06e6 0x2c36086c30d8e 0x1b0c3638035001a) (w 0x522000c00b0d82 0x1c9a01ac51f069e 0x1ae40788097032a 0x15740a3885f006a)) (q (w 0x60008425005e 0x2c7431782930011 0x6bc02dc41f0682 0xa64211406f884a) (w 0x1a5c20f85311506 0x21c432c889b04a6 0x2c36085871432 0x2c744f4408183b6))) (q (q (w 0x2c2c183885d061a 0x204044829306da 0x206362834f00de 0x8b424c80c30479) (w 0x4440dc86a70d6e 0x2b8452a86871432 0x226c32786750112 0x1a5c348869306da)) (q (w 0xd3c179853504f6 0x1afc0cb848d0d72 0xca400086c510be 0x2c00686c10d86) (w 0x1c40044001805e 0x5262ae820681e3 0x30c076415588fe 0x2c360856d0d6e))))) (q (q (q (q (w 0x55436340ed8d86 0x2c1c9800b01da 0x5346468c5481db 0x21ac54b84950392) (w 0xca400586c10d8e 0x53607686c50d86 0xb441bd83e5049d 0xd3c5638b0f060e)) (q (w 0x1ada0c5c00b08fe 0x30c005847f0102 0x11e4076814d0316 0x20636180ed0d8a) (w 0x1b0c00580e10d81 0x57a070c0810d72 0x3843638b5913b6 0x1b0425a813c81c3))) (q (q (w 0x25c05b40ed8652 0x5040e485cb011e 0x2c360837303b6 0x68407f81ac812f) (w 0x3b436380970d6e 0x20435c80e10d8a 0x3400086c30652 0x1432000c02f0016)) (q (w 0x30c005837104a6 0x2bc0c289e48103 0x96c1c283710532 0x20204bc4b5069e) (w 0x1c2c04b86e7045a 0x217c3ae87050e0e 0x217c3ae40818016 0x25c0408708812f)))) (q (q (q (w 0x15740a480348103 0xd6005808108fe 0x1ac435383e10331 0x171c3378237167e) (w 0x12d411686b7003e 0x1ae41678a990ad6 0x2c36086bd0d8e 0x7e0178001006a)) (q (w 0x86c3dd80e70055 0x2c361801f0d7a 0x2a5a00fc001005e 0x123447b84b5056a) (w 0x310443a86b68057 0x2c36086bd0d8e 0x276201ac6c30d8a 0x16c435b80ff04a6))) (q (q (w 0x159411680af0faa 0x2e2c47c845b0816 0xd41a7800b0d7a 0xd60178001003e) (w 0x1ae442f881b0d7d 0xd4361800b0d82 0x7e006801f0d8a 0x18841ec809f101d)) (q (w 0x1024554809e806b 0x44c44d81de8103 0x14c43fc86590d2e 0x57a04bc5150b0e) (w 0x237435b409f90ea 0xa4c34b89f90bba 0x20e428a80890a62 0xf6405782990d8a)))))) (q (q (q (q (q (w 0x20455e8b0308c6 0x2c36086bd0d86 0x1d7401586c4816f 0x1b1c16780b70d7e) (w 0x3436086c30d7a 0x2c00f8001005e 0x43420789cc8057 0xe1c38b844701fe)) (q (w 0x103401d83dd0186 0x12d435e82cf0ad6 0xbc000856d0d6e 0x1b0c00586c1003e) (w 0x103412982be8077 0x25c62a80c30ec2 0x72435b803b0d8a 0x1af436386b90ada))) (q (q (w 0x3401586c10d86 0x2c00f8001005e 0x600086bc8057 0x16c448d821902bd) (w 0x4005840b0aca 0x6017801f0056 0x47a00fc3410011 0x7541cd402b850a)) (q (w 0x1eb2017c41702ae 0x93420d403b87ea 0x2de1c680010016 0x1fc204fc09f090d) (w 0x30c044888d061a 0x1f9428a86b70ff2 0x2c36080b70d8a 0x1afc19c81190d8e)))) (q (q (q (w 0xd3c00680010906 0x27c35e40b7871a 0x27e0008339016e 0x158401783a90c15) (w 0x274c393898f0186 0xa0436084d30326 0x214465b402f8d72 0x48408783e2816f)) (q (w 0xe3c167856f016e 0x16ec353802f0d7a 0x226c44287d91162 0x1adc32a86530b7a) (w 0x27c35c8bcd185e 0x1b0436386bf0232 0x2c00684830672 0x11c19c402f8002))) (q (q (w 0x2242023c5631146 0x194c44d87d9110e 0x120c35f8c2f0caa 0x1ae400586c10672) (w 0x4006802f008e 0x1f7c308899e8003 0x204a006c29f096a 0x1eaa017c2a507fe)) (q (w 0x9e2023c3770642 0x1ecc0c8409f8b1e 0x14ba05bc56704d6 0x38628a898b0786) (w 0x3b60ed81410955 0x138c21e84b7106d 0xb5c2c5411389ca 0x1a2c2e386390a5e))))) (q (q (q (q (w 0x4866068840823f 0xca4215879d10c5 0x1541958aa4827b 0x275423582c88293) (w 0x178c31c81bb076e 0x99c03c414d8206 0x526082814880f3 0xc2c016828f067d)) (q (w 0x74c244805f024e 0x31c1d380d4805b 0x4c2d281fb0f0e 0x16042e080911742) (w 0x167412c8255038a 0x2d2c13c85970542 0x226c2d0873911d2 0x191431d86390bda))) (q (q (w 0x76c08183290862 0xee40d4877e8027 0xa8449a405f8206 0x4642ba40c78b2e) (w 0xa7c43040d59122 0x1cbc31b8606824f 0x1a4c30d86a109b6 0x104c05b41578bd2)) (q (w 0x2c3a786c0816f 0x435d86c7030b 0x20544ae418b8d7a 0x7340c8c7390fbe) (w 0x2ad431c863d0392 0xd4425983a10866 0x4a0c9c32917a2 0xfc42188639193e)))) (q (q (q (w 0x1adc194873b0326 0x4e00086bb0d86 0x9ac0bd89670a8d 0x4005870302f7) (w 0x72402b41938aba 0x94c16d859311fe 0x4446d85830ae6 0x306c1a5834d0966)) (q (w 0x205433a8721188a 0xc42f687390fbe 0x191431c863d0c7e 0x10c42e480471032) (w 0xca40c9829f172a 0x4c000855d0d76 0x5ec37d40478316 0x15740058013008e))) (q (q (w 0x435d80ad0316 0x4e35e86b10206 0x11ba023c0010d75 0xf543ef86750336) (w 0x18e431f83f7086a 0x13b428c84950926 0x11a44328433027a 0xa7c36283b9105e)) (q (w 0x1b0c08183290892 0x1af43588013008e 0x15e5f28b168027 0x8b40bdc66d0d71) (w 0x12d449582dc8317 0x186426741938392 0x65e42f814a832b 0x65c1e4815f0cd9))))))) (q (q (q (q (q (w 0x11220afc0010d8a 0x15c353419783d6 0x217c35f815900af 0x65c36385650072) (w 0x213c35c41598722 0x2f7c48f415982b2 0x125424987df0ea6 0x7244e6887d0bc6)) (q (w 0x1fd412e82570a2a 0x10d412a879e832f 0x14c429783ad01a2 0x334427684b70972) (w 0x584330869713be 0x13ec0fa808b0122 0x6660ed81410176 0xcb406b81c30f69))) (q (q (w 0x1efc2f187df0bce 0x17a433a85e50e7e 0x66435b40d78f9a 0x57c0ac8449053e) (w 0x56600086bb0026 0x33040c981950d8d 0x17a43a987bf0cea 0x3fc4e685e30bca)) (q (w 0x114c41082f11736 0x1a0404483930f0a 0x1ae40c5839107b2 0x1b143e8856b0892) (w 0x57e00086bb0016 0x2a6c3638c4d0d7d 0xa7c116839110be 0x14d40d184348317)))) (q (q (q (w 0x1a5423684711562 0x13b428b85190fbe 0xf3407986150fb2 0x62c35c8095077e) (w 0x435d8449053e 0xf045ef816c812b 0x25e04b8cc1075a 0x26045a182f501b1)) (q (w 0x19d448f896b1256 0x1a2c34987df0ea6 0x25c04580d11316 0x32c0cb825704ba) (w 0xa7c0e484b50fea 0xe406b80568117 0x192435f86c70aca 0x1aec045829f0722))) (q (q (w 0x213c35c84490002 0x57c04a80010d76 0x1ac4361801302b2 0x10d44ff81568027) (w 0x97412b82fd07fa 0x22e0e483030fea 0x29402e802d01c9 0xf9c1a886c6805b)) (q (w 0x236a04bc3f1012b 0x19bc26f84b304ca 0x1d6c40686190916 0xca4363851f0aba) (w 0x2961f3829f0cc6 0x2054106884512b9 0x18f439c87df1282 0x212065c3290c72))))) (q (q (w 0xb4417182ed0bae 0x1d6c07f839f0842 0x147c2ae85d107ce 0x32c21880d18d8e) (w 0xca4331809507e2 0x442bb40cb814a 0x1c842d58c1b069a 0x18f439c8235102a)) (w 0x206421880310c72 0x6bc329053e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1761333),(2,1026939476591665204),(3,968375087236538409),(5,231),(6,1022594089789506736866145919063),(7,314474552710833743065242067006),(9,16107405365),(10,9408924968811891458263),(11,4169401036213244305413),(13,12281348129),(14,69520577152638178315796614),(15,999917878961553540),(16,972895731307323525),(19,968391030155026484),(20,990910679573217413),(21,3726683684793225478149),(22,2810220603309949156259692712064012270868799528),(23,38387896287281850008354895),(25,9408825852231861542964),(26,9335083949321189236885),(28,140203840512219),(29,314466089934844941142948429868),(32,140202833838295),(34,138552692973661),(35,704565),(36,21103786600416929169931181785941868576),(38,7305658333200229924999),(43,9445881507353959530512),(44,80274080735272),(45,9408870920668225118365),(47,4612122919274128392221),(50,9408699751442496397364),(54,77077212075463599038013581),(55,77077470582114100169154593),(56,118761685901447),(59,463926292795531286),(60,42207877481547380900764340150598770824),(61,4169428075403597389832),(62,4169180355983011192849),(64,8449622218285310992597),(65,1148557008570122455),(66,15033565217),(67,118208037281844),(69,38388006967746292265689129),(70,34714120672274677226026296449016934124644294770692),(74,1139532765810892926),(75,1139527814250217567),(76,7708226879042207159780991109423152),(77,3099179116718851145732),(78,9445881522747860508829),(79,508966136889868320),(80,117107988783156),(81,77076658781231627568717876),(82,626462040971083500636561137686),(83,117108525670452),(84,117107988668468),(85,572010484829167686),(86,16979255381),(91,1148550411231617181),(93,93393688993309356171108393),(98,116558702551133),(99,846779399838072853249820688405),(100,8458787420272408501447062981410886),(101,42041379153859093698177818519918796840),(104,626465367952508048247949164577),(105,140204712583220),(106,37782658519637951504621609),(107,2292167330180651051626140577038359),(110,8449581680390233628820),(111,122060220833998),(112,940872817863780186874907836444),(113,1878069771674361892),(116,77077249207642526774820997),(117,7674597723771606499463),(118,31133049903827740753469462),(119,563012082338471968),(120,972895730904744068),(123,8302021207809422663822),(124,307043285919019038964047265836),(125,140203907473598),(128,9445881521099331322062),(137,500950144991029605807374424520891147272240),(142,4612235513113841410093),(143,560806112347872026632378566714546637357097),(144,2089315997347391621285084240429062),(146,95118829191208),(147,31133049948863736691630088),(148,90718635196456),(149,4169419077552741957661),(150,69218862193057785738993704),(151,1130498624762978356),(152,125905692565556),(153,9261296962028415631494),(154,125905155432500),(155,1026915284114505769),(157,17531453724441157293981700),(158,37783101291041914310328407),(159,15237582624166085378086),(162,1396172513025081391),(163,77078356133920977220599841),(164,3800466180030907883537),(165,139103523578070),(166,15200689127221499338781),(167,100617059360808),(168,100616522227752),(169,314465485176778209904411656236),(170,77078356088887729794506965),(173,1035927981531652137),(174,1035923583015108649),(176,1072082370187096499327500173316),(177,4169369527510876241969),(178,1148557008570163252),(181,4612172462716038299684),(183,472950223541218124266982146088),(184,37783101282035265012547652),(185,940872212921273048041978953787),(186,216057927548972),(188,14363033724),(189,139103321915476),(192,1148541614803320989),(193,14020966716627682312237),(194,131949918953559),(195,77380661308244735986737297),(196,14362312789),(197,557137399730386945768596103208),(198,116562259910788),(199,1396185709043703846),(200,1042470338469586538263256301584),(207,1720550988039823407),(210,5192928284423590664156395300323360),(211,1035927981732978729),(213,126038634235112147944644649),(215,15033663521),(216,9298240002419541639200),(217,20771479601469490832979088596395008008),(218,131957436235919),(219,7010555477762455486575),(224,14906365357681660993574),(229,633901773527669425848832401568),(231,819240),(235,68916741670855888661094548),(240,1042402339380668812306992889908),(242,12282388532),(243,12550823988),(244,7859020123015071555636),(246,9408668240538688847912),(249,122112982218903476593360949),(252,4612100396325907234836),(254,572025878662799389),(255,103916265185332),(256,9445872508950931685533),(257,846777896961998900),(258,828760198978109492),(260,846777896022474804),(263,41875347291908033343314801680727457833),(264,14906365357681728126998),(265,886458768070675109866157563942),(276,968374534258720808),(278,12416639016),(279,534855084593230303423527796868),(280,1148557008167354556),(281,1531277205459083284),(284,15053106167432971141196),(285,126038486647600380874498089),(287,103915527053364),(288,140204511453359),(290,103915459944500),(291,139100905906228),(292,139100905775156),(296,69521425955105635424428166),(305,140200551833772),(306,17114325164),(315,62128917299217),(324,4686036006804967432279),(325,99143871148965503710101574),(326,16107995177),(328,9408924968811555815614),(329,8449581681490282053765),(330,9335137992517053251729),(333,1387138925357015081),(340,8052371654595078839079812725096469),(341,77380661420845722727334087),(342,348491517981192893463843736415967293112476),(344,563012082338177053),(347,463926290647785513),(350,4686036006804967432254),(351,69521425955105634350530710),(356,224306412503116),(358,1144037465621446861),(359,15101288663),(362,180326148710470),(363,114860939934234693262360653),(364,1711436586065436741),(368,1085491220154343584),(371,314470925933343347038734303240),(379,702630268930662497),(380,42374274362500237925765276565433253920),(383,986407079945412756),(384,224854020571180),(385,572019281996005463),(387,1031444175731146949),(389,7637744768020833730696),(390,972895731106570390),(392,9445818456958974992544),(395,1022615853111158436091971485783),(401,4612140935321771155488),(403,1013428677709635731),(407,1855509437507485704),(412,1974312),(414,12415565864),(416,122060287959187),(424,140204712902876),(434,12544200348022692020230),(437,990909030103941206),(440,4381532852986488014811211315847230),(443,15237519568273341603919),(444,846779399838072838405339791364),(445,120960709206212),(453,77379554494590914934702240),(457,131956832239657),(460,34156139364759487774007332),(461,8191178622027387027601),(462,1153061709319905493),(463,140202431127709),(469,3800484190580992426020),(475,1585320400316006429),(477,563003286044237904),(483,77380661366775036320866470),(484,16980295892),(485,534855083486168915334253674544),(487,123709890871453),(488,72845455315073572302602373),(495,1148557009375387700),(502,1135030266232430748),(514,1032535087911376314794867335204),(520,68010194893606654997430422),(548,102),(551,846777896961876020),(554,4612194981816908292113),(556,69520577224711166858862737),(559,1153061708514386092),(560,1139536614907355324),(562,972894631594598548),(563,1139527816062410804),(569,886432171481282662989432143895),(570,104465886789684),(571,9408965499557860810886),(575,1148544363515281623),(576,103366375022644),(578,38387195256955057289469993),(579,132506252386488),(589,33853944789819433645621292),(590,557140121031258947366996328593),(593,140754602909879),(594,14611532742963426402382),(610,828757449729155124),(613,61151749671353084752672189138275213332),(616,9408663727043187736616),(617,3800484193329771479060),(618,72544367756486159990448306),(629,9334881264244320534580),(632,4685968447310246895654),(636,3800484194429753286741),(641,9445872513898733871156),(643,1603340847884836949),(656,1720444885033345071),(657,846777897297674292),(659,103366375276596),(661,1711436585126076501),(662,14499703845221684691022),(665,37783433323425291303231529),(667,828762946817654836),(670,1153061709319864477),(673,1085487370991141009),(675,139103053717710),(677,8449626711987856973876),(678,10920963413135516311560),(679,9334881264244320411700),(700,243207025469734916),(701,218254266122244),(703,213861052039244),(704,222652312633348),(705,224851335888900),(706,828760199582089268),(708,3800466178930859606048),(710,15385147562958699012137),(714,631425893449080649251190112412),(721,3350817),(722,3252517),(724,3350821),(726,3252519),(727,139100905914420),(728,77380661330763833635692734),(731,1589797059492626440),(734,3547433),(735,828762948495392820),(738,8449568153646620778548),(741,563000536660877332),(743,1657386792527913039),(745,3383607),(750,3547447),(758,3547457),(759,3252549),(761,9335025395928627650612),(763,3624304673),(764,1139543210634485812),(767,1531279404482338836),(768,3481929),(771,222657145061452),(773,217709342736460),(774,1148538315932745878),(775,563012082607071261),(777,1878056574514536489),(779,193520556802065),(782,66498779274586697919266868),(786,65289853495511063467188277),(788,1544804499565822014),(790,77380661380303427724353588),(792,93089243672388033121927172),(793,4649011904371877331020),(800,563003285104361501),(803,7859141735599918260276),(804,563012082606710825),(806,15385071001765033975876),(808,3481957),(811,31133566489221897969254408),(813,117107988676660),(814,3481959),(817,572019281996030039),(818,1139511871331786804),(819,34156213151733582917926950),(821,1013423728363749521),(822,139103322153144),(827,104465886666804),(832,1139542662221308052),(834,16107307089),(835,1657393389933207569),(836,3136315816840482070533),(839,1153060607123234868),(858,8117540287063797243956),(868,10469777441),(870,86321663098932),(871,8449437548707335872564),(872,8449437545957482864692),(876,5172640918832600321210662622199840),(878,959367336950997044),(880,9408924942419383951412),(896,9445872508950931677236),(902,16174071908),(903,1153060607525888052),(908,77380587534781988810170556),(909,38388006967746291124650022),(912,1540287703718486098),(913,12618036870511105556559),(917,1720444885033271358),(918,846777895552704564),(919,14021056788619625930829),(920,15237582618667923464254),(921,3416421),(924,3383639),(926,3800452665382459850760),(927,3416445),(928,940940827135494306750597283869),(929,14093884496544566927422),(930,1153061708313116883),(932,1148557009375412428),(934,279245719435739153),(936,9445872513898734010420),(937,3383679),(938,140751985369140),(939,3121521),(940,959370087072161844),(941,140204713017564),(943,4685981958111276490793),(946,1974372),(951,4612235508163019161636),(952,828762947891413044),(954,1878056576125411364),(955,1148519072331612310),(956,3416405),(957,1130504672546816052),(958,828760198038405174),(960,3514721),(961,2892097),(962,9445872502353795154133),(964,1153061709319733439),(965,3449173),(967,4169401056556021424148),(970,104465886642228),(971,572008833413857312),(972,470472832268456805746699124823),(976,1878069770264944708),(978,38388006967750141026107440),(979,3023207),(980,4612194980717195272240),(982,3320765255823988736044),(983,4612194981816908029997),(984,38387195049764182105923592),(987,1022632168001088806074351689766),(990,121510330744989),(992,3984960646214528458837),(993,108202661326193491427246103),(994,11474338738489728098345),(997,14020088505353087189077),(1000,8322211925),(1001,13208332683068834242601),(1002,77380661308242536896782496),(1004,3514709),(1006,4685981958111746252841),(1007,3383655),(1009,1720444883154198590),(1011,8707709976289488240677),(1012,139103053660317),(1015,13577375657532226019369),(1016,8043753310768959438996),(1017,38388006967746290587664416),(1018,4686036006804967112745),(1022,12415582260),(1023,1396185707164614694),(1024,27649359904),(1025,571987392601571360),(1026,4686022494356817502249),(1027,4612194981816908390485),(1028,2287612460464636952584),(1029,176480005865564),(1031,999917329071644804),(1034,3449161),(1037,4612194981816908349525),(1038,38387896201690914952200230),(1039,9664012297),(1040,633901773121827541580049457358),(1041,13614269145679644835878),(1048,846777896962129972),(1049,631422265490741918531276832820),(1050,169328482099236),(1055,12618144956902162448454),(1056,3800443658184346435652),(1057,132505782591633),(1059,62871706505693199774892168),(1062,812177524770745469035511873575),(1066,3514711),(1068,140204511600823),(1069,1130506872912248884),(1071,1876008),(1073,34155954870293305429254226),(1076,1531274456545656883),(1078,1139536614907355284),(1084,1148541614333288500),(1085,563017030878871584),(1087,4169401048307872350216),(1088,77380661308242536427020448),(1089,1711436586065731629),(1090,3514697),(1093,1441182120482775072),(1096,1531279404817883218),(1098,302206635342652659244911572934223169110024),(1101,3547445),(1105,140751918506168),(1106,1477242806694625348),(1112,162730472669201),(1113,34155881083315910609518624),(1118,3984951637365066612804),(1120,77380144799408472895103136),(1121,31133566403654604560826376),(1130,132503634845841),(1138,8449599696438547423365),(1139,1126024165952250003),(1140,1819630178901876768),(1141,117110270566547),(1148,1148541614467752086),(1152,8781474434586324025489),(1153,1720444885033271351),(1155,13208377720165559361615),(1157,4612172462718655832146),(1163,15237506057473788264470),(1169,508966136889983024),(1171,1585320401457242144),(1175,1878056575655247892),(1176,9408969982263881269300),(1177,77380144799411771631329440),(1180,33249260460539738727956502),(1183,314474553005990655443782287404),(1184,1860043277261791270),(1186,34156213174254881468710950),(1188,1787976884513071108),(1189,3800443658184345960468),(1191,7261414632850921361004237825884236),(1193,9408979020254293754028),(1198,7261949488229886841417075192561680),(1201,1477234008655208465),(1206,6652877967325561373997792987021382),(1207,138551150108828),(1213,222855504344242878904793227270),(1214,1612349146651205670),(1219,1612345298226176038),(1221,208915733127260),(1225,116558702747783),(1228,1139534415213011092),(1235,1130533264211607716),(1242,3136320334185749331972),(1247,9445746396066469290144),(1250,1139540462862303411),(1254,175929444081696),(1258,12987079838376621506589),(1269,140202833780920),(1272,208915598639163),(1275,31132976175410886998548484),(1276,118209782145156),(1278,1612345298024325127),(1284,4169459609947844452384),(1285,945824576877196547209141010476),(1286,15385048483766427336781),(1287,1612345298225651719),(1288,3800421122591674408982),(1294,210015244632123),(1295,623989487689483388551901184148),(1296,118211795779732),(1297,8892262985418631422092),(1299,33853944789827131569438764),(1302,31133566412661803815411720),(1306,8412688192243149996164),(1307,623994625845600194305648066696),(1309,4686035998008270356512),(1311,69218862224589580804358277),(1313,1824027674583752780),(1316,120960709206164),(1319,1148536114828992690),(1322,13577366650332836921392),(1323,1080987069898653895),(1327,2924897),(1329,6936818032816577216652),(1330,1711436585126035547),(1339,1148557009375371469),(1341,8892267488468502978700),(1342,140202833780893),(1345,122060220833990),(1346,1603350193599430733),(1347,119997989111270446650196038),(1354,841827035328706507723679875078),(1356,139103322177720),(1366,139104395919544),(1374,122060556394709),(1377,100615448576132),(1381,33249260510085932839911446),(1382,1544791303614152742),(1394,9445881516150320775343),(1395,9445881505701805949078),(1398,7261382443689632330002191803170860),(1401,1153061708313141438),(1404,3800421130838347161622),(1408,13134969046239419998249),(1412,140204712902846),(1419,9445881507353825247377),(1420,999917878962176135),(1422,122060220833927),(1424,34156213174253781957345348),(1432,1130525566757953671),(1435,1153061706366836926),(1439,202317723713553),(1441,1657386792661942313),(1444,72845344589573134576918664),(1448,238051851051040),(1449,1148518522240155798),(1451,9445746363622755115089),(1452,140204712853688),(1461,1837528577726980174),(1462,886453927976544622506294968343),(1464,1842018980395655174),(1465,1878069770600489028),(1470,15385147558008279416877),(1471,1603336999258464292),(1472,3800484194429417340950),(1475,1657386792662081584),(1477,140202833797304),(1478,4686036005155699957847),(1485,9445746396616225054880),(1493,3800484193329906098217),(1494,1153060606586691772),(1497,4685936918815998140457),(1499,1612349146651205719),(1503,10846928735012546469897),(1504,1540287703248683030),(1506,999919528229519510),(1512,140204713033950),(1513,26296165952668867930267652),(1522,123709689569425),(1525,14564368470),(1528,14563328084),(1531,139103322169528),(1533,1819630175009447968),(1535,124833028351988749761298454),(1538,12416639028),(1540,1783478785128718412),(1560,1153061709118447799),(1564,15237506057474727665705),(1567,4612194980716792684626),(1568,4686036006804967055413),(1572,1616862093603905637),(1576,1387164214124494889),(1584,1531292599561445461),(1585,1540300898462031959),(1589,855785096552529959),(1590,1585329197751713884),(1592,1657386792527724585),(1593,175929444253737),(1595,208915598770235),(1598,175929444253741),(1600,1657386792661942317),(1605,222109872152620),(1615,15237474527328594223145),(1616,1585335794821341216),(1621,1657386791655301168),(1632,1387137825308483604),(1646,1148519072331612183),(1655,9445881505701604622486),(1659,12819292332)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753252 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x25c06b80d10129 0x112433180a50196 0x435e80130d76 0x330431840958d8a) (w 0x199c02984b90136 0x2cc09380b10176 0xca414f81c90282 0x19bc1298316812f)) (q (w 0xfc424584e51246 0x1b1c2ae83510eb6 0xf9c22486630652 0x2540e486bb0026) (w 0x25636280010d7a 0x1f4404a83c90df9 0x25636180010d76 0x217c38c80db0395))) (q (q (w 0x26e34083910ad6 0x1e1406d8b9b1041 0xe442b583e108c2 0x2c340809b0726) (w 0x25436283c90d8a 0x7b204ac0130002 0x164016409b9586 0x4c08488eb0136)) (q (w 0xb611680950a52 0x29648387a70b9d 0x1adc1d0802d0d4d 0x9e44748433039a) (w 0x181430085ed0c7e 0x302430385ef0516 0x2541fb83f301de 0x112414f83f90d8e)))) (q (q (q (w 0x1af41ac83290d76 0x27c43d640cb8002 0x177439f8b7d028a 0x17bc14586050bfa) (w 0xa7c1fb83f31812 0x64434840d183b6 0x34424985350d16 0x16409640d18652)) (q (w 0x1adc11688eb0136 0x414042842701a2 0x4c22480950196 0x1af41fc86c706b2) (w 0x16635f80010d76 0xb443d82550d6d 0x7340b186a70a32 0x14a40d8809f0742))) (q (q (w 0xfe436383f707e6 0x9fc24684530652 0x113414f809502e2 0x435e86bb0892) (w 0x12e45df409b80b2 0x2edc4c3895d0586 0x1a4439c87df102a 0x41421385350d16)) (q (w 0x26c2468329053e 0x5c413f8c090b5a 0x112414f8059089a 0x25400086bb0d7a) (w 0x20d406381f480b3 0x18142fd889b0e72 0x48c41a409b83b6 0x12dc2e3866f1902))))) (q (q (q (q (w 0x17d42bf85a906ee 0xb0c14580110be2 0xb435b809b114a 0x198c363829f019e) (w 0xed41d083290776 0x9dc35386c1027a 0x1aec02c83590016 0x4c04a80010d7a)) (q (w 0x25240f982108023 0xa140ed860b0c0e 0x5c43d786b7014a 0x44016844d091a) (w 0x1b1c14f82770d4e 0xe8419483bb0cc6 0x2c360813d076a 0x435e86bb00b2))) (q (q (w 0x25c5084011812a 0x2054543402d83b6 0x273407785e71812 0x3242fd40598652) (w 0x1d5c29a40978bfa 0x25c4b6849318e2 0xca41f88059084e 0x15fa02cc649053e)) (q (w 0x44c2f8866f06ee 0x25e14f83290516 0x132c0a1801706f1 0x1ce43ef89410cf2) (w 0x18142fd88851136 0xeec09e83b5012e 0x1b1c194826b00b2 0x1adc32481c90cc6)))) (q (q (q (w 0x2c360802d805a 0x1aec1ac8013019e 0x4400086bd012a 0x4c067802c8023) (w 0x112404a80010d76 0x1663c1842e805b 0x1a2a008c0110d85 0x29f43634097922e)) (q (w 0x2c3608c410137 0x27c0c586b6813f 0x2c00086bb0d82 0x29600880950026) (w 0xc1c09c8625044d 0xfc420382e705a2 0xb440278846818f 0x127407b80c717ca))) (q (q (w 0xf6c05f841100ce 0x1cfc07040c78216 0x1e9433883fd07fe 0x31c3538685167e) (w 0x33c25a87f504a6 0x1afc0e4842506b2 0x2394004809b0c92 0xc9c1ed86b70d7e)) (q (w 0x112404f86490722 0x25400080a50d76 0x4636180130022 0x76c4a482a91295) (w 0x1254295409b868a 0x7e43ec81230d2a 0x2bb204fc3b10466 0x14c44f8849509da)))))) (q (q (q (q (q (w 0x189c39f865d0a56 0xca4420827d0c46 0xec41a2886307e6 0x14c42768b6c814b) (w 0x17f42fd873f0fbe 0x2945e080310586 0x16b404d809f16e2 0xfdc60482c90b4a)) (q (w 0x218c13e828307e6 0x1ae41a283b11082 0x254008829f0652 0x112400086bb0d7a) (w 0x4440386b88137 0x1af4224809b012a 0xc401b81b28137 0x2f0404783f30242))) (q (q (w 0x2942e588630e46 0xca401683450762 0x112404a80010d76 0xb636186bd0136) (w 0x156427f8b3709a9 0x104c618826b088a 0x1ae2018c00b0aca 0x137442640378022)) (q (w 0x322c38d8275037e 0x41c25285ad0c0e 0xb5459f8b6b0b46 0x19bc4c5852f1106) (w 0x342f1868b0bf6 0xbc1fe86b7045a 0x1094067829f0606 0x12d428a8c41068a)))) (q (q (q (w 0xb402380370892 0x1afa006c013012a 0x43c353885f08aa 0x30fc5ab88bc805f) (w 0x123422682810f82 0x217c35f829f068a 0x112401786c70aca 0x2540168047006e)) (q (w 0x1ae2006c00d0026 0x25400884490116 0xbe00086bb001a 0x19ec34b80990e41) (w 0xa6c0b086350c56 0x1a2405d80b11292 0xd140e4829f01da 0x112435c842503b6))) (q (q (w 0x3400086bb005e 0x4604a8011005a 0xc635b850f0061 0x3f429880af012d) (w 0xc425981b50742 0x2164135851315e6 0x1594209800b0d6e 0x31cc289880a8063)) (q (w 0x2cdc18482530aa6 0x60422383a1079e 0x159408584130062 0xf3a018c29f0d8e) (w 0x43c0c38be51102 0x11240088030806f 0x4c00086bb005e 0x1b0c04a800d005a))))) (q (q (q (q (w 0xe2c49982d0801b 0x461c888c1137e 0x89c41f81391599 0x4e0ec84f509ee) (w 0x1cac2a682570935 0x1a8c29782d9033e 0x21542f685bd0e7e 0x1cf41be862b0c46)) (q (w 0x42016c515053e 0xce4006402f821a 0x11e241800c8063 0xd342bc80910055) (w 0x20fc1be8a0f09ee 0xfe40a687390fbe 0x435d8bb3053e 0xae00586c1089a))) (q (q (w 0x2e045658139036d 0x2402045c44d053e 0xb4432b84cd0272 0x3d4166804f019a) (w 0x22c057839b00f2 0x5dc13381d100d2 0x1ac41f381090402 0x15a402386bf0056)) (q (w 0x2ecc35b8425001a 0x2c36081490d4e 0xae00086bb07f2 0x171c1d287531415) (w 0x5ac628876f092e 0x145400086bb07f2 0x163431140698232 0x13dc0ee883f127e)))) (q (q (q (w 0x1aec226811d00d2 0x12fc26085150002 0x47c03f8cc080d3 0x182c0b98a270af6) (w 0x14c429782d7074a 0x1ce444d873f0c72 0x144029862b0c46 0x3426b802d06fa)) (q (w 0x12fc260851507f2 0x1aec14f8b8d00d2 0x14b43b7402d8002 0x15e405a81170b32) (w 0x47c16b817280f3 0x50c4a0868b0c72 0x318c41f834d00f2 0x2ecc1fc800d09ae))) (q (q (w 0x1a425f84c10a2a 0x435d829f171a 0x95c3954069805a 0x1ce442a811f0d46) (w 0xfe400684d700d2 0x1aec5c684c10a2a 0x94c31440698002 0x1a427b8013107e)) (q (w 0xac362802d015e 0x1b0414f8bb30d6e 0xfe4018800b0d72 0x4e36380010d76) (w 0x1d92015c5630739 0x1d22016c00d056e 0x3453b85630946 0x1012034c02d0d6e))))))) (q (q (q (q (q (q (w 0x196444d861304f6 0x155c4a784fd0cc2 0x135c1f883f307ee 0x158c2a280010d76) (w 0xf1a03cc119001a 0x4e4259823b0a1e 0xdf45c08acb0c46 0x113400086bb053e)) (q (w 0x1fe006856304d6 0x122c3288b0105dd 0x464628816b0b9a 0x2d4c075815c8117) (w 0x1fc057808b03b2 0x4243de806314f6 0x17c35386b10676 0xb4416980790292))) (q (q (w 0x2c13584a301f6 0x1aec14f800d0ac6 0x1afc01686b70002 0x4c03486c5008e) (w 0x4e35c84490062 0x16d445882950d4d 0x120c35f81190356 0x1b141c8800d07b2)) (q (w 0xbc35340478d7a 0x46411d85b51162 0x15bc1c884830d7e 0x1af40188047001a) (w 0x253a009c6b90026 0xfcc1fb84970cb2 0xa0427c890b16e6 0x112414f80ab039e)))) (q (q (q (w 0xec41a2800d09ae 0x4c00086bb0fa2 0x11e3b2800c805f 0x1f441d8802f01aa) (w 0x435d8013068a 0x2c01686c0805f 0x2dc062402d8062 0xbc35e800d06b2)) (q (w 0xb435b80130fa2 0x121436380010d76 0x2c36080471756 0xc400086bb0026) (w 0x36241814a8003 0x181a009c14f043d 0xedc4ea8a43124e 0xed411c402d8206))) (q (q (w 0xc043d68a65005f 0x96c0a088228063 0x2a414940478fde 0x96c25a8a0880c7) (w 0x1e6005815480d3 0x1b2403483cb0d6d 0x40e4800b0d82 0x1af401a899880ff)) (q (w 0x1b0c03c86c700fe 0xdcc5f585f30906 0x442f86c5069e 0x19b40ff8460806b) (w 0x61203cc00110da 0x1e435e86bb0906 0x155203fc0350d8a 0x69425983a10f12))))) (q (q (q (q (w 0x72414f83290cce 0x1b240a084830d86 0x147c069868f0d6e 0x1af403f86c70aba) (w 0x1aec00586c110be 0x43628079006a 0x1e625a8804806b 0x28fa03fc00103d1)) (q (w 0x49a045c001026a 0x23e1958055038e 0x132048c5d30f6d 0x72403e409594ae) (w 0x18e000806280fb 0x273200fcb1d003d 0x203c1dc83f100b2 0xd3c2948a1f0d62))) (q (q (w 0x1b0403c86c280b3 0x145424180978d6e 0x26642f800b006a 0x1bc194805b00b1) (w 0x1b1c23f86bd0d86 0x217c031800b006a 0x7a02cc0990906 0x18c02c82cf0102)) (q (w 0x7e1ac8bf10d76 0x1ad404380f10f79 0x1b0202cc001069e 0x1ec202dc00b1766) (w 0x3fc08686a7103e 0x1af42b786c10022 0x217c00f800b00b6 0x217c005809680c7)))) (q (q (q (w 0x18e03180350a2a 0xc2c03981a70129 0x424210800b00da 0xa7c57c406f80d6) (w 0x22c03780088103 0x1a9c43f807f009e 0xbfc16886c30d8e 0x10940a080a701ba)) (q (w 0x204057808f053e 0x7c42f80630906 0xac435840958002 0x217c01a80950d86) (w 0x3fc40440958906 0x1ac403e80568133 0x1b1c2b2803914fa 0x50404a86bd0d86))) (q (q (w 0x1b04031848310be 0x327c31c40578016 0x1bc168407d98da 0xbc03e8c0905a6) (w 0x29c1cf807f0012 0x1ac404589490b06 0x19040278053096e 0x724194887f0cce)) (q (w 0x2cc05884830d86 0x23c04086a7015e 0x1b1c35e829f0282 0xd402b83910d82) (w 0x18c42f800b003e 0x174c5ff401f8002 0x7e00f86b6805f 0x14c0b380190581)))))) (q (q (q (q (q (w 0x2200cc5fb0b66 0x9ac3bb80b90cee 0x14e0008c0503ca 0x1b1c3f982530f29) (w 0x400d800b0d82 0x7942e286c30392 0x217c01a8483180a 0x17140298001003e)) (q (w 0x400f8c0503ca 0x78c4fe8a94803f 0x8543f184f509ee 0x1f7c3a9878b0ffe) (w 0x1a5c34586910bba 0xb45fd403584b6 0x4143a640578206 0x71c2db861680c7))) (q (q (w 0x1444bd406f80aa 0x20442083f707e6 0xec41a28863024e 0x20ca028c3290fa2) (w 0x1b0a03ec0010212 0x7c35c407f8906 0x200c3bc88688117 0x1a436040958bca)) (q (w 0x96c0a0813e80d3 0x2c034885e8137 0xe840d2406980fe 0x1b1c194855d0106) (w 0x1aec034885f0392 0x1fc04586c50fa2 0x10cc5a8864480d3 0x1a442f83b10652)))) (q (q (q (w 0x272034c08b00fe 0x217c02386c70aba 0x1f4435d86c10d92 0x22c03f800b0d8a) (w 0x5c046408380d2 0x1de439f85d306ca 0xa7415185b50b66 0xec443f816900f6)) (q (w 0x40a081c90652 0x1c45988100802f 0x1941c3407b883e 0x18403d8009003a) (w 0x143c28585b104ca 0x3fc03f84d70016 0x107c3648087010a 0x99200ec001084a))) (q (q (w 0x1404039818d0a96 0x19c03682bf05a2 0xc06080711632 0x2c23f841f003e) (w 0x28c12840658002 0x19400481350da2 0x420f80870016 0x13427f82aa80cb)) (q (w 0x4c4122815b1062 0x2c0608cef15ce 0x420f807f09ae 0x28c3bd8100809b) (w 0x1343668009026a 0x13c00e80650a12 0x1b1c043841f002e 0x72402880470d76))))) (q (q (q (q (w 0x1b04364808510be 0x109403480ff0106 0x22c03f84d70016 0x20c200bc6b70002) (w 0x4102401d8002 0x13600084c4808f 0x822028c0010405 0x405340658002)) (q (w 0x1a600080a080cf 0x2a2041c00103fd 0x40f2408d8002 0x27e00081e6813b) (w 0x922050c0010261 0x412340a58002 0x2a600084ea814f 0x148a055c0010a05))) (q (q (w 0x429340b58002 0x2e60008474816f 0x1ff205dc0010a6d 0x42a740c78002) (w 0x32e000823e8193 0x1612066c0010901 0x42d740cf8002 0x35600085be81a3)) (q (w 0x21a06bc0010be5 0x449840878002 0x36e00083de81b3 0x1206ec0010bf1) (w 0x431640058002 0x396000864681c3 0x113a075c0010ced 0x436740ed8002)))) (q (q (q (w 0x3c600086d081df 0x1b82079c0010db9 0x438040f58002 0x3ee000870e81ef) (w 0x1cb207ec00117a5 0x40b241058002 0x42e0008664820f 0x1d42069c00101a5)) (q (w 0x43aa410f8002 0x45e00087588227 0x1dc208cc0010cb5 0x43bd411d8002) (w 0x48600086b4823f 0x3012091c00108cd 0x4366412d8002 0x4d6000833c8263))) (q (q (w 0x216a09ec00103c1 0x409441438002 0x6e000801a8253 0x4920a2c00110f1) (w 0x426841258002 0x52e000861c8293 0x8a2051c0010145 0x4013414d8002)) (q (w 0x4be000812e804f 0xca0a7c0010bed 0x50404840018002 0x24600b86bc8067) (w 0x3e2073c0e70521 0x138428d8c7d1956 0x1e42f1866f1686 0x96c04d84b50ebe)))))))) (q (q (q (q (q (q (q (w 0x4d45fb409b8392 0x1fc229809a81f3 0x26e00586c110be 0x26c28a80790d81) (w 0x1e6005885f00fe 0xbe3ef8473005d 0x15602a832d024d 0x1f5203cc0790d8d)) (q (w 0xdc1e7881f0132 0x4cc1f740378392 0x1ec1a08265055a 0x94c0a08037020e) (w 0x10420585b10d82 0x7c03c85650072 0x2c42f807f09ae 0xcba01bc091071e))) (q (q (w 0x1cc129804f0066 0xf3c036806b0cd6 0xce08684130282 0x12b417289a70201) (w 0x28401983ef0596 0x4345f28cef088a 0x104c0e480550d4e 0xf2414f8081015e)) (q (w 0x1e42b280390d82 0x5c00f86bd0d76 0x2c42f807f09ae 0x1d200bc6b7006e) (w 0x3bc67b40339086 0x57400b801f1326 0x2e405d811d01aa 0x217c23e80c3003f)))) (q (q (q (w 0x7a01bc017025a 0x5c096885f08fa 0xde01b86ba803f 0x83a01cc96f02b9) (w 0x24e202ac0cd01e2 0xa7c057825318d6 0x1b0400f84b50fe6 0x217c0e4847d013a)) (q (w 0x22c3e8812d068a 0x5c00d803700fe 0x9ac05f80548037 0x82c363877d00a6) (w 0x4b442f847d013a 0xdc04580ad002e 0x3b400440178036 0x4a4023401b822e))) (q (q (w 0x2f405d401f811a 0x53400f800900d2 0x63a01bc09d045a 0x191431d8a0d0bba) (w 0x2fea016c02d1486 0x5043cb802d012a 0x2072016c3b30502 0x46c27b83490276)) (q (w 0x1cfc3ba835d13e2 0x96c481869d0ef2 0x33da029c5150502 0x21c1108009009a) (w 0x534116809d0186 0x42c0648008809b 0x24094806480ab 0x1932034c1170232))))) (q (q (q (q (w 0x3282036c287091e 0x1b0a039ca8514be 0x2fc435f86c1100e 0x144436280170016) (w 0xca40244075826a 0xce42b880748093 0x1afa03ac6bd0a8a 0x30408c4079802e)) (q (w 0x1c4034407b9492 0xdc403d85390a8e 0xce400586c10d86 0x96c09a838d1146) (w 0x2af429c806880e3 0x1a609a88a3163a 0x1c437680490dd5 0x48c19c800b0d92))) (q (q (w 0x1aec03483f1026a 0x1d435d803700f2 0x444497869c806f 0x50c00e87430112) (w 0x1262a089c50a26 0x2e1c50e87e302c5 0x4f417886730d3e 0x123c02483a10fd2)) (q (w 0x12d412d8b210916 0x1b0c35b82810652 0x1e422680a50d72 0x1aec09a8339009a) (w 0x2c360803700ea 0x24c24789f68093 0x1e3c59088b30b12 0x1ac4140812b0766)))) (q (q (q (w 0x12d419486c90d72 0x1e419c844d0d86 0x2c3608049006e 0xfb406f40378d7a) (w 0x19c51a4049957a 0x13600b834f071a 0x1b1435881fd0d6d 0x2143a686a680d3)) (q (w 0x1adc51b825b0282 0xdc00586c10d86 0x75c0138021004a 0x35c090804d1442) (w 0x5c1c6834f00ce 0x9609680688043 0xe3404e8027045d 0x140128069004f))) (q (q (w 0xa5a002c017071a 0xdec0148083175a 0x5c1c6834f06d6 0x1e042f18056804b) (w 0x2bc10a85db0ba6 0x5040128547061a 0x1b04358856904b6 0xd3c00586c3018e)) (q (w 0x2ab41c94025871a 0x2c0108005004a 0x1600b838d006e 0x2bc14c87c50429) (w 0x860a083830702 0x27c402984970075 0xd428a85330f96 0x130414080450d8a)))))) (q (q (q (q (q (w 0x1afc0a084f1097e 0xf42012c01704b6 0x4c4004805d14c6 0x1ac18c82af0212) (w 0xb4419a8087083a 0x12cc05280dd01f6 0x50403186a709e2 0xdc00586c104b6)) (q (w 0x1b2401640298ad2 0x1b0401280290d62 0x1adc35c86c30d7e 0x1401b800b025a) (w 0xa40124035802e 0xdc35c800b0d82 0x1845e28032804b 0x12c02186a711aa))) (q (q (w 0x98467b815d007e 0x2e408e80d512c6 0x28ec06185fd07e2 0xa0402286c50f42) (w 0x5c00586b90d7e 0x134c1d080f68053 0x2d40448111026e 0x2942b480a90192)) (q (w 0x940a786b70052 0x1ae436186bf0d82 0x1401a80370016 0x264c0ae4025802e) (w 0x30c08e80bb01aa 0x1ac401686b70053 0x1b2435c86bf0d82 0x2c01a8025002e)))) (q (q (q (w 0x1635e8005006e 0x5c35f87dd0d81 0xdc016c00b004b 0x192c5bf4033800a) (w 0x4741298139027e 0x744fc80eb0222 0x1b1405280c900aa 0x1c01386b9100e)) (q (w 0x1b0435b844d013a 0x2c01980c70d7e 0x7600b8005006e 0x1adc00380270051) (w 0xb4063801d0016 0x1aec35e8037000a 0x1e129800e800b 0x1e62007c3390d85))) (q (q (w 0x1b0435b809d000e 0x33c09b40078d7e 0xe8407b8cf6803b 0x94c3988639085a) (w 0x1adc0a7809d0f32 0x1b042b48bb3018e 0xfe436286c30d7e 0x5c005800f000a)) (q (w 0xa602d8004804f 0xfe401480c7000d 0x9c005800f000a 0xdcc0bc4007802e) (w 0xa60928064804f 0x1b0400386630009 0x1caa002c6bd0016 0x88c12981390f86))))) (q (q (q (q (w 0x4b404e80af0172 0x2252003c7530fbe 0x434353881f038e 0x1b040a0840d05c2) (w 0xce408986b70016 0x1adc12d838f0ade 0x1b0c2b7838f0226 0xb603c80050d76)) (q (w 0x7600b801d008d 0x1ffc481852102a5 0x1a8428a8a850306 0x17b42ee87330e7e) (w 0x198432c865d0d8a 0x1f4c0a0825b001a 0x1e436086b7089a 0x14005802d06e6))) (q (q (w 0x3f42ff400d8672 0x19641df811b0ef2 0x1f4c03b8bab0756 0x185404485fe8067) (w 0x1dc05780070176 0x2c03c86c1089a 0x1ae401687d1025a 0x34002812d090e)) (q (w 0x87c01c801a800f 0x4b404e800b01d6 0x1e00386c2801b 0x9407c82bd0d89) (w 0x1afc35b86c104b6 0x1435d800b000e 0x94c15e401b802e 0x31244be8139043e)))) (q (q (q (w 0x1b1435f86c1096a 0x6c04e812d1532 0x1400586bb071e 0x19b200dc017000e) (w 0x1a016c005026a 0x1e401ac01b0512 0xb6224802d0d8a 0x1c0058025018d)) (q (w 0x1b1428a8096804b 0x135c00580250cda 0x1e003802d000a 0x1b02012c0270035) (w 0x2c0128079006a 0x5ec3624007800e 0x4b400d80050fa2 0x1b0435f8035000e))) (q (q (w 0x26d2002c0170016 0x24c151863b00da 0x1e3c45985890866 0xca414083b30256) (w 0x6e12a8272800f 0x961fb82a500bd 0x17b439f87810e81 0x253c33086590cbe)) (q (w 0x9430783f300e6 0xa7c226805f0206 0x3644734025800a 0x4a004c1190012) (w 0x4e116809d04d2 0x98c092816f0169 0x544111821f007a 0x27400f80e50012))))))) (q (q (q (q (q (q (w 0x1b1a004c013045a 0xa44a9401f800a 0x9e00b81350672 0x2c242aa85470db1) (w 0x157428f826d0482 0x43c1b380268053 0x6bc194802901a2 0x48c5ac855d0d7a)) (q (w 0xce4361866d0a3e 0x28c3f84027826a 0x11fc2328a35143e 0x2c35d8bf1069e) (w 0x1ef2014c0170d72 0x5f41b7802d8482 0x1440928505013e 0xd609a814300ca))) (q (q (w 0xb608f802d0295 0x1964338868712b9 0x44407185fd0c46 0x9ec01a80cb005a) (w 0xa7c30781710d62 0x2c360844d0052 0x1adc01386c50d7e 0x1b0c35c86bd0652)) (q (w 0x5c09a801f0672 0xb403382f6805b 0x1ae401386c50d7a 0x1afc00f83390d86) (w 0x4d435c89eb002e 0xbe40554027803e 0x51c00386b1014a 0x157435e82810652)))) (q (q (q (w 0x6243628b8b0a3e 0xce4361800b0d82 0x1e00b86bf026a 0x318439786330f81) (w 0x1f6434986bb120e 0x194c3288b8b0fbe 0x201c28386bd0c96 0x1b0c0138007091a)) (q (w 0x7c19c86c10d7e 0x5c00281350016 0x9e20f8048800f 0x32c05b81050291) (w 0x4e0038013026a 0x114400f80090d71 0x2600b80070016 0x1afc36080c51035))) (q (q (w 0x1b14007801706b2 0x2400f80d30026 0x32003c00b000e 0x2d242a1400984d6) (w 0x3608480f500fa 0x8c074400f873e 0x7405d826915ca 0x158c079806701ca)) (q (w 0x24003812d013a 0x222c003400981a6 0xc23b8a828027 0x117c02c841f025e) (w 0xac35d8beb0052 0x5a2001c56300ce 0x642c0804f0382 0x2c400785dd0b7a))))) (q (q (q (q (w 0x1a9c33087df0166 0x23c3e9829f0102 0x2c36081410006 0x1c35f86bd0d6e) (w 0x9435d4003802e 0x1ac400586c1004e 0x1b1400186bf0d7a 0x2400b801f0056)) (q (w 0x1b0c35c8007003e 0xc441eb80e68007 0x1aec5f588f9002a 0x207c51640098ace) (w 0xa7c008810d0d4e 0x1afc35b800b0d82 0x7c2b386b90012 0x2600b80070006))) (q (q (w 0x2400f81450d71 0x8c2001c6c30006 0x15542108265014e 0x262ae851f17a2) (w 0x5c00184d70519 0x31dc0184003800e 0x45439f84b70972 0xe6433887a9128a)) (q (w 0x123452a844d0282 0x72435f86b70d82 0x3e00b80070652 0x2242008c3590005) (w 0x174c3ef87790426 0xc0a085e30bca 0x30e430a4015800e 0x1eb43348c610986)))) (q (q (q (w 0x162400d801302ea 0x1400382810646 0x1f9c46140138006 0x34168804f094e) (w 0x42407a80611446 0x304098400d800e 0x116400680010c1a 0x117c070810901ea)) (q (w 0x117c0bf80130d92 0x50403786a7002a 0x1b1435b80450502 0x135c35e86bf0d82) (w 0x5c0088003000e 0x620f85630016 0x3604e812d149d 0x600f80db0002))) (q (q (w 0x15643a282530041 0x122c5904013800e 0x15742ca84b30a7a 0x3c22686c50012) (w 0x1b0c36082810652 0xc008800b0d7e 0x7c35e841f002e 0x600f800d0002)) (q (w 0x5043a68b170d55 0x5c2b286e90e1a 0xbc4004009800e 0x11340a080130966) (w 0x112406380070816 0x3fc5c5812d0012 0x94c02082e10876 0x1594205800b0b62)))))) (q (q (w 0xe4c00f8001071e 0x600b80070016 0x50401940098d76 0x2403c80070006) (w 0x1b0400180010312 0x27466e40018016 0x31c35b86c700ee 0xc00480790002)) (w 0x586c1000a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h30 h32 h36 h44 h52 h58 h59 h64 h76 h79 h100 h116 h122 h123 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u124 := (R (R (R Z3937 u12 12) u60 60) u76 76)
  have good : Claims4 f s2753252 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z1336 u122 122),(R Z2406 u15 15),Z3656⟩,⟨(R u65 Z434 65),(R u36 Z1726 36),(R u124 (R u116 Z2682 116) 124),Z3841⟩,⟨(R u32 Z791 32),(R u37 Z1974 37),(R u121 Z2942 121),Z4125⟩,⟨(R u21 Z1077 21),(R Z2217 u123 123),Z3325,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z65 65),(R Z1390 u123 123),(R u79 Z2428 79),Z3716⟩,⟨Z495,(R u36 Z1774 36),Z2790,Z3884⟩,⟨(R Z904 u17 17),Z2019,(R u121 Z3137 121),(R Z904 u17 17)⟩,⟨(R u21 Z1140 21),Z2329,Z3458,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1533,Z2483,Z3762⟩,⟨(R u79 Z556 79),(R (R (R u36 Z1842 36) u44 44) u52 52),Z2824,(R (R Z3933 u12 12) u76 76)⟩,⟨Z945,(R Z2060 u100 100),(R Z3209 u122 122),Z945⟩,⟨(R u32 Z1193 32),Z2349,Z3521,(R u32 Z1193 32)⟩⟩,⟨⟨Z287,(R u79 Z1591 79),(R u116 Z2579 116),Z3792⟩,⟨Z719,(R u101 Z1933 101),(R (R Z2881 u52 52) u64 64),Z4030⟩,⟨Z990,(R (R Z2141 u44 44) u58 58),Z3293,Z990⟩,⟨(R u57 Z1248 57),Z2371,Z3613,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1340 u122 122),Z2413,Z3663⟩,⟨Z459,Z1732,(R u116 (R Z2696 u100 100) 116),Z3868⟩,⟨(R u79 Z805 79),(R u101 Z1987 101),(R u124 (R u116 Z3095 116) 124),Z4137⟩,⟨(R u85 Z1104 85),(R Z2222 u123 123),Z3333,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1422,Z2450,Z3722⟩,⟨Z505,Z1785,Z2796,Z3909⟩,⟨Z923,(R u36 Z2028 36),Z3158,Z923⟩,⟨(R u85 Z1157 85),Z2335,Z3496,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1545,Z2487,Z3774⟩,⟨(R u79 Z645 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2840,Z3943⟩,⟨(R Z957 u17 17),(R u57 Z2074 57),(R (R Z3232 u59 59) u64 64),(R Z957 u17 17)⟩,⟨(R u32 Z1200 32),Z2355,Z3564,(R u32 Z1200 32)⟩⟩,⟨⟨(R u79 Z334 79),Z1597,(R Z2592 u122 122),Z3820⟩,⟨(R u79 Z757 79),(R u101 Z1938 101),(R u116 Z2897 116),Z4057⟩,⟨(R (R Z1014 u28 28) u52 52),(R Z2164 u122 122),(R u124 Z3301 124),(R (R Z1014 u28 28) u52 52)⟩,⟨(R u121 Z1271 121),Z2375,Z3617,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1364 u28 28) u59 59),(R u79 Z2417 79),Z3670⟩,⟨Z476,Z1757,Z2766,Z3876⟩,⟨Z883,(R u101 Z1997 101),(R u124 (R (R Z3101 u122 122) u123 123) 124),Z4146⟩,⟨(R u85 Z1109 85),(R u124 Z2261 124),Z3341,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1441 u76 76) u96 96),(R (R Z2460 u44 44) u64 64),Z3747⟩,⟨Z528,Z1811,(R Z2802 u117 117),(R (R Z3918 u12 12) u76 76)⟩,⟨Z927,Z2045,(R (R (R Z3181 u30 30) u58 58) u64 64),Z927⟩,⟨(R u85 Z1168 85),Z2341,Z3506,(R u85 Z1168 85)⟩⟩,⟨⟨(R u36 Z151 36),(R Z1550 u96 96),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3780⟩,⟨Z684,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2850,Z3952⟩,⟨Z970,(R u121 Z2096 121),(R Z3237 u59 59),Z970⟩,⟨Z1218,Z2361,Z3570,Z1218⟩⟩,⟨⟨Z400,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R (R Z2618 u52 52) u59 59),Z3827⟩,⟨(R u79 Z767 79),Z1958,(R u57 Z2925 57),Z4064⟩,⟨(R u21 Z1044 21),(R Z2169 u122 122),(R Z3314 u96 96),(R u21 Z1044 21)⟩,⟨Z1296,Z2382,Z3632,Z1296⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1373,(R u79 Z2424 79),Z3710⟩,⟨(R Z480 u12 12),Z1765,Z2771,Z3880⟩,⟨Z898,Z2009,(R u57 Z3112 57),Z4153⟩,⟨Z1129,(R u37 Z2290 37),Z3424,Z1129⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1481 85),Z2475,Z3758⟩,⟨(R u79 Z550 79),(R u36 Z1825 36),Z2813,(R (R Z3929 u12 12) u76 76)⟩,⟨Z936,Z2052,Z3200,Z936⟩,⟨Z1182,Z2345,Z3512,Z1182⟩⟩,⟨⟨Z173,(R u32 Z1558 32),(R (R Z2562 u52 52) u58 58),Z3786⟩,⟨Z708,(R u37 Z1910 37),Z2862,Z3959⟩,⟨Z982,Z2117,(R Z3262 u123 123),Z982⟩,⟨Z1235,Z2367,Z3577,Z1235⟩⟩,⟨⟨Z404,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R u116 Z2630 116),Z3831⟩,⟨(R u79 Z773 79),(R u37 Z1969 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4117⟩,⟨(R u85 Z1062 85),(R (R Z2193 u44 44) u59 59),Z3320,(R u85 Z1062 85)⟩,⟨(R (R Z1313 u30 30) u58 58),Z2388,Z3651,(R (R Z1313 u30 30) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1337 u122 122),Z2409,Z3658⟩,⟨(R u65 Z441 65),(R u36 Z1727 36),(R u124 (R u116 Z2684 116) 124),Z3854⟩,⟨(R u32 Z793 32),Z1983,(R u121 Z2943 121),Z4126⟩,⟨(R u21 Z1080 21),(R Z2219 u123 123),Z3327,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1391 u123 123),Z2429,Z3718⟩,⟨Z502,(R u36 Z1775 36),Z2793,Z3885⟩,⟨(R Z906 u17 17),(R u36 Z2022 36),(R u121 Z3138 121),(R Z906 u17 17)⟩,⟨(R u21 Z1142 21),Z2330,Z3475,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z126 65),Z1536,Z2484,Z3763⟩,⟨(R u79 Z557 79),(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z2830 u53 53),(R (R Z3936 u12 12) u76 76)⟩,⟨Z946,Z2064,(R Z3210 u122 122),Z946⟩,⟨Z1195,Z2351,Z3524,Z1195⟩⟩,⟨⟨Z288,Z1592,(R u116 Z2580 116),Z3810⟩,⟨Z720,(R u101 Z1934 101),(R (R Z2884 u52 52) u64 64),Z4033⟩,⟨Z992,(R Z2142 u58 58),(R u124 Z3295 124),Z992⟩,⟨(R u57 Z1251 57),Z2372,Z3614,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨Z35,Z1341,Z2414,Z3665⟩,⟨Z465,(R Z1737 u33 33),Z2753,Z3873⟩,⟨(R u79 Z807 79),(R u101 Z1988 101),(R u124 (R u116 Z3096 116) 124),Z4140⟩,⟨(R u85 Z1106 85),Z2250,Z3335,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u124 Z1424 124),(R (R Z2456 u44 44) u64 64),Z3724⟩,⟨(R Z506 u76 76),(R Z1791 u33 33),Z2797,Z3910⟩,⟨Z924,(R u36 Z2029 36),Z3166,Z924⟩,⟨(R u85 Z1158 85),Z2336,Z3500,(R u85 Z1158 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1546,Z2488,Z3775⟩,⟨(R u79 Z647 79),(R u101 Z1889 101),Z2841,Z3945⟩,⟨(R Z959 u17 17),(R u57 Z2076 57),(R (R Z3233 u59 59) u64 64),(R Z959 u17 17)⟩,⟨Z1201,Z2356,Z3566,Z1201⟩⟩,⟨⟨(R u79 Z335 79),(R u79 Z1598 79),Z2594,Z3823⟩,⟨(R u79 Z761 79),(R u101 Z1939 101),(R u116 Z2898 116),Z4058⟩,⟨(R (R Z1015 u28 28) u52 52),(R Z2166 u122 122),(R u124 Z3302 124),(R (R Z1015 u28 28) u52 52)⟩,⟨(R u121 Z1274 121),Z2377,Z3618,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z1365 u28 28) u59 59),(R u79 Z2418 79),Z3680⟩,⟨Z477,Z1758,Z2767,Z3877⟩,⟨Z894,(R u101 Z1998 101),Z3105,Z4147⟩,⟨(R u85 Z1111 85),(R (R Z2271 u76 76) u100 100),Z3351,(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1447,(R (R Z2461 u44 44) u64 64),Z3752⟩,⟨Z532,(R (R Z1814 u97 97) u100 100),Z2806,(R (R Z3922 u12 12) u76 76)⟩,⟨Z928,Z2046,(R (R Z3183 u30 30) u58 58),Z928⟩,⟨(R u85 Z1170 85),Z2342,Z3508,(R u85 Z1170 85)⟩⟩,⟨⟨(R u36 Z157 36),Z1553,Z2541,Z3782⟩,⟨(R Z692 u30 30),Z1905,Z2852,Z3953⟩,⟨Z971,(R u121 Z2100 121),(R Z3258 u123 123),Z971⟩,⟨Z1220,Z2362,Z3572,Z1220⟩⟩,⟨⟨Z401,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R (R Z2619 u52 52) u59 59),Z3828⟩,⟨(R u79 Z769 79),(R u37 Z1959 37),(R u57 Z2926 57),Z4114⟩,⟨(R u21 Z1046 21),Z2170,Z3317,(R u21 Z1046 21)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z2383,Z3635,(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1381,Z2425,Z3712⟩,⟨(R Z481 u12 12),(R u36 Z1770 36),(R Z2776 u53 53),Z3881⟩,⟨Z899,Z2011,(R u57 Z3117 57),Z4163⟩,⟨(R u21 Z1130 21),(R u101 Z2304 101),Z3427,(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1482 85),Z2476,Z3759⟩,⟨(R u79 Z551 79),(R (R (R u36 Z1839 36) u44 44) u52 52),Z2814,(R (R Z3930 u12 12) u76 76)⟩,⟨Z941,Z2053,(R Z3205 u122 122),Z941⟩,⟨(R u32 Z1187 32),Z2346,Z3514,(R u32 Z1187 32)⟩⟩,⟨⟨Z179,(R u32 Z1560 32),(R (R Z2563 u52 52) u58 58),Z3787⟩,⟨Z709,(R u37 Z1911 37),Z2863,Z3960⟩,⟨(R Z984 u81 81),Z2135,(R Z3263 u123 123),(R Z984 u81 81)⟩,⟨(R u57 Z1239 57),Z2368,Z3578,(R u57 Z1239 57)⟩⟩,⟨⟨Z405,Z1712,(R Z2646 u123 123),Z3832⟩,⟨(R u79 Z774 79),(R u37 Z1970 37),(R u121 Z2939 121),Z4120⟩,⟨(R u85 Z1066 85),(R (R Z2194 u44 44) u59 59),Z3321,(R u85 Z1066 85)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z2390,Z3652,(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1338 u122 122),Z2411,Z3660⟩,⟨(R u65 Z447 65),(R u36 Z1728 36),(R u124 (R u116 Z2688 116) 124),Z3861⟩,⟨(R u32 Z797 32),(R u101 Z1985 101),(R u121 Z2944 121),Z4133⟩,⟨(R u21 Z1083 21),(R Z2220 u123 123),Z3328,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1392 u123 123),Z2435,Z3719⟩,⟨Z503,Z1782,Z2794,Z3886⟩,⟨Z920,(R u36 Z2023 36),(R u121 Z3143 121),Z920⟩,⟨(R u21 Z1144 21),Z2332,Z3491,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z127 65),Z1543,Z2485,Z3764⟩,⟨Z558,(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z2832 u53 53),(R (R Z3938 u12 12) u76 76)⟩,⟨Z954,(R u57 Z2067 57),Z3211,Z954⟩,⟨(R u32 Z1197 32),Z2352,Z3525,(R u32 Z1197 32)⟩⟩,⟨⟨Z290,(R u79 Z1595 79),(R u116 Z2583 116),Z3816⟩,⟨Z723,(R u101 Z1936 101),(R (R Z2885 u52 52) u64 64),Z4054⟩,⟨(R (R Z1011 u28 28) u52 52),(R (R Z2143 u44 44) u58 58),(R u124 Z3296 124),(R (R Z1011 u28 28) u52 52)⟩,⟨(R u121 Z1265 121),Z2373,Z3615,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1358,(R u79 Z2415 79),Z3666⟩,⟨Z466,Z1755,Z2764,Z3874⟩,⟨(R u79 Z812 79),(R u101 Z1995 101),(R u124 Z3097 124),Z4141⟩,⟨(R u85 Z1107 85),(R u124 Z2252 124),Z3337,(R u85 Z1107 85)⟩⟩,⟨⟨Z87,(R u124 Z1429 124),(R (R Z2458 u44 44) u64 64),Z3742⟩,⟨(R Z507 u76 76),Z1808,Z2798,Z3911⟩,⟨Z925,(R u36 Z2030 36),(R (R Z3179 u58 58) u64 64),Z925⟩,⟨(R u85 Z1166 85),Z2339,Z3501,(R u85 Z1166 85)⟩⟩,⟨⟨Z139,(R Z1547 u96 96),(R u57 Z2490 57),Z3776⟩,⟨(R u79 Z648 79),(R u101 Z1891 101),Z2842,Z3950⟩,⟨(R Z962 u17 17),(R u57 Z2080 57),(R (R Z3234 u59 59) u64 64),(R Z962 u17 17)⟩,⟨(R u32 Z1202 32),Z2358,Z3568,(R u32 Z1202 32)⟩⟩,⟨⟨(R u79 Z343 79),(R u79 Z1599 79),(R (R Z2615 u52 52) u59 59),Z3825⟩,⟨(R u79 Z762 79),(R u101 Z1941 101),(R u57 Z2923 57),Z4061⟩,⟨(R u116 Z1033 116),(R Z2167 u122 122),Z3304,(R u116 Z1033 116)⟩,⟨(R u121 Z1277 121),Z2379,Z3619,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1366 u28 28) u59 59),Z2420,Z3707⟩,⟨Z478,(R (R Z1760 u97 97) u100 100),Z2768,Z3878⟩,⟨Z896,(R u101 Z1999 101),(R u57 Z3106 57),Z4150⟩,⟨(R u85 Z1112 85),Z2276,Z3352,(R u85 Z1112 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1475 85),Z2462,Z3753⟩,⟨(R (R Z533 u12 12) u15 15),(R u36 Z1819 36),Z2811,(R (R Z3923 u12 12) u76 76)⟩,⟨Z929,Z2047,(R (R (R Z3184 u30 30) u58 58) u64 64),Z929⟩,⟨(R u85 Z1171 85),Z2343,Z3509,(R u85 Z1171 85)⟩⟩,⟨⟨(R u36 Z160 36),(R u32 Z1554 32),Z2548,Z3783⟩,⟨(R Z697 u30 30),(R u37 Z1907 37),(R Z2855 u117 117),Z3954⟩,⟨Z979,(R u121 Z2102 121),(R Z3259 u123 123),Z979⟩,⟨Z1224,Z2365,Z3574,Z1224⟩⟩,⟨⟨Z402,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R u116 Z2623 116),Z3829⟩,⟨(R u79 Z771 79),(R u37 Z1960 37),(R u57 Z2927 57),Z4115⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2188,Z3318,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z2385,Z3641,(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1384,(R u79 Z2426 79),Z3713⟩,⟨Z491,(R u36 Z1771 36),(R Z2777 u53 53),Z3882⟩,⟨Z901,(R u36 Z2016 36),(R u57 Z3118 57),Z4164⟩,⟨(R u21 Z1131 21),(R u101 Z2317 101),Z3447,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1496,Z2477,Z3760⟩,⟨Z554,(R (R u36 Z1840 36) u44 44),Z2815,(R (R Z3931 u12 12) u76 76)⟩,⟨Z943,Z2057,(R Z3206 u122 122),Z943⟩,⟨Z1189,Z2347,Z3515,Z1189⟩⟩,⟨⟨Z284,(R u32 Z1562 32),(R (R Z2565 u52 52) u58 58),Z3789⟩,⟨Z713,(R u37 Z1913 37),Z2875,Z4026⟩,⟨(R Z985 u81 81),(R (R Z2138 u44 44) u58 58),(R u124 Z3291 124),(R Z985 u81 81)⟩,⟨(R u57 Z1242 57),Z2369,Z3579,(R u57 Z1242 57)⟩⟩,⟨⟨(R u1 Z408 1),(R u36 Z1723 36),(R u124 (R u116 Z2675 116) 124),Z3833⟩,⟨(R u79 Z775 79),(R u37 Z1971 37),(R u121 Z2940 121),Z4122⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2195 u44 44) u59 59),Z3322,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1315,Z2394,Z3653,Z1315⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1339 u122 122),(R u79 Z2412 79),Z3661⟩,⟨Z455,Z1729,(R u124 (R u116 Z2691 116) 124),Z3866⟩,⟨(R (R Z799 u12 12) u15 15),(R u101 Z1986 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4134⟩,⟨(R u85 Z1103 85),(R Z2221 u123 123),Z3331,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1393 u123 123),Z2439,Z3721⟩,⟨Z504,Z1783,Z2795,(R (R Z3895 u12 12) u76 76)⟩,⟨Z921,Z2025,(R u121 Z3144 121),Z921⟩,⟨(R u85 Z1156 85),Z2333,Z3495,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1544,Z2486,Z3769⟩,⟨(R (R Z644 u5 5) u15 15),(R u37 Z1875 37),Z2837,(R (R Z3939 u12 12) u76 76)⟩,⟨Z956,(R u57 Z2070 57),Z3231,Z956⟩,⟨(R u32 Z1199 32),Z2353,Z3563,(R u32 Z1199 32)⟩⟩,⟨⟨(R u79 Z331 79),(R u79 Z1596 79),Z2586,Z3817⟩,⟨(R u79 Z756 79),(R u101 Z1937 101),(R u116 Z2886 116),Z4056⟩,⟨(R (R Z1013 u28 28) u52 52),Z2156,Z3298,(R (R Z1013 u28 28) u52 52)⟩,⟨(R u121 Z1268 121),Z2374,Z3616,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1363 u28 28) u59 59),Z2416,Z3668⟩,⟨Z469,Z1756,Z2765,Z3875⟩,⟨Z818,(R u101 Z1996 101),(R u124 (R u116 Z3098 116) 124),Z4144⟩,⟨(R u85 Z1108 85),(R u124 Z2255 124),Z3339,(R u85 Z1108 85)⟩⟩,⟨⟨Z88,(R u124 Z1435 124),(R Z2459 u64 64),Z3746⟩,⟨Z512,Z1809,Z2799,Z3914⟩,⟨Z926,Z2031,(R (R (R Z3180 u30 30) u58 58) u64 64),Z926⟩,⟨(R u85 Z1167 85),Z2340,Z3505,(R u85 Z1167 85)⟩⟩,⟨⟨Z141,(R Z1548 u96 96),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3778⟩,⟨Z671,(R u101 Z1895 101),Z2849,Z3951⟩,⟨Z967,(R u121 Z2093 121),(R (R Z3236 u59 59) u64 64),Z967⟩,⟨Z1214,Z2359,Z3569,Z1214⟩⟩,⟨⟨(R Z349 u69 69),(R u32 Z1614 32),(R (R Z2616 u52 52) u59 59),Z3826⟩,⟨(R u79 Z763 79),Z1957,(R u57 Z2924 57),Z4063⟩,⟨Z1036,(R Z2168 u122 122),(R u124 Z3307 124),Z1036⟩,⟨Z1288,Z2380,Z3620,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1367 u59 59),(R u79 Z2421 79),Z3708⟩,⟨Z479,(R (R Z1761 u97 97) u100 100),Z2770,Z3879⟩,⟨Z897,(R u101 Z2000 101),(R u57 Z3111 57),Z4152⟩,⟨Z1128,(R u37 Z2278 37),Z3412,Z1128⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1478 85),Z2472,Z3756⟩,⟨(R (R Z534 u12 12) u15 15),(R u36 Z1822 36),Z2812,(R (R Z3924 u12 12) u76 76)⟩,⟨(R Z932 u81 81),Z2051,Z3194,(R Z932 u81 81)⟩,⟨Z1180,Z2344,Z3510,Z1180⟩⟩,⟨⟨(R Z162 u12 12),(R u32 Z1557 32),Z2560,Z3784⟩,⟨Z707,(R u37 Z1908 37),Z2859,Z3957⟩,⟨Z980,(R u121 Z2106 121),(R Z3260 u123 123),Z980⟩,⟨(R Z1230 u96 96),Z2366,Z3575,(R Z1230 u96 96)⟩⟩,⟨⟨Z403,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u116 Z2626 116),Z3830⟩,⟨(R u79 Z772 79),(R u37 Z1961 37),(R u57 Z2928 57),Z4116⟩,⟨(R u85 Z1060 85),(R (R Z2191 u44 44) u59 59),Z3319,(R u85 Z1060 85)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2387,Z3645,(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1389 u123 123),(R u79 Z2427 79),Z3715⟩,⟨Z492,(R u36 Z1773 36),(R Z2778 u53 53),Z3883⟩,⟨Z903,(R u36 Z2017 36),(R u121 Z3132 121),Z4167⟩,⟨(R u21 Z1133 21),Z2325,Z3452,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1532,Z2482,Z3761⟩,⟨(R u79 Z555 79),(R (R u36 Z1841 36) u52 52),Z2823,(R (R Z3932 u12 12) u76 76)⟩,⟨Z944,(R Z2058 u100 100),(R Z3207 u122 122),Z944⟩,⟨(R u32 Z1191 32),Z2348,Z3519,(R u32 Z1191 32)⟩⟩,⟨⟨Z285,(R Z1579 u15 15),(R (R Z2567 u52 52) u58 58),Z3791⟩,⟨Z718,(R u101 Z1932 101),(R (R Z2880 u52 52) u64 64),Z4027⟩,⟨Z989,(R (R Z2140 u44 44) u58 58),Z3292,Z989⟩,⟨(R u57 Z1245 57),Z2370,Z3608,(R u57 Z1245 57)⟩⟩,⟨⟨(R u1 Z414 1),(R u36 Z1724 36),(R u124 (R u116 Z2678 116) 124),Z3835⟩,⟨Z777,(R u37 Z1972 37),(R u121 Z2941 121),Z4123⟩,⟨Z1076,Z2203,Z3323,Z1076⟩,⟨Z1326,Z2399,Z3654,Z1326⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
