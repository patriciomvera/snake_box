import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s2595842 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1925283) (lf 57349) (lf 57349)) (lf 12684992653) (lf 1531274456545771540) (lf 16846119099)) (node (node (lf 11611021453) (lf 16912449608) (lf 11611021453) (lf 11611021453)) (lf 12685058197) (lf 139103322218715) (lf 3162395)) (node (lf 118207768879239) (lf 811075) (lf 129757942939812) (lf 3293515)) (node (lf 10773132750418740527108) (lf 14027432077) (lf 69826572574799) (lf 3449251))) (node (node (node (lf 1409359877) (lf 126455112319016) (lf 1409359877) (lf 1409359877)) (lf 12819226791) (lf 1540282755446259734) (lf 1139548160517701820)) (node (node (lf 82209907429028706310520840) (lf 14362329174) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 16644473000) (lf 1826911) (lf 3424553)) (node (lf 1269907) (lf 1630279) (lf 9076870068535266164902) (lf 3440987)) (node (lf 6912532487) (lf 16040730831) (lf 62129856716849) (lf 10201726992))) (node (node (node (lf 1105927) (lf 131953475846196) (lf 1105927) (lf 1105927)) (lf 62125695639569) (lf 119311441764505) (lf 141303889133792)) (node (node (lf 12013707411) (lf 2031723) (lf 12013707411) (lf 12013707411)) (lf 68723570860085) (lf 14967038159) (lf 3522869)) (node (lf 14966546583) (lf 1035941177349128326) (lf 16175145129) (lf 3342691)) (node (lf 10920940892388331929636) (lf 44535388905489) (lf 1007699) (lf 12080840756))) (node (node (node (lf 7305658333200028598407) (lf 1597547) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 417811) (lf 16846135515) (lf 3547567)) (node (lf 10268876933) (lf 1040447) (lf 8302034753247350751392) (lf 3178821)) (node (lf 10805780625) (lf 1794253) (lf 13429734148749316948012) (lf 3244399)) (node (lf 1925293) (lf 1728595) (lf 1126035161941164210) (lf 12080021539)))) (node (node (node (node (lf 9518817198302440767492) (lf 2031779) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433647) (lf 117112149942421) (lf 1711436586065690716)) (node (node (lf 13758734477) (lf 126458065109076) (lf 13758734477) (lf 13758734477)) (lf 3422871575) (lf 16980353243) (lf 3244321)) (node (lf 10805780631) (lf 1859779) (lf 61029808136231) (lf 3391829)) (node (lf 11342749829) (lf 15906611405) (lf 69826438094895) (lf 3391869))) (node (node (node (lf 4630683653) (lf 16644374568) (lf 4630683653) (lf 4630683653)) (lf 16040583343) (lf 122610110881991) (lf 1720444884832075870)) (node (node (lf 6493974569610265067656) (lf 131956428636256) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8254890043) (lf 69825498701911) (lf 3162411)) (node (lf 12684894363) (lf 47833655336967) (lf 62129454243881) (lf 3211615)) (node (lf 127004935774343) (lf 13893165199) (lf 111225344864161882050265136) (lf 9664266256))) (node (node (node (lf 1543626759) (lf 589891) (lf 1543626759) (lf 1543626759)) (lf 132503030849705) (lf 136904298930389) (lf 3219847)) (node (node (lf 14161240211) (lf 1032299) (lf 14161240211) (lf 14161240211)) (lf 68723570810925) (lf 53332690051105) (lf 3473719)) (node (lf 999903581619568782) (lf 57729259986953) (lf 893035) (lf 3457383)) (node (lf 11342766245) (lf 53331750363153) (lf 679987) (lf 14228324436))) (node (node (node (lf 40134926016521) (lf 2031811) (lf 40134926016521) (lf 40134926016521)) (lf 837768498751226002) (lf 14698569883) (lf 3326217)) (node (lf 117110136316053) (lf 12819316910) (lf 9445746396616225063072) (lf 3293511)) (node (lf 303139) (lf 1794243) (lf 16175177901) (lf 3408241)) (node (lf 1053944579064430754) (lf 6107619411) (lf 17249018103) (lf 1597603)))) (node (node (node (node (lf 1597573) (lf 1335422) (lf 1597573) (lf 1597573)) (lf 4228243495) (lf 972894631594852500) (lf 1711436585126035516)) (node (node (lf 11745239183) (lf 138552693194836) (lf 11745239183) (lf 11745239183)) (lf 170427658059798) (lf 139103322218701) (lf 3309861)) (node (lf 119307280490633) (lf 46734143692805) (lf 13208364209916567142438) (lf 3539285)) (node (lf 1368103) (lf 6375989319) (lf 132507192058063) (lf 3539325))) (node (node (node (lf 11074084997) (lf 13087703092) (lf 11074084997) (lf 11074084997)) (lf 62125695688745) (lf 9076798002144061571270) (lf 14093884496544365527102)) (node (node (lf 7674638256168252850312) (lf 15435915366) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819325083) (lf 12913153249393756520526) (lf 3309867)) (node (lf 12684894357) (lf 56630687883271) (lf 1621357445551800360) (lf 3408225)) (node (lf 1384489) (lf 8781650092566125265038) (lf 141303419363537) (lf 126453501706256))) (node (node (node (lf 10134560903) (lf 14362001475) (lf 10134560903) (lf 10134560903)) (lf 132503030833297) (lf 1117015867454570708) (lf 3293443)) (node (node (lf 46732801122309) (lf 16107159664) (lf 46732801122309) (lf 46732801122309)) (lf 12685058221) (lf 1585320401457250336) (lf 3350935)) (node (lf 6509830161) (lf 99135754491495030974873608) (lf 1941739) (lf 3228009)) (node (lf 15637749897) (lf 123709085573265) (lf 2023635) (lf 1245291))) (node (node (node (lf 92919001325703) (lf 1597566) (lf 92919001325703) (lf 92919001325703)) (lf 11363464594523139899412) (lf 68725987057755) (lf 3391763)) (node (lf 1237015) (lf 175926021685296) (lf 15906709701) (lf 3424585)) (node (lf 1351843) (lf 6241787981) (lf 16980484269) (lf 3506545)) (node (lf 4094009381) (lf 14295916691) (lf 2056315) (lf 14228414548)))) (node (node (node (node (lf 1335443) (lf 11274879016) (lf 1335443) (lf 1335443)) (lf 11879702695) (lf 52232641372183) (lf 141304224653501)) (node (node (lf 13892706439) (lf 15772336214) (lf 13892706439) (lf 13892706439)) (lf 16711590057) (lf 14832804045) (lf 3309863)) (node (lf 7969714099905612644488) (lf 117111747289221) (lf 9076870068535266394310) (lf 3473751)) (node (lf 6912548903) (lf 7449731087) (lf 1080995317913600174) (lf 3441023))) (node (node (node (lf 11074183301) (lf 123157382692916) (lf 11074183301) (lf 11074183301)) (lf 62125695672361) (lf 9076798002144061472918) (lf 141303956250849)) (node (node (lf 1812127763) (lf 138553901154406) (lf 1812127763) (lf 1812127763)) (lf 9224227824150620029082) (lf 123710025162959) (lf 3391797)) (node (lf 990879889287708812) (lf 118211393151111) (lf 136905372803303) (lf 3514795)) (node (lf 57727649128487) (lf 62128917192783) (lf 8892402629997261095088) (lf 9664708624))) (node (node (node (lf 13355835527) (lf 15435874371) (lf 13355835527) (lf 13355835527)) (lf 434227) (lf 6376087635) (lf 3416479)) (node (lf 117108257235091) (lf 1564735) (lf 141302345490593) (lf 3473729)) (node (lf 1843361) (lf 647245) (lf 1941613) (lf 3244397)) (node (lf 10994736881380318609442) (lf 132505178579089) (lf 2056371) (lf 16912679036))) (node (node (node (lf 92919001391241) (lf 15435874376) (lf 92919001391241) (lf 92919001391241)) (lf 1387141674136010772) (lf 68725987057741) (lf 3211543)) (node (lf 10268893331) (lf 1597507) (lf 129757943185604) (lf 3162443)) (node (lf 1351717) (lf 7315628109) (lf 1957999) (lf 3424627)) (node (lf 12685025453) (lf 1744981) (lf 8523833435) (lf 15033720928))))) (node (node (node (node (node (lf 155653) (lf 16107044899) (lf 155653) (lf 155653)) (lf 15906349229) (lf 1531270608053633044) (lf 1135045110511911098)) (node (node (lf 13758505101) (lf 1032264) (lf 13758505101) (lf 13758505101)) (lf 12148056213) (lf 15101305051) (lf 3293467)) (node (lf 14429642899) (lf 1614019) (lf 1892455) (lf 3342667)) (node (lf 95119098552453) (lf 14832738501) (lf 69826572574767) (lf 3187075))) (node (node (node (lf 2483101701) (lf 11275165736) (lf 2483101701) (lf 2483101701)) (lf 11745419407) (lf 12617996332616565440534) (lf 1153060608667254972)) (node (node (lf 82209907429036952849072136) (lf 126458870415456) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 16644472984) (lf 53332690034775) (lf 3457321)) (node (lf 1532059) (lf 47834058006599) (lf 9076870067985174806694) (lf 3490139)) (node (lf 88859811084653856798556166) (lf 14027448463) (lf 62129722499121) (lf 92368640737296))) (node (node (node (lf 1543577607) (lf 16644472884) (lf 1543577607) (lf 1543577607)) (lf 7583703057) (lf 136904298930391) (lf 3162371)) (node (node (lf 10403111059) (lf 2031851) (lf 10403111059) (lf 10403111059)) (lf 4094074925) (lf 1008928926708973774) (lf 3359031)) (node (lf 855771900466610318) (lf 44535120453701) (lf 16712016041) (lf 3359079)) (node (lf 10920940888539839889416) (lf 62128917192781) (lf 1007667) (lf 1245251))) (node (node (node (lf 1122313) (lf 16107044931) (lf 1122313) (lf 1122313)) (lf 12550840499) (lf 14832853147) (lf 3383707)) (node (lf 12147957909) (lf 8523341871) (lf 9445746397716005191840) (lf 3227973)) (node (lf 15100813465) (lf 1695939) (lf 13429788191944845393964) (lf 3285391)) (node (lf 1433763) (lf 5839167571) (lf 16712130791) (lf 12080930868)))) (node (node (node (node (lf 1106053) (lf 16912449571) (lf 1106053) (lf 1106053)) (lf 3288719399) (lf 121510599237829) (lf 1711436586065690684)) (node (node (lf 918828891648401540) (lf 15772319828) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228177943) (lf 123709890928845) (lf 3326241)) (node (lf 10268893321) (lf 1613893) (lf 13208364209916567371846) (lf 3424597)) (node (lf 12148121765) (lf 15906480269) (lf 110620845065368920025317422) (lf 3416479))) (node (node (node (lf 4630814725) (lf 138549740404776) (lf 4630814725) (lf 4630814725)) (lf 16040452239) (lf 119311441649815) (lf 1720444884832075838)) (node (node (lf 7674566190327676371080) (lf 16644833376) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 94905178124558541550665754) (lf 69825498701903) (lf 3195179)) (node (lf 12684845205) (lf 56629748359175) (lf 57731273269289) (lf 3244383)) (node (lf 127005338427527) (lf 16040845519) (lf 13577312605488242360368) (lf 116557896908816))) (node (node (node (lf 2617434119) (lf 1597512) (lf 2617434119) (lf 2617434119)) (lf 132503030849681) (lf 123709622493337) (lf 3227907)) (node (node (lf 7748434236364146507923) (lf 1925246) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685107381) (lf 1585320401457348688) (lf 3506487)) (node (lf 999903581619536014) (lf 44535120437257) (lf 909419) (lf 3506535)) (node (lf 11879653543) (lf 62127843385361) (lf 1666398938913718322) (lf 14362542166))) (node (node (node (lf 9740061023700435124228) (lf 16912449603) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1482805) (lf 9224371956933029675162) (lf 3178765)) (node (lf 12147925125) (lf 4228358193) (lf 1859683) (lf 3342663)) (node (lf 319523) (lf 1053962173398220994) (lf 139104396091597) (lf 3441009)) (node (lf 1417261) (lf 5839151123) (lf 17249018089) (lf 589859)))) (node (node (node (node (lf 1204359) (lf 98967321215016) (lf 1204359) (lf 1204359)) (lf 7449468967) (lf 990909030104334484) (lf 141304224768221)) (node (node (lf 13892722831) (lf 14228111444) (lf 13892722831) (lf 13892722831)) (lf 170428463366166) (lf 15101305037) (lf 3326245)) (node (lf 10805780617) (lf 11953832472922519257092) (lf 128108608413863) (lf 3359063)) (node (lf 3154452519) (lf 7449731143) (lf 132507192058031) (lf 3359103))) (node (node (node (lf 13221568645) (lf 12080185396) (lf 13221568645) (lf 13221568645)) (lf 3288719377) (lf 8191327264458147414166) (lf 141304224751857)) (node (node (lf 7674638256168252833928) (lf 15772467302) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16845889723) (lf 12913288357932669026382) (lf 3326251)) (node (lf 14832607393) (lf 98531217785703672605851654) (lf 16175145191) (lf 3440993)) (node (lf 26940786663461) (lf 1712209) (lf 141303419314353) (lf 131951059927056))) (node (node (node (lf 11208302727) (lf 14362894422) (lf 11208302727) (lf 11208302727)) (lf 132503030800529) (lf 1008925627905638552) (lf 3318163)) (node (node (lf 1243022085866012676) (lf 16913465468) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 16980091061) (lf 1585320401323032608) (lf 3375425)) (node (lf 158336117121040) (lf 12101532526851584983048) (lf 1958123) (lf 3309929)) (node (lf 8560081976655523119240) (lf 132505178595473) (lf 2023603) (lf 1925272))) (node (node (node (lf 84122371432581) (lf 14227767368) (lf 84122371432581) (lf 84122371432581)) (lf 1387141674136125476) (lf 68725718605909) (lf 3178773)) (node (lf 5838659603) (lf 175926021685280) (lf 15906709669) (lf 3457353)) (node (lf 1368227) (lf 7315529805) (lf 15906480301) (lf 3539313)) (node (lf 7315234853) (lf 14698602707) (lf 8523849851) (lf 14362001443)))) (node (node (node (node (lf 1597587) (lf 116559507521576) (lf 1597587) (lf 1597587)) (lf 12819243183) (lf 1540282755446358086) (lf 1153060609606910172)) (node (node (lf 13892968591) (lf 131955757547606) (lf 13892968591) (lf 13892968591)) (lf 16711590041) (lf 16980353237) (lf 3326247)) (node (lf 155035032051730) (lf 13758931077) (lf 9076870068535266394278) (lf 3490135)) (node (lf 56627600613383) (lf 100949364644900102929432590) (lf 1076488969238724782) (lf 3473791))) (node (node (node (lf 13221666949) (lf 126455917625396) (lf 13221666949) (lf 13221666949)) (lf 7583703085) (lf 9076798001593970114710) (lf 141304157634800)) (node (node (lf 82814444134824463330082835) (lf 15436071014) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1548349) (lf 15101321431) (lf 3424565)) (node (lf 990895282853200020) (lf 127007486173319) (lf 132506789404841) (lf 3539297)) (node (lf 57727649128485) (lf 53331750412305) (lf 9445818464106941382832) (lf 1245219))) (node (node (node (lf 11208417415) (lf 15436636262) (lf 11208417415) (lf 11208417415)) (lf 3959857203) (lf 104576584825608357357961242) (lf 3449251)) (node (lf 12147925139) (lf 516155) (lf 123709890961617) (lf 3506497)) (node (lf 10805780625) (lf 12175328519692063703106) (lf 68727060930637) (lf 3309933)) (node (lf 1433773) (lf 132506252353681) (lf 1859795) (lf 1245310))) (node (node (node (lf 756683911430455428) (lf 876616) (lf 756683911430455428) (lf 756683911430455428)) (lf 12685058227) (lf 68725718556749) (lf 3277079)) (node (lf 118207768879251) (lf 565315) (lf 129757943185572) (lf 3195211)) (node (lf 29140078370853) (lf 14027432133) (lf 69826572574823) (lf 3506547)) (node (lf 12684992677) (lf 51132995624981) (lf 8523833403) (lf 15435874339))))) (node (node (node (node (node (lf 548871) (lf 16107462768) (lf 548871) (lf 548871)) (lf 15906218125) (lf 1531274456545656852) (lf 2072701)) (node (node (lf 11610988677) (lf 117661971955796) (lf 11610988677) (lf 11610988677)) (lf 846776247694688404) (lf 139103053766869) (lf 3326235)) (node (lf 14429642887) (lf 1630403) (lf 57731273252903) (lf 3359055)) (node (lf 11611218085) (lf 15906480325) (lf 69826438291535) (lf 3219847))) (node (node (node (lf 4630585349) (lf 15771959336) (lf 4630585349) (lf 4630585349)) (lf 16040452263) (lf 119311441748167) (lf 69827243663455)) (node (node (lf 82209907429036952849055752) (lf 15033262176) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16644374680) (lf 69825498701915) (lf 3506473)) (node (lf 1794203) (lf 56630151028807) (lf 1908841) (lf 3178845)) (node (lf 96218610196615) (lf 14966972615) (lf 13577312605488510992464) (lf 98965710602256))) (node (node (node (lf 2617319431) (lf 138550545711156) (lf 2617319431) (lf 2617319431)) (lf 91882494582086001678942224) (lf 123709622509721) (lf 3187075)) (node (node (lf 12013723795) (lf 16912449643) (lf 12013723795) (lf 12013723795)) (lf 8389107765) (lf 1843297) (lf 3408183)) (node (lf 999887088542466190) (lf 40136939708425) (lf 136905372803241) (lf 3408231)) (node (lf 10920940892388331929608) (lf 62127843418129) (lf 811091) (lf 1597592))) (node (node (node (lf 40134925950983) (lf 16107724912) (lf 40134925950983) (lf 40134925950983)) (lf 12148170899) (lf 16846151899) (lf 3178761)) (node (lf 14295441557) (lf 8523341883) (lf 9445746397716005126304) (lf 3260741)) (node (lf 15100813457) (lf 1794255) (lf 16980517101) (lf 3342703)) (node (lf 1532079) (lf 6107603027) (lf 16712130775) (lf 548899)))) (node (node (node (node (lf 1204357) (lf 16912769148) (lf 1204357) (lf 1204357)) (lf 4228259887) (lf 990910679573217476) (lf 1711436586065559612)) (node (node (lf 1216014783430647814) (lf 131955623329876) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 170428463464486) (lf 139103322218709) (lf 3178789)) (node (lf 14563877015) (lf 46734412161093) (lf 13208364209916567371814) (lf 3473749)) (node (lf 12148056197) (lf 1695823) (lf 110621361578709332567638062) (lf 3441021))) (node (node (node (lf 9463472261) (lf 11275321384) (lf 9463472261) (lf 9463472261)) (lf 1450033) (lf 122609976631495) (lf 1720444884831944766)) (node (node (lf 7674638247921714299016) (lf 138553498501216) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12819341499) (lf 69825364451415) (lf 3244331)) (node (lf 12684845197) (lf 56630687948871) (lf 62129453998121) (lf 3318163)) (node (lf 783718705347707014) (lf 14966972559) (lf 13577312604388730732592) (lf 117657408552976))) (node (node (node (lf 4764917767) (lf 14227767363) (lf 4764917767) (lf 4764917767)) (lf 97318390276241) (lf 136903762026649) (lf 3252619)) (node (node (lf 1220629) (lf 16644964464) (lf 1220629) (lf 1220629)) (lf 139100906021045) (lf 1585320401457348640) (lf 3522871)) (node (lf 999903581216882830) (lf 12101532530700077023300) (lf 876643) (lf 3539303)) (node (lf 11342766217) (lf 62128917192721) (lf 2056439) (lf 15033630816))) (node (node (node (lf 84122371432583) (lf 16913031292) (lf 84122371432583) (lf 84122371432583)) (lf 33538661834773) (lf 1810525) (lf 3211535)) (node (lf 14295408773) (lf 4228358177) (lf 13060772241828601151522) (lf 3375433)) (node (lf 417827) (lf 1679437) (lf 139104396091565) (lf 3457393)) (node (lf 3288703013) (lf 14430150867) (lf 17249018073) (lf 1335368)))) (node (node (node (node (lf 1335431) (lf 11274838056) (lf 1335431) (lf 1335431)) (lf 4228243471) (lf 990910679573102740) (lf 139105067049149)) (node (node (lf 113811198713999) (lf 123159664394326) (lf 113811198713999) (lf 113811198713999)) (lf 1396149972701069334) (lf 16980386013) (lf 3211559)) (node (lf 14563942553) (lf 11953868503918561476612) (lf 127008828350631) (lf 3408215)) (node (lf 56628003282983) (lf 5302181903) (lf 132507191861423) (lf 3383707))) (node (node (node (lf 11074117765) (lf 116560312827956) (lf 11074117765) (lf 11074117765)) (lf 7583703087) (lf 9076798002144061571222) (lf 141304224751841)) (node (node (lf 1543675923) (lf 131956831289446) (lf 1543675923) (lf 1543675923)) (lf 12550824091) (lf 123710025195735) (lf 3178801)) (node (lf 14832607373) (lf 98531217821735768159698950) (lf 16712016103) (lf 3473761)) (node (lf 22542605918217) (lf 53331750412361) (lf 9445818464107210014928) (lf 16644177936))) (node (node (node (lf 13355786375) (lf 15033172035) (lf 13355786375) (lf 13355786375)) (lf 1080961229026328744) (lf 1794139) (lf 3326211)) (node (node (lf 1243039678052057092) (lf 2031742) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 16980091053) (lf 141302345490653) (lf 3408193)) (node (lf 1319065) (lf 12101532530700077023240) (lf 1925347) (lf 3342697)) (node (lf 385069) (lf 132506252353741) (lf 2056419) (lf 16107372656))) (node (node (node (lf 92918464454789) (lf 14362001480) (lf 92918464454789) (lf 92918464454789)) (lf 1387141674136125460) (lf 53332555767885) (lf 3227925)) (node (lf 5838659591) (lf 175926021586976) (lf 15637979301) (lf 3490121)) (node (lf 1466531) (lf 6241755205) (lf 139104127393965) (lf 3359091)) (node (lf 7315365933) (lf 14430134419) (lf 8389615707) (lf 14362632278)))) (node (node (node (node (lf 873787397950718084) (lf 117659019165736) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879702671) (lf 1540282755446358038) (lf 1153060609606910140)) (node (node (lf 927837190414786694) (lf 16644751446) (lf 927837190414786694) (lf 927837190414786694)) (lf 16711491737) (lf 16980353229) (lf 3375401)) (node (lf 155037179535378) (lf 14295801989) (lf 8781695141208057757862) (lf 3539287)) (node (lf 3154436103) (lf 14027448519) (lf 1974385) (lf 3506559))) (node (node (node (lf 13221798021) (lf 12080472116) (lf 13221798021) (lf 13221798021)) (lf 3288670225) (lf 123709622509781) (lf 141304157634784)) (node (node (lf 10134659219) (lf 16107044971) (lf 10134659219) (lf 10134659219)) (lf 4094124085) (lf 15101321423) (lf 3473717)) (node (lf 990895282853200012) (lf 127008023044231) (lf 136904835915945) (lf 3195235)) (node (lf 57727649128457) (lf 53331750395977) (lf 9445818463007429755056) (lf 1335448))) (node (node (node (lf 13355901063) (lf 876611) (lf 13355901063) (lf 13355901063)) (lf 3557187603) (lf 14967087323) (lf 3482023)) (node (lf 14295408787) (lf 8523341883) (lf 141302345441489) (lf 3522881)) (node (lf 15100813465) (lf 1695949) (lf 68727060930605) (lf 3342701)) (node (lf 1417379) (lf 1080987069898670284) (lf 1859763) (lf 11274616867))) (node (node (node (lf 1207006484530044932) (lf 16107044936) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 12148170917) (lf 12839492374438441861196) (lf 3293463)) (node (lf 10268893319) (lf 581699) (lf 127558517031076) (lf 3244363)) (node (lf 29139809902597) (lf 14832771277) (lf 62129856897103) (lf 3539315)) (node (lf 11611185293) (lf 51132995510293) (lf 16980599003) (lf 15436374118))))) (node (node (node (node (node (lf 548883) (lf 2031651) (lf 548883) (lf 548883)) (lf 8707709976289488437388) (lf 121510599237843) (lf 68726792364093)) (node (node (lf 13758472325) (lf 123159530176596) (lf 13758472325) (lf 13758472325)) (lf 4228276247) (lf 14832853205) (lf 3211553)) (node (lf 10268893333) (lf 1728707) (lf 61029808365607) (lf 3375445)) (node (lf 12148088997) (lf 13758931085) (lf 69826438291503) (lf 3375485))) (node (node (node (lf 2483200005) (lf 131952670539816) (lf 2483200005) (lf 2483200005)) (lf 12819226767) (lf 119311441748119) (lf 69826438225983)) (node (node (lf 114908697043081) (lf 15772418144) (lf 114908697043081) (lf 114908697043081)) (lf 4228358203) (lf 53332690001999) (lf 3522857)) (node (lf 14698373275) (lf 56630687899719) (lf 62129454243913) (lf 3277149)) (node (lf 127005338443943) (lf 16040714439) (lf 13577312605488510992432) (lf 9664225296))) (node (node (node (lf 4764803079) (lf 12080627764) (lf 4764803079) (lf 4764803079)) (lf 97318524493969) (lf 136903762043033) (lf 3195139)) (node (node (lf 12013756563) (lf 16913358972) (lf 12013756563) (lf 12013756563)) (lf 8389107757) (lf 53332690051153) (lf 3424567)) (node (lf 999903581619568790) (lf 44535120453641) (lf 1117024664621465768) (lf 3424615)) (node (lf 10920940892388331913224) (lf 62128917192777) (lf 811059) (lf 1245256))) (node (node (node (lf 40134925950981) (lf 2031683) (lf 40134925950981) (lf 40134925950981)) (lf 12550824083) (lf 14967070875) (lf 3211529)) (node (lf 117108257235077) (lf 8523341871) (lf 9445746397715736690848) (lf 3342661)) (node (lf 123705863905425) (lf 1925327) (lf 16175177933) (lf 3375473)) (node (lf 1925295) (lf 5704933395) (lf 16577781975) (lf 1335363)))) (node (node (node (node (lf 1335429) (lf 1032227) (lf 1335429) (lf 1335429)) (lf 7449485359) (lf 990910679573217428) (lf 14020088513050138345532)) (node (node (lf 9731956871) (lf 16644735060) (lf 9731956871) (lf 9731956871)) (lf 170428463464470) (lf 15101305045) (lf 3227941)) (node (lf 10268876937) (lf 42336097181701) (lf 13208337187768711561254) (lf 3490133)) (node (lf 6641602578041397330052) (lf 6376005711) (lf 110621361574202983892762670) (lf 3506557))) (node (node (node (lf 10000343173) (lf 12080144436) (lf 10000343173) (lf 10000343173)) (lf 3288719401) (lf 122609976533143) (lf 1720444884026638398)) (node (node (lf 7674638256168252850316) (lf 15033417824) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12685107355) (lf 69825364418639) (lf 3260715)) (node (lf 14832607387) (lf 56630151012359) (lf 1621357445551800392) (lf 3375457)) (node (lf 1035923583082487970) (lf 16040714383) (lf 141303419363565) (lf 123154966773776))) (node (node (node (lf 4765048839) (lf 14228676692) (lf 4765048839) (lf 4765048839)) (lf 132503030833321) (lf 136904298930329) (lf 3260675)) (node (node (lf 46732801122323) (lf 138554572243056) (lf 46732801122323) (lf 46732801122323)) (lf 16980091067) (lf 12986944728738600452128) (lf 3391803)) (node (lf 1318945) (lf 12101424440460528091144) (lf 1007723) (lf 3211625)) (node (lf 11342749833) (lf 132506252353743) (lf 2023651) (lf 15436284006))) (node (node (node (lf 92918464454791) (lf 1032259) (lf 92918464454791) (lf 92918464454791)) (lf 33538661720085) (lf 53332555817045) (lf 3490065)) (node (lf 14295670933) (lf 4094042145) (lf 1892579) (lf 3408201)) (node (lf 811043) (lf 5436448837) (lf 16980484301) (lf 3482023)) (node (lf 7315267629) (lf 14698586323) (lf 1153058410315186392) (lf 14227767331)))) (node (node (node (node (lf 1597575) (lf 13087604776) (lf 1597575) (lf 1597575)) (lf 7449600047) (lf 1761367) (lf 141304224653533)) (node (node (lf 11745222791) (lf 126458199326806) (lf 11745222791) (lf 11745222791)) (lf 12148088985) (lf 139103053717709) (lf 3227943)) (node (lf 14563877001) (lf 14295867589) (lf 131407143297191) (lf 3424599)) (node (lf 2751782919) (lf 7449862223) (lf 131407143362735) (lf 3408255))) (node (node (node (lf 13221601413) (lf 117659824472116) (lf 13221601413) (lf 13221601413)) (lf 3288703017) (lf 9076770979996205891734) (lf 141304224686305)) (node (node (lf 1812111379) (lf 16644882534) (lf 1812111379) (lf 1812111379)) (lf 16845856923) (lf 15101321435) (lf 3375413)) (node (lf 846764701211852940) (lf 127008023109831) (lf 15638257833) (lf 3490145)) (node (lf 57727112241189) (lf 62127843434569) (lf 9445818464107210014896) (lf 138548129792016))) (node (node (node (lf 11208351879) (lf 15033983072) (lf 11208351879) (lf 11208351879)) (lf 1466419) (lf 6376104027) (lf 3350935)) (node (node (lf 10268876947) (lf 16912466044) (lf 10268876947) (lf 10268876947)) (lf 1135011022429913260) (lf 123710025179345) (lf 3440961)) (node (lf 1319057) (lf 12101532530700077006856) (lf 2056427) (lf 3178861)) (node (lf 483373) (lf 123709085556881) (lf 2056403) (lf 2031768))) (node (node (node (lf 92919001325701) (lf 15033172040) (lf 92919001325701) (lf 92919001325701)) (lf 1387137825643986964) (lf 68725987057749) (lf 3293461)) (node (lf 1252047976952643590) (lf 175925887369248) (lf 15906414757) (lf 3539273)) (node (lf 1859747) (lf 7315497029) (lf 9298240007368015970476) (lf 3391859)) (node (lf 11879686309) (lf 8043744303020015894674) (lf 8389615675) (lf 15033172003)))) (node (node (node (node (lf 1089541) (lf 123156577386536) (lf 1089541) (lf 1089541)) (lf 16040468655) (lf 1540278906820018198) (lf 1153060609606779068)) (node (node (lf 26940249612297) (lf 138552827412566) (lf 26940249612297) (lf 26940249612297)) (lf 12080971928) (lf 9298167940976811344076) (lf 3408169)) (node (lf 155037179789339) (lf 954875284410613892) (lf 9076843046387410583718) (lf 3391835)) (node (lf 6912598055) (lf 14966989007) (lf 62129856946225) (lf 3539327))) (node (node (node (lf 7231862348606289805445) (lf 15772057652) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7583703081) (lf 136903762043093) (lf 141304157569248)) (node (node (lf 10403094675) (lf 16108052592) (lf 10403094675) (lf 10403094675)) (lf 8389107771) (lf 14967070935) (lf 3506485)) (node (lf 990895282853150860) (lf 963883583311200390) (lf 16712081641) (lf 3228003)) (node (lf 10920688686960707141640) (lf 62127843418185) (lf 1007715) (lf 11275534376))) (node (node (node (lf 13356032135) (lf 1925187) (lf 13356032135) (lf 13356032135)) (lf 483379) (lf 14832853203) (lf 3514795)) (node (lf 117110136283283) (lf 516143) (lf 9445746397716005191888) (lf 3547567)) (node (lf 15100813457) (lf 1679555) (lf 62129722466349) (lf 3211631)) (node (lf 1532077) (lf 1080978823360118928) (lf 1728691) (lf 11275624488))) (node (node (node (lf 9731940485) (lf 2031688) (lf 9731940485) (lf 9731940485)) (lf 12685058213) (lf 123709890978005) (lf 3326231)) (node (lf 14429659287) (lf 680003) (lf 129757540286628) (lf 3260747)) (node (lf 10773096719422698307588) (lf 15906513101) (lf 62129856897071) (lf 3252619)) (node (lf 15906218149) (lf 1531274456545771588) (lf 16980598971) (lf 1335403))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x106a46cc3270835 0x188246dc32d094e 0x1cc00e48dd8936 0x1e0439948df80da) (w 0x238e2f9862c91c3 0x4da472c3e30839 0xffa473c1fb03fa 0x18b2474c6090b82)) (q (w 0xe1c04548eb8b82 0x23be3ca871291db 0x171c14848f18dda 0x197c3a486cb0a1e) (w 0x108438c871b0cba 0x23ce193852b0332 0x1e2247ac7950d85 0x23e639888f78f16))) (q (q (w 0x64c14648fb8c12 0x1ab40bf81d905ce 0x192c322864d0d1a 0x18aa47ec0090c86) (w 0x159430d48ff8af6 0x18b42e1828e9203 0x197c3cc86cb1207 0x241638b871b0cb6)) (q (w 0x241e25e84b706d5 0x72484c5c90839 0x1034207803b01ba 0x24362eb840e9217) (w 0xf8c200490f8c36 0x10d42f383409223 0x1e543c949138866 0x4da48bc787122b)))) (q (q (q (w 0x7248cc12101b6 0x10e248dc0f901fa 0x1da2219c4330ba2 0x173430d443991ee) (w 0x21fc2268872923b 0x113c43b491f8f8e 0x1f1c491c87f1243 0x249e074840e924b)) (q (w 0x1c4c494c7950e0d 0x24b63c586d49257 0x1cba497c7850df5 0x24ce3c989318f2a) (w 0x1dd42e5493589a2 0xa6c41447758cc6 0x57408c4937852e 0x1d243b787189273))) (q (q (w 0x24f647a86b69277 0x1cc449fc78b0e11 0x24c649887129283 0x1ce439b49438836) (w 0x13444a2c6db0e6f 0x252649686b8928f 0x10d24a5c7810e15 0x1704314494d8976)) (q (w 0xa74421494f8836 0x18b24a8c9371026 0x1e54369495385c2 0x255e47a86d292ab) (w 0x50a4acc2f5051a 0x5540a2495b82aa 0x9c612c827092bb 0x1d0c4afc7950ecd))))) (q (q (q (q (w 0x258e2b2862292c3 0x1872329c6530cf9 0x1cb4380467d8bb2 0x25960ec835b0d62) (w 0xe561ca8399129d 0x1aca1ccc2bb0c3d 0x103a359c1d90cae 0x23ac20d494f87da)) (q (w 0x25a6169861e92cf 0x20d24b5c1550231 0x103a4b6c0e301ca 0x12641b5496f8936) (w 0x195c33f4971890e 0x25ce3c586b88cff 0x21a640488690039 0x25d624e856b0c45))) (q (q (w 0x25de38787390d7d 0x25ee201897984ee 0x111c43a497d84b2 0x1dbc386497f90fe) (w 0x260e4a084d29303 0x10124c2c9550f25 0x1ce438749839306 0x262623b87d8930f)) (q (w 0x1d0a4c5c4bb0865 0x17e4316498d8f2a 0x2646244836a931f 0x7624c9c5c90805) (w 0x257c3c946b18d62 0x11741c1836a92bf 0x265e4c288fe932b 0x21d24ccc8eb0839)))) (q (q (q (w 0x255c179499b866e 0x242e4b8890a933b 0x25c607380d90039 0x226c170823f12b1) (w 0x13ea4acc6331142 0x26860bc899f8ab2 0x1eb4058810b0295 0x10424d1c14f02a2)) (q (w 0x265420749a5863a 0x180a4b8c9710822 0x26560f381e508ca 0x237a4d3c9170c15) (w 0x23d43c348df8242 0xfb44b884349353 0x18344d4828c92e3 0x13e24d4c5f305c2))) (q (q (w 0xf744d5c37b06fe 0x1f2414d8834935b 0x9a430985e0935f 0x25c408380fb081e) (w 0x26842d6461387da 0x12844a949718382 0x3c42e189131343 0x1b0c3c98293051a)) (q (w 0xb8417a86d30cc6 0x26c6170828c9227 0x724d9c6d305e5 0xa324dac0e101ae) (w 0x1e224dbc2e1133a 0x26e6179892d925a 0x26ee35c878b0d3d 0x26f635087810dad)))))) (q (q (q (q (q (w 0xe94261c4670985 0x17824dfc14b0286 0x172413a46018c02 0x3c40a7814a9383) (w 0x26a43ed49c389a6 0x25c24e2c259058a 0x271e1e3823f0a5a 0x162c1ad892f0ebd)) (q (w 0x272e0bc81c09393 0xcfc485c3ed1215 0x273602f8173060a 0x197c3cc871b12cd) (w 0xa3436386cb0cb6 0x271a4b3c2e10952 0x196c32e86a10eda 0x27324e7c6d70db2))) (q (q (w 0x1e0438b49cd8fa6 0x106c4e9c79913a3 0x170c2e4895313ab 0x27324b3c4a912ce) (w 0x1f6c4b387cb066e 0x1bc24e6c1910642 0xd5439989d78f02 0x1a44edc4d113b3)) (q (w 0x6444b349dd82a2 0x1e0436349df8fb6 0x18b414689e18f32 0x279603487a093c7) (w 0x1ab44f3c77f0c95 0xc2c27c49e98012 0x15da4f6c55913d7 0x27be27c84fd03fe)))) (q (q (q (w 0x1a824f8c6030bc1 0x7043b589f38f02 0x13f42ac81790b5a 0x279c37e49f589f2) (w 0x132a4f3c35b0012 0x23ee2ad847911f6 0x27de32c87890c19 0x9ca4fcc8f90c19)) (q (w 0x277c3e549fb84b2 0x273619089cd087e 0x13e24efc4a90835 0x1e2c37749fd8ab2) (w 0x28061a689ff8e12 0x64419089670fb5 0x494244846a9407 0xdac1f985fd140b))) (q (q (w 0x1f2c19b87d3060a 0x27b42d64a039406 0x27b6296823f069a 0x281e185856f09f1) (w 0x197c3b586a512e1 0xd3437886f50cb6 0x13ea4b8c52d047e 0x1efc0e48a098ade)) (q (w 0x144c0c8832112e2 0x96414649718a2a 0x280c50389709417 0x1f541e385150a26) (w 0xb540f449718c66 0x283609f8a03859e 0xba24c8c49d1321 0x283e0a581450562))))) (q (q (q (q (w 0x1952508c8f50dd9 0x131431f46558cae 0xa644e287c08caf 0x1f243ec84770322) (w 0x5cc0d64a13939a 0x284c50bc05f142b 0x270c1494a1992e2 0x18aa4e1c6c50e62)) (q (w 0x1b1c32d87990b16 0x1b1e4f1828d0956 0xffc200831101a5 0x1d7c36385c904c2) (w 0x1aac32286490ce6 0x7d415f81d90d52 0x1c243c486090c1a 0x286e17085f308ee))) (q (q (w 0xef41da84a51391 0x1e5c4e188e30c56 0x27141708a1b0cb2 0x286410482230442) (w 0x140c2ce87db0be6 0x1f0c3e887bb0322 0x27343e487d908ee 0xbc09f49c592e2)) (q (w 0x2a4057801d06fa 0x1f043d080831232 0xaec162814f02a2 0x195a017c2f105ea) (w 0x1c6a32bc971138a 0x25c636589198e72 0x1b8418949c58836 0xd6c37c8a198c8a)))) (q (q (q (w 0x183417688e29437 0x1cbc3c38799099a 0x1c5c331865b143b 0x1f1a38bc41b0e26) (w 0xf8c38b46578cae 0x6b238bc4770be6 0xecc2ac85b90432 0x1cbc3c384cb0c12)) (q (w 0x17cc4d04a1f82e6 0x284c50f86630f26 0x1f6c3ec85f308ee 0x145c289805f0c66) (w 0x195c25089cd0f92 0x284e1708a0a9343 0x27b43df82990f82 0x1b0c378876d0fb6))) (q (q (w 0x1cd4331865b0cba 0xf1c265872f0e66 0x145428981910642 0x26843ea86570942) (w 0x3ac09f465d8f8e 0xdac0908083003a 0x1e840a784bf0286 0x14b411f89dd1226)) (q (w 0x6b43df82230442 0xc143e082d30532 0x17c0c881730642 0x10a41d284a10fa6) (w 0x1f1c1e3842d085e 0x12fc041836a8e67 0x5444d687a10166 0x198c39784d1029e))))))) (q (q (q (q (q (q (w 0x282c0e581cd0d86 0x131418282e1053e 0x1f4c28a85130322 0x1f1c1e383a50942) (w 0x1f54399826b0faa 0x1f643ed846d1342 0x1f2432b865d08ee 0x195c1d2833f139a)) (q (w 0x17820e6c05f060a 0x15d40f446578bfa 0x187c2fe85ff06d6 0x19764c88a030c46) (w 0x13142f184530bdd 0x273420b81cd0a26 0xf4017831e8e67 0x8fc4fe899f139e))) (q (q (w 0x1f1c2ac85b70faa 0xecc2dd87d4805f 0x1a7c3b489c3138e 0xbc30487890cb2) (w 0x1f1c3e484770be6 0x118c0a6402f85c2 0x17f42f0827b0c3e 0x1d7c11f86c684f7)) (q (w 0x1bec0a7864905ea 0x198c1ad86d30296 0x278c36184a50956 0xb843e187d1051a) (w 0x1d7c11f858a8d8f 0x1bec0a7864905ea 0x1294255835b0296 0x1e4c36a862d0c56)))) (q (q (q (w 0x1c1c38486630cb2 0x281c36385c907fe 0x1f4c13d836b06da 0x9ee17087c30fa2) (w 0xffc324c30b09f9 0x1b0c13e86630e0e 0x170c2f8828d0bc2 0x9ee170827b0b82)) (q (w 0x188c2fe856f06d5 0x9ec23682d312d2 0xbc3ec87d3060a 0x82411182210432) (w 0x1f0414c87bf035a 0x6440b98503060a 0x1f2428a851700be 0x10ac2128337139a))) (q (q (w 0x1ccc3e585ef0852 0xbe0e685130bc6 0x1f4c162865d0fb1 0x1f6423b89a884f7) (w 0xa7c0d3827b0cba 0x9ac3e9819102e6 0x17cc306427b84b2 0xcdc182827a884b)) (q (w 0xbc0e687330f96 0xbe4e687c90fb6 0x18320e6c8f909a5 0x2514179427b8f0e) (w 0x133232ec4cd0853 0xc1419f46639286 0x1cce1f1841a8d8f 0xbca3afc9b90c19))))) (q (q (q (q (w 0x244e13a88f99292 0x13324a1c9f90999 0x10fc2f749919262 0x26861d2833e933f) (w 0x270e10c81cb0359 0xa424e3c2c5136d 0x157430549cd92e2 0x1bd639c86f4939f)) (q (w 0x7141aa89dd8d4a 0x8fc29683c713db 0x281e2cf860a93fb 0x1824202894b0f19) (w 0x13ec27e85590616 0x18342e08400943f 0x196c32f878d0e1e 0x2232fc6bb0d7e))) (q (q (w 0x1002325c64d0c96 0x1e342e4865b0e16 0x193632f860d04ea 0x196e2ac81790a01) (w 0xf8c200892b13bd 0x1c2e18588e88d77 0x63a300c3f30c01 0xddc304470f807a)) (q (w 0x19143ab85609443 0x1a82511c35b0df2 0x198435346a191c2 0x1b3633086cc8d4f) (w 0x69c0f448e1851a 0xf1c2968354944b 0x4f6091813c944f 0x762360c6610d81)))) (q (q (q (w 0x5e432449e993d2 0x170c32f82748c93 0x28a61e3834c8cbf 0xa32356c6ad03b1) (w 0x1bf41ad4a2b8b8e 0xb4416581e88dfb 0xffc2e0860c85a3 0x19643848789145b)) (q (w 0x1db63b7876c8f13 0x18cc46847358e6a 0x17641424a2f91ae 0xf418f4a3192d2) (w 0x16b433087729467 0x27ac20146618dba 0x28d649e89b093d7 0x9a251bc76f0de5))) (q (q (w 0x27fc20140c7818e 0x26c42e189529473 0x196438484049477 0x28fe2b88620947b) (w 0x100a520c57109f5 0x291627e8a438616 0xffa523c5c30c59 0x190c0044a4988ea)) (q (w 0x1c2420046458c8a 0x1dbc35146598cb2 0x2450c86428d47 0x1c264e6841e8c87) (w 0x12a438b4a1984b2 0x292e092836a8e2f 0x293641b8967108d 0x2646254899113bd)))))) (q (q (q (q (q (w 0x277a4e1c1731385 0x25543894a4f87c6 0x16ec1ce833e92ab 0x11b42074a51860a) (w 0xf1c44d4a53819a 0x242e19b890a94ab 0x1d7a52bc31d09f9 0x282a3afc5f305c2)) (q (w 0x17c363499d933a 0x296e090813a94b3 0x1a0252ec3a9067d 0xb144ce46818f06) (w 0xcdc52a899a933b 0x108449884d09337 0x297e49889de94ab 0x20b2530c31d0829))) (q (q (w 0x32a531c81d0952 0x20c1ee4a658242 0x584533c0a90162 0x25164a284d294d3) (w 0x18c0348a690f49 0x20dc19b883313fa 0x88c420884712ce 0x270c42281ad0c66)) (q (w 0x64414d829d12a2 0x131402f832102e6 0x56c0584a6b805e 0x1a4537c7b914db) (w 0x2932538c9fd00c6 0x17bc2238a4d8536 0xc842f1819114d6 0xfda535c02f0a26)))) (q (q (q (w 0x1cc0554a738192 0x29de1fb85e094eb 0x1eb453cc06913f9 0x29ee40e897f1136) (w 0x15bc504870f09f1 0x63c18f84fc94fb 0x17f42f08269001a 0xdaa53fca7d06d6)) (q (w 0x29f653e8a7f07e6 0x29f253fc7950d39 0x76c0f281e70c26 0xcdc2f7829d035a) (w 0xc142f18173088e 0xbc28a851300be 0x2072309ca6b04d6 0x259c44d4a7d92ce))) (q (q (w 0x2a0e14e802e9503 0x11342f789a312b1 0x27d401b831e92b3 0x18c03487ad015a) (w 0x27f4296825912b2 0x8fc4b388751336 0xc1419085e31502 0xea41ce83a506ba)) (q (w 0x266e31985ba92b3 0x29f410c822112b2 0x5cc0c88a83035a 0x145c28a85130642) (w 0xcfc1ce8a6b005e 0x256602f83050c26 0x29c24fac3f112dd 0x2a0c0d6882d0432))))) (q (q (q (q (w 0x5cc0c88a2f1106 0xea41ce802f0642 0x29c602f8305067e 0x2c44688a790f71) (w 0x45408b882d1336 0x17bc14e89c31106 0xe741d4895914e2 0x178c0c88613067e)) (q (w 0x144c02f83050642 0x4ea309c02f0a2e 0x237c08c4959824a 0x237e3db80ff0286) (w 0x8f446f4a7182a2 0x5cc4da8a7105ea 0x227c170805f060a 0x1e54369832112ce))) (q (q (w 0x237e0c88a130d86 0x58417a823d0f6d 0x88c11088df029e 0x1b4c14e81ad1056) (w 0x227c36184470f2a 0x6444b382e11426 0x235c02f832102e6 0x184e5358613005e)) (q (w 0x9ca361c0cd0801 0x29cc2f048df91f2 0x51415880c70c06 0x52a47cc305137e) (w 0x88c11089b582aa 0x17c0b9829d035a 0x1784063895a94d7 0x884535842d132a)))) (q (q (q (w 0xa740d681e50446 0x9ac302805f02e6 0x256c4d08a6a92b7 0x14542f1805f060a) (w 0x23e24adc613005e 0xa740d648f982aa 0x27c613489f094d7 0x1e1c20a846d0c11)) (q (w 0x1c4c48d8795063a 0xc840b984a90842 0x1c4e07885f3060a 0x1c4c4d18259138d) (w 0xcfc1ce85b90ab2 0x17c4e183050322 0x88c110890b020e 0x113414e81ad0c7e))) (q (q (w 0x144c02f830502e6 0x181401784c50a2e 0x29da389c95b0c26 0x52413481250c06) (w 0x88c11080ff01f2 0xa7408481ad03ca 0x426135860502e6 0xade15b82b50bc1)) (q (w 0xc142f187130211 0x184c017851500be 0x10bc4d0410992b6 0xcfa217c05f060a) (w 0x10bc084836701fe 0xbc02f830512b6 0x26fc07887088213 0x17821b3c3211142)))))))) (q (q (q (q (q (q (q (w 0x52c063842d132a 0x10b60f280ff0286 0xf844f88365067d 0x10b44df836701f2) (w 0x17c18281730322 0x232c13584c50a2a 0x88411181e504b2 0x5cc14e81ad02aa)) (q (w 0x1814017805f0bc6 0x23e2084c1090c26 0x5cc0c8870901e2 0x232c13586050642) (w 0x96444988a107c6 0x10be49884ca86cf 0x1ca2389c0f11431 0x29d247cc35b125e))) (q (q (w 0xabc16b490b80fe 0x246e090814485af 0x107a497c23d05ed 0xa5614a895b92e2) (w 0x10b24b8c30514b9 0x6b4111822102aa 0x181402f8173053a 0xbc28a85e30536)) (q (w 0x64452649958c26 0x2654084802f0642 0x17c0b98a6a8213 0x257c2d34995805e) (w 0x11342f749a18c52 0x27bc51984fa9347 0xc1419f835d0aee 0x105c52884170c0a)))) (q (q (q (w 0x17ba4e3c9a300be 0x268c4e38885088e 0x2c438b8a7a938f 0x16ec2238115022e) (w 0xc84223833f073a 0x88c0c885ef060a 0x8640d3805f138e 0x4244ca81db03ce)) (q (w 0x144c28a8517005e 0x211a0f3c6130bc6 0xd941d2829b06ce 0x79c2f78447067e) (w 0x4244ca82231346 0x178c262802f0c26 0x1454289805f060a 0x22bc22785ee805f))) (q (q (w 0xbd44ab82928213 0xd9e2f185ee83cf 0x144c01781090fb5 0xea452541098bc6) (w 0xc14483814b028e 0x184e135829e8a2f 0x10b617b814f0859 0x13f44cac38509f5)) (q (w 0x1e2c35c827302f2 0xd7419f842d0daa 0x235c162826b060a 0x20b411f82590c6a) (w 0xcfe31c88d1053a 0x15dc4f7870f09f5 0x76c1118221067e 0x17c0b9829d035a))))) (q (q (q (q (w 0x9ac31c86351196 0x145428985e30fb6 0x426084802f115e 0x13820d6c9dd06a5) (w 0x123c1d2833f873a 0x144e14d87da885b 0x4260848515908e 0xbca35cc3ed0821)) (q (w 0x16fc318470f829e 0x171428549c78a16 0x28661e5835493e3 0x18a2519c0910161) (w 0x257c2d54a4b8af6 0x29463c08798949b 0x178c29a84ef0a3d 0x29ae4ff835694bb))) (q (q (w 0x10c2538c4b90861 0x1002539c3f3096a 0x107a53ac8e51256 0x166253bc5111276) (w 0x7f409f4a79874e 0x16142c3896494f7 0x2a062e2850e94fb 0x169c541c7810ed5)) (q (w 0x12b44b24a858e8e 0xdcc2ae82e505ce 0x169c3158629071e 0x1e043b387990b56) (w 0x14443a187470f2a 0x2a1e2bd85f30332 0x1432544c7670b55 0x24ac20f4a85950a)))) (q (q (q (w 0x24ae1f183271222 0x171c39c874b0a1d 0x16fc285471b8e36 0x107c38d82949517) (w 0x1c6e1a385aa852b 0x1e4a528ca510e8d 0x20fc48347939252 0x1dbc3a449079062)) (q (w 0x1dbe25d84e68e93 0x1d0a494c49309d1 0x13d4208474394fe 0x1bc654186f089eb) (w 0x1a41e583570b5a 0x2a0e540841e94ff 0xae2546c4950c3d 0x48c09d42b98246))) (q (q (w 0x2a462ac84fe951f 0x231a549c5650c39 0xf8c44b48c78c3a 0xc9c43e4a959112) (w 0x15428f4a979136 0x2a6e07484109533 0x2a7630484390b59 0x2254dc3ed1535)) (q (w 0x17cc54e46558caa 0x1bcc4c083fe953b 0x260603483568de7 0x2a7e46882410f71) (w 0x18ba550c3270529 0x28e41a94aa3930a 0x8fc11e87b2954b 0x1b7636f86dc954f)))))) (q (q (q (q (q (w 0x95236fc035027d 0x9043ea4aa983ee 0xc9c53b4aab8f42 0x29443174a778af6) (w 0x1d1e3c08746955b 0x138a557c48d081d 0x13bc28c4ab18942 0x29d61f18a749567)) (q (w 0x286255ac0330821 0x269c4714ab780d2 0x2ae62f9862a934f 0x13fa55dc55b1435) (w 0x2afe30d8abd8baa 0x6ba476c03711d9 0x5d413441af82e6 0x180e2ab860284d3))) (q (q (w 0xd022cdc5530b35 0xc1c1fb4341860a 0xc7e181831e87ef 0x15da2ccc5530b31) (w 0x5c40c745778aa2 0x267e2f2899e831f 0x2a6a063c2b5018d 0x154c53c42b58882)) (q (w 0x158e2a485628aa7 0x68a2b0c5490ac1 0xbec18a41a382d6 0xc4e17d8312862b) (w 0xcca19ac2fd0669 0x152c2c6433385fa 0x163e2a5858e8b1b 0x13b22c5c54b0b15)))) (q (q (q (w 0x5a40bf44ed8a9a 0x6060b4818082ff 0x145a485c1611215 0x12bc1ca451782b2) (w 0x29e61208a7e872b 0x29da53fc5491575 0x152c53e4a778a4e 0x2a1e2948a8694fb)) (q (w 0x2247ec16911f9 0x191c00446518ca2 0x2632780088c8f 0x76205dc6710175) (w 0x1aac0ec464f8d52 0x76635781d88ce3 0xd6a155c6cf0555 0x1bec1ad46a98df2))) (q (q (w 0x1abe37f835a8d57 0xd6a367c70106b5 0x1c141cd435b8e06 0x1be638f845a8737) (w 0x116a37dc72308b5 0x1cfc276445b8e42 0x1c063a084ec8dff 0x172a276c73d09d9)) (q (w 0x1de42e547038eee 0x1c7e3be85ca8e0b 0xe6a2e5c77b0b95 0x1e2c05d439b8f2a) (w 0xaae3c582aa8177 0x1c0a37cc78b0df1 0x1e0438247038f16 0x19be39c866e8e0b))))) (q (q (q (q (w 0x193a37dc7390df5 0x1e0c354464f8f06 0x191e3c286468d53 0x1aaa338c7850ce1) (w 0x1e1427646ab8f0a 0x19d63bf867489db 0x1a5a347c77f0d1d 0x1dfc37146978efe)) (q (w 0x1c863bf87508dc7 0x1b9237fc77f0dfd 0x1d8c00446e58ec6 0x7663b181d88013) (w 0x19da357c7630d5d 0x1cb434146778e5a 0x1ba639686e88d07 0x1b3a328c72d0ca1))) (q (q (w 0x1b4434946cf8e5a 0x1a1636886848d27 0x19a234dc6d10d35 0x1b4434546698da2) (w 0xd8e1b1801c8d17 0x72183c3070039 0x218400e43038606 0xbe617c801c8da3)) (q (w 0x72182c3050039 0xd7c00e43098612 0xda61b4801c86bf 0x72391c8170039) (w 0x213c00e472d9096 0x1cf6436801c8e73 0x7239fc8710039 0x214c00e474190ca)))) (q (q (q (w 0x1d8e42d801c8ea3 0x723bbc7c50039 0x20c400e477990ae 0x6e00d836a803b) (w 0xdaa3bdc7e906d5 0x5c1b540118022 0xdae400877a802f 0x1b42063c175018d)) (q (w 0x1f9c17c41758ffe 0xc260bb830885f3 0x13b2368c16f0e01 0x5bc37f44ed82de) (w 0x1c063ef87228dff 0x1ce2391c7ed0e59 0x203439e472d8fe2 0x1cf6408873e8e73))) (q (q (w 0x1d4239fc8050e81 0x1ff43b147418fea 0x1d8e3de87768ea3 0x723bbc7f90ef1) (w 0x14b453c401d8fc6 0x1dee17d8a7e8ef3 0x1df612e825b13d1 0x1dfe13c827502fa)) (q (w 0x4400b801b10d1 0x1b3414747819186 0x20ea3c2c79f0f07 0x20ea3c5c833064e) (w 0x23923cac8410af6 0x126c31147c5920a 0x148c2bc862a8fd3 0x2a23f6c5d50be2))))))) (q (q (q (q (q (q (w 0x279a3f8c21b044e 0xd5a3ffc3e707ca 0x1a9c0e34801878e 0x24fc4c98274902f) (w 0x197c326483192e6 0x6540cd89e88c9b 0x66e252898e832b 0x197e1dc83c306b5)) (q (w 0xbda05cc0b90239 0x152c2d3411d847e 0x5a40e0484b8a92 0xfcc502484f82d6) (w 0x32a429c5fd097e 0x48413283f50206 0x11bc1ad485781b6 0x1b3c3ad856290b7))) (q (q (w 0x66c49984cc90c3 0xa3a432c46f094a 0x11bc1ff486d84c2 0x263e10f8aa890e3) (w 0x103a4c9c1990a1d 0x1e024f3c49b01de 0xa32502c4c1097e 0x65c1484a798b86)) (q (w 0x4400b873c94ff 0xf0c2694a9b9196 0x240e48a89029553 0x2aee39d872f0d9a) (w 0x15242a7860b1189 0x2b0e2a786089583 0x1832562c4c10865 0x83c31545f78bee)))) (q (q (q (w 0xbec1ff4ac7841a 0x83c3174ac985fe 0x29e4563420f841a 0x143a106c20d0416) (w 0x15245614a798b8e 0x2b1e15f85f69587 0x2b2e025804d0a1d 0x2b362a7854b0c51)) (q (w 0x2b3e16e85fb0c59 0xc0a568c3ed0825 0x9c0e14ad3807a 0x2b5e2b0860895ab) (w 0x2b661f680ef0825 0x10ca569c17115a5 0x18aa56dc3210942 0xf4c0574add8bf6))) (q (q (w 0x8dc35840af8126 0x5c3a04adf845e 0x1d0644c801b0022 0x226617a89bd0389) (w 0x25924dec9d909a5 0xf941ff49d9959e 0x2a8e55182f495c3 0x2b8e24e84890f01)) (q (w 0x240a572c5ff0c41 0x17f43c0490391ea 0x2ba617386b095cf 0x147c28c822503d1) (w 0x187c2b685d50bfe 0x55c0554aeb8c46 0x1092576c09307a6 0x17fc30e49b99372))))) (q (q (q (q (w 0x2bc62c9852095df 0x1b3a579c6cd0e99 0x21c257ac4ab094a 0x6c54d487187ca) (w 0x10fc2074a9b9196 0x1e7c3174af787da 0x2bee2bc862e95f3 0x2bf621d85db0a3d)) (q (w 0x2bfe36988f5051d 0x147c28c82251429 0x1a8635081c49603 0x1002581c1991131) (w 0xbd2582c4cd1282 0xc1a4cbc5f3132e 0x20c09f4b0787ea 0x2c2e49988e29613))) (q (q (w 0x68a586cac91099 0xd3a587c6ad0d2e 0x67c1464b118642 0xc841a64b1385be) (w 0xbec1a68848962b 0xdec3c04b1785fa 0x1464084851a9633 0x2c6e162860a8213)) (q (w 0x51c0a282270139 0x2c761b284b7013b 0x1c0258fc7030f2d 0x1782590c0f901fa) (w 0x123420a4b2387ee 0x2c9e3ce862e964b 0xd02594c76d0b55 0x3fc4a64b2b80aa)))) (q (q (q (w 0x14c54c4b2d888a 0x2cbe2b385009533 0x133626689310839 0xd02498c3230df9) (w 0x10dc598c435074a 0x2cd62f283f51667 0x134a59bc57b0c5d 0x184259cc5ab0e6a)) (q (w 0x17ec4b241cd839a 0x18bc31683930b06 0x2cee47789150836 0x236259ec9610a21) (w 0x62c27d4a819502 0x13dc20945698ad2 0x35c0708700967f 0x1464017851a9683))) (q (q (w 0x15ec48c8b26805f 0x13bc27d4b2791b2 0x1c5e19387169687 0x2d1629a84ef09f1) (w 0xba5a3c3ed086d 0x2d262f1853509de 0x160419183950735 0x142a1cac91511de)) (q (w 0x257c2d2439b9276 0x10f621e894e9697 0x188a5a6c6ed06a9 0x7e40544b4f891a) (w 0x128c1f484cc83f3 0x11642004b5188e2 0x13bc2f0445988ae 0x2d5612c827496a7)))))) (q (q (q (q (q (w 0x2d5e206803b081d 0x108a5acc4771591 0xb844824423920a 0x264c40a4b5b8952) (w 0x218c29c854510b2 0xbf4292834d078e 0x1d2451b830105f6 0x2d7e0ae84e296bb)) (q (w 0x1e1c1788a070c55 0x1c0c3ba86d50f2e 0xc0417f8259058a 0x2d22503c2e10be6) (w 0x2d8e3178b618af2 0x18d45b2c44f16bd 0x25de4bb827496cf 0xbe2493c44b124d))) (q (q (w 0x138205fc0bf01da 0xf6c2724b6982be 0x1dd44d94b6b8c6e 0x53c43785f305c2) (w 0x96418082ff09c2 0x2445064b6d858a 0x283642f87e700fe 0x425b7c18d0509)) (q (w 0x2a4059809307b2 0x218c3d3807300fe 0x8b442f823f047a 0x92c0544b7182aa) (w 0xb143ba827a96e7 0x9ee18082ff04b2 0xbe219fc4b9067d 0x4417c4b758242)))) (q (q (q (w 0x2de61e78b778036 0x10da5bdc48f1099 0x7fc0c74b7d8bce 0xc0417e899296ff) (w 0x2de61ea8b789703 0x9d23c1c7830e39 0x126c5304b838d82 0x108a5c2c44d01ce)) (q (w 0x108e17f82fd01e2 0x2e1617c8b850f85 0xb4c5b7c0eb16dd 0x76433d80f6970f) (w 0xa3c2fd82c3041a 0x24543ba82f305ea 0x1c4438386dd0d9a 0xbfc17e899107fe))) (q (q (w 0x1c002885d0fca 0x964170830105f6 0x1c1c4778a4e800f 0xbf422383ff10a2) (w 0x108a0ecc2fb05fe 0x46407f88510952 0x1e9c070807303b2 0x1c0a781510f86)) (q (w 0x1e1708b87105e 0x212458b83c710c5 0x1e003886e83b3 0xc0417f85f10ee9) (w 0x4fc01681188847 0x111c0aa802d81c2 0x264643387c305f2 0xbd426885a10c5d))))) (q (q (q (q (w 0x246436e872f0f3a 0x293c254871d11de 0x214407f89908b43 0x218c3e182fd0b42) (w 0x219c43782e10c66 0x4fc03f87a68b43 0x20524c8c14f02a2 0xbd45b88b89853a)) (q (w 0x108c43786d305c2 0x4944c885a10c3e 0x219c3e180e104b2 0x14fc43145a185f2) (w 0x1bdc36e82f69323 0x18c5b8884906a6 0xa7408c8525102a 0x179422380ff0bde))) (q (q (w 0x2dc607082fb05fa 0xb84527895505e5 0x2dc4428886f12ab 0x2dc642687c305fa) (w 0x18c40a8a271091 0x3fc4eb8119053a 0xbcc42886d7088e 0x218c43782e112aa)) (q (w 0x38417e8b710c66 0x4624aac84d0f86 0x293c0788851088e 0xbc436988ef1206) (w 0x8b443782fd05c2 0x1e9c0398a0d0152 0x4a44aa81510992 0x3842d082bb025a)))) (q (q (q (w 0x11b45c3882f0f86 0x2e1442682f9000e 0x42003c12510ce 0x2d9c27484bd06fe) (w 0x2afa094c635089e 0x4408c837b0062 0x4a427484bd0282 0x4ac3e1844f16ce)) (q (w 0x18d442f8159092a 0x56409487c2825b 0x18d442f84950c46 0x4940038855025a) (w 0x1f0a003c2f910ce 0x1c06381298536 0xe9421b400790ce 0x10fc21a412d886a))) (q (q (w 0x18d454641418bca 0x1dd435b82748b43 0x2536221894c9207 0x1a4aac449155d) (w 0xe0c20840078242 0x17cc4374a0d881e 0xa6c4178a8d84f6 0x2afe433800710d6)) (q (w 0x2fc55f846d14c1 0x2fe433844d05f2 0x1f0a55fca5d10b1 0x2e0205fc121017e) (w 0x2bfc1794b718a56 0x2dd415d8b6e970b 0x183412b8259105e 0xc0417f85f30eea))))))))) (q (q (q (q (q (q (q (q (w 0x261c3c7870710d6 0x21545ac847710de 0x25aa5b7c84d10d6 0x8f417a4b75819a) (w 0x1c05f8b6e970f 0x2dbe42f8b78817f 0x2db25bcc5f312a5 0x9ec431846d16de)) (q (w 0x113c14d882f140e 0x28dc1a9427b8be6 0x17cc58f8b7896db 0xbfc250886f163f) (w 0x21ba5c5c2590602 0xa6c4178b8b04f6 0x2946528850a84f7 0xc0417e857b11fe))) (q (q (w 0x21ac092827a971b 0x1e43380bf000e 0xbf42bd8a511495 0x264405fc5f30602) (w 0x294612c870284f7 0x2e3e3a4879b16f1 0x205414c8b8b105d 0x178c29c85ee9717)) (q (w 0x2e4e29a83669723 0x2e562f785e510a1 0x1f0a5cbc48b0829 0x17421a4007800e) (w 0x2d743864b998862 0x138a564c4771592 0x21540ae85eb0926 0xce442480171592)))) (q (q (q (w 0x217c5cc843307e6 0x213422381010bca 0x12ec564885496bb 0x21ac4268b5d1092) (w 0x216413d886e9593 0x2e6421b84a1067a 0x4042238ac907da 0x1794003886b0f86)) (q (w 0xbf4514427b8a4a 0xce42194ac985f6 0x5c5cdc10516bb 0xecc58b4b9d8922) (w 0xfcc42f8b9d09be 0x215431a84431732 0x14fc43188491592 0x21ba564c5250bca))) (q (q (w 0x2b240cc84a11476 0x1d2436686f50f36 0x20545c0874d0e96 0x14d442c85430a4a) (w 0x1f0a13dc00704f6 0x17942f78a3b888e 0x18cc0ec88549593 0x2b243a586f50c6a)) (q (w 0x15ec42485270a16 0xbf4564863310c6 0x2e620ecc86f0602 0x2b262f283ed087e) (w 0x1d343608b7504e9 0x964162884916e2 0x10cc417881500aa 0x1f0c080829b053a))))) (q (q (q (q (w 0x7660ec886b1476 0x21bc5c78b711091 0xa644174b758942 0x7645ba8b8a9703) (w 0xb84556850a96eb 0x18cc431886f0af6 0x2e361708b8c9717 0x2e3e43185291029)) (q (w 0x2e2e18082fd1715 0x18cc5c5829d171d 0x21ac3e184470bde 0x1c0ec84a116ea) (w 0x16620ecc27b0bca 0x147c28c81ab0756 0x110c31c85ee96eb 0x10cc5ba8b8b8bca))) (q (q (w 0xcf428f805b0886 0x1e4c5bc4b8f8bca 0x2134319886b16b2 0x10cc1f684a10bde) (w 0x13ea3c9c5e5086e 0x28ec3c94b598aca 0x2dd4219479390de 0x2e3c42a87931476)) (q (w 0xcf4277851f00b6 0x1c13d81d910b2 0x15cc0c741d98bca 0x2d8a3c9c4fd04f7) (w 0x28ee48c879d05c2 0xbfc17e89df0952 0x4a6094882e973b 0x18e44358863140e)))) (q (q (q (w 0x21bc5ce88550c6a 0x2e7e0ac84e2973b 0x7644288b9d1725 0x2e8622787c2973b) (w 0x28ec5274ba390aa 0x213442882fd0952 0xb841474a3b9746 0x1f0a5d3c259174b)) (q (w 0x2e744378a3b089a 0x149c5c64a3b83b2 0x21bc43588630be6 0x13ea5c6c6350c72) (w 0x3943e14b9d84fe 0x174427885ee9753 0x25544878b251757 0x2e345d18ba912ab))) (q (q (w 0x2ea642a848d10b2 0x119c1cf83d5002d 0x1f0a233c4e309d2 0xbf439984a116ce) (w 0x2e265c487c296cf 0x1c643a48bad96e2 0x1254426885516ce 0x2d9e42a88591752)) (q (w 0x2c34383898d1759 0x3f40a54ba987f2 0x2ea45bd4bad82ba 0x2fa5bdc85508da) (w 0x1284431886f0a4e 0x1f0c0ae84e308ce 0x2d9c4358b7b10be 0x21645d18855171a)))))) (q (q (q (q (q (w 0x1b344d840bf90a2 0x1c05f884888cf 0x259a003ca3b03b2 0x277c43740bf8332) (w 0x2dc43a5891912cf 0x21245c482ff05fa 0x28ec42c81d910a2 0x12a45bc4007800e)) (q (w 0x277c4e9886f03b3 0xbf4319886f10d6 0x39408c4a3b85fe 0x2dee078896a96cf) (w 0x25ba5d1c3390875 0xfb4220896f81ca 0x11a4231840e9753 0x17342eb8b98975f))) (q (q (w 0x1e00388669763 0x5e421186b704e5 0x159415d84fb0c36 0x2dba211c25912c6) (w 0x5742744b6f802e 0x2ed61f8840e9767 0x2bba5bbc01716ed 0x217c5b74aef8aca)) (q (w 0x217c5bb4b6f879e 0x2d760808b5c90bf 0x15da5bbc0cd0231 0x13bc27e4bb7840a) (w 0x2eee247840e9773 0x217a4bbc9770805 0x2efe25e8bbd896e 0xdfc20685d70c35)))) (q (q (q (w 0x5742704bc186f6 0x21ac50388629787 0x2f1631a863910de 0x124c14d882f1766) (w 0x2f262a185ee978f 0x1f0a5e5c15909d1 0x8fc5874bc7978e 0x1442e87e50476)) (q (w 0x1f9616389ce800b 0x2176249815909c1 0x16aa4e7cbc710cd 0x139a587c2430796) (w 0x273e4e78bbf02b2 0x4a25dfc2030aed 0x4a643389cf178a 0x20ba235c48308d5))) (q (q (w 0x58c2718bc50536 0x273e3e1848310ce 0x2dc40c8852310b1 0x1bb4353898d038a) (w 0x90403483510dee 0x218c42487a70a5a 0x2dbc1e883a1073a 0xbec17e89cf10be)) (q (w 0x2afa4e7c1290766 0x26340e28b710322 0xd4437b86ed0d4e 0x1e9c296824100d2) (w 0xf441ce88631092 0xbec17e885f16de 0x176c235485f8766 0x217c00389cf0baa))))) (q (q (q (q (w 0x11aa4e7c8670252 0x273c00385cd0ba2 0x217e094886710be 0x2ef24e7c5e316a5) (w 0x4a442f8abf873e 0x20545e4886690bf 0x2f145c04b5390be 0x217c40a886716a6)) (q (w 0x1d2c37a8b1690bf 0xc0417e85270a16 0x2164437874b8af6 0xecc4248b538bc6) (w 0x2e06433885f0252 0x2e04431846b16dd 0x17442e68129000e 0x1e0948abf10be))) (q (q (w 0x2dc442fcb4510b1 0x1a41a886ed131a 0x2f2255fc2fb05fa 0x2afa5a9c86316a6) (w 0x219c5a988150a5a 0x21241bf837b0766 0xf5c3d383d510c6 0x217a3d3c129000e)) (q (w 0xdfc42487a7171a 0x219c094800706f6 0x259a003c8671742 0x8fc2d5412991de) (w 0x217e16282728f4f 0x2be24b3c98d0a1d 0x1d2c4244abf8d9a 0x8d400289b08e97)))) (q (q (q (w 0x18ac56e85ab0b86 0x24543b88b6105c2 0x1bdc37686f50d9a 0xf1c3a58859162e) (w 0x21bc00388551092 0x24d649a862e800b 0x2124002852d1711 0xbfc2548b1e800b)) (q (w 0x96400388550602 0x264600289909093 0x213457cc0e515ed 0x20bc546846d08ee) (w 0x21ac00388550536 0x213600288630c66 0x21544268a3b10a1 0x21360028863000e))) (q (q (w 0x2162546c9910bde 0x2a342f1886f017e 0x2054003885505fa 0x26444268b95053a) (w 0x2144424886e909b 0xa6c417884d088e 0xbfc17e81289093 0x1c42a844710a2)) (q (w 0x17542114129909a 0x1c1c586846d0c36 0x212443585650252 0x28ec226829b105e) (w 0x14431844710a2 0x14fc426800710aa 0x2ca002c00510c6 0x258a003c3d90106))))))) (q (q (q (q (q (q (w 0x143e1412985a6 0xbfe15d8a92800b 0x108e2de83a10b6d 0x253a3e1c5950b6d) (w 0x219a424c0e90882 0x12fc21a4005800a 0x6440e2484d87e6 0x253e1f9843490a3)) (q (w 0x264627e8b7f09f1 0x12342064a3b8bb6 0x2c360fe818e951b 0x1cb258bc2c505e5) (w 0x222c00b80110036 0x10d419e8b069117 0x4e2583c5e70866 0x2d4e2498b1f8106))) (q (q (w 0xa4416d80b513d1 0x278a4f4c28d1626 0x17cc4db89a90992 0x87c2cc4b6f85c2) (w 0x164c12485b696e3 0xd6a5bfc6231406 0x25925c0c37908ae 0x17ba5c4c2e505ce)) (q (w 0xf40c74b8d8892 0x13ec27c81fb172b 0x258c30d85d51743 0x2b925dec6330aca) (w 0x19525e2c1e91406 0x1e225e3c0cf01a2 0x6c3b1478988ee 0x2f263e98011002e)))) (q (q (q (w 0x2e02156c2ad03d1 0x9d430580270caa 0x9d25e6c2730c1a 0x3f44b5477d8efa) (w 0x3d453f817e979f 0x1ac435686510d1e 0x9cc0f9861097a3 0x2f4e47b89730592)) (q (w 0x2f5617084a91331 0x8fc2878743109d 0x14fc3fd8803064e 0x5bc0b585250a6a) (w 0x5a40b6885e8e87 0x217e509880e8ff7 0xf843814bd782d6 0x12a43f985e5086a))) (q (q (w 0xb8436289e30942 0x5bc0b6816b1362 0x1c1450e4bd98be6 0x12a423b83e30eea) (w 0x111c22687f30fde 0x5bc0b685f317b2 0x18c0a781188e0b 0x1a8c36981bf05ea)) (q (w 0x26c417086c911ea 0x5ac14e87dd047e 0x33450ec16902da 0x202c31988030bda) (w 0x203a2f6c80f0e0a 0x113c31c8803143a 0x17b606685ed0fee 0x202c3fd829b0fc1))))) (q (q (q (q (w 0x24645ea880e8e0b 0xa44366879f0d96 0x1c1250ec16d02d6 0x25cc50e87f70c6a) (w 0x3fc3f982910d8a 0x17b4078816d02d6 0x1c16193850e8bdb 0x28761ed81670161)) (q (w 0x213a5eac29b100d 0x2f543dd484f847e 0x27364e6841c97ab 0x14325ecc18b1481) (w 0x27843154aad955a 0x2f762ac8b4297b7 0x24425efc385063d 0xf242694be188ee))) (q (q (w 0x2bc60d38af097c7 0x146c5f2c3a70d8d 0x1f844b987fa97cf 0x217c3f047fb97aa) (w 0x5ac3fd86c517aa 0x2f545eb87e08ff7 0x2f5e31b890090bf 0x2aa25f4c4510231)) (q (w 0x14b44274aa988ea 0x9cc15d8a931006 0x1b1436489730d46 0x1f840b4816d10be) (w 0x1b14509485f97aa 0x5ac2f88703101e 0x2f543f0816f02da 0x1fec40583e310be)))) (q (q (q (w 0x201c14e87dd0fd6 0x1a8c427416f8f76 0x1d0c3f5484f8d92 0x9dc2f687ba8e87) (w 0x2f543f0816902da 0x1adc47a8a128bdb 0x2f543f0816b0bda 0x201c0b787eb901e)) (q (w 0xaec24d861e82df 0x26c4362897304e6 0x5b40b585cd101e 0x1fbc5ea87e102d2) (w 0x5a63fd880b02de 0x1fbc0b489a30f75 0x1b34509416982de 0x5a63f5816882df))) (q (q (w 0x5a23fdc6c10e99 0x1d0c0b4485f8a86 0x28ca0b4c85f0fba 0xe7c2744743848e) (w 0x2fae2fc870290bf 0x2d120b4c169100d 0x111c3dd4bed8616 0x17ba5f7c1690fe6)) (q (w 0x1fcc2f28bef0a7e 0x1e443064bef82d2 0xb1423b8bf18be6 0x202c3fb880f0d82) (w 0x2fbc31986390bda 0x2dba2f6cbd50fc2 0x1fdc4078b6f858a 0x5ac31986391016)))))) (q (q (q (q (q (w 0x5b65ea87e102da 0x1fbc0b6853f133d 0x5b60b487f30bda 0x17b621f83ed12dd) (w 0xa743ee884f1425 0x2f543f0816b0f76 0x203c292816d1006 0x111c3f585ee82d7)) (q (w 0x1fcc2f2816b0f76 0xe842cd416982d2 0x186a0b5c5b70b7a 0xf418f416d893a) (w 0x13ec27c849d0b37 0x1eee54985d50c46 0x31c09286030bc1 0x5a440347dd856e))) (q (q (w 0x1bfe18086fe82d3 0x13b2368c3010da1 0xe2c5db43018602 0x5061f6814089db) (w 0x2f02017c5e3005d 0x17944a647e186fa 0x1fbe0b28b528fd7 0x2bc23f9c5491701)) (q (w 0x4c59a47f78a76 0x201e2a488609007 0xe523f6c5cd0fd9 0x14ec5bf4395895e) (w 0x14742e785209017 0x148629f8bbc8a3b 0xe52407c4a9164d 0x216c1ff4395876e)))) (q (q (q (w 0xed403287ff178e 0x3441a68353077a 0x11d41ad47ff82d2 0x1254094484f88de) (w 0x28c42eb8b3e8253 0xb4c24d861f0c46 0x27943e3485b81de 0x1ab453e86fe90c3)) (q (w 0x18a40fa8217054e 0x1e74561860911c6 0x246447b87030df2 0x3cc05b88e50e2a) (w 0x5a41f1800504c2 0x85c15386ac8df3 0x1824471862903ea 0x246447b879d1586))) (q (q (w 0xca407a841f0e2a 0x1433986750c8a 0xa9c574467582d2 0x2b0c30488e303ea) (w 0x1c5448c88f70f3a 0x7d4356494d82d2 0x1e5c3c38acd0c12 0xa9c17387030eea)) (q (w 0x34a4f2c169050e 0x18b43cb870304da 0x106c19386d113ca 0x192c3288655129a) (w 0x5a433a800501ea 0x1b3c08d845a8ceb 0x193c3ab85610b02 0x18a40fa82a705ce))))) (q (q (q (q (w 0x1a0c561860911c6 0x27444a688f70f3a 0x19d447287151232 0xc441f180050df2) (w 0x1dd222dc169061a 0x3cc14386550da2 0x10744718329064e 0x1447789150836)) (q (w 0x116c200467582d2 0x19d43c387070c1a 0x1b4222dc3e30622 0xb9c0fa85cb0d66) (w 0x18341938287054e 0x10744718acd0c12 0x23bc48a878f0836 0x116c1ff8707130e))) (q (q (w 0xffa143c16907c6 0x5a432142a794d6 0x17f4244896888b7 0x18cc2b287ba8b97) (w 0x19d61c286228c87 0x13ec2cdc3830b35 0x1be6515850c8d07 0x12ca3ddc3270a15)) (q (w 0x107a355c6ab0e52 0x984148494d864e 0x28841ff49e581e6 0x288647b893f08f6) (w 0x34a515c2130b1d 0x34e0b486450ce6 0x138a535c25916dd 0x3d4069485f90be)))) (q (q (q (w 0x12543104ac381e6 0xf5424984e495d3 0x82c10985aa95e3 0x16ac0f78806966b) (w 0xb1c3064b3f8b4a 0x2bfe57f82f096a7 0xab25b7c2e104b2 0x4e409d82270402)) (q (w 0x3da100c14712ba 0x89e147828d0096 0x14602880550865 0x18a2156ca4d0c5d) (w 0xcca526c5f9095a 0x12bc4b24b7f8dd6 0xbc25c0c169095a 0x18cc2f74bb78dba))) (q (q (w 0x5a45434bbd8bca 0x29f60b48a7c950f 0x6523bfc1690efd 0x5a4322419582d2) (w 0x260b480088c8b 0x1952323c1690c8d 0x5a4325465582d2 0x19460b486508c97)) (q (w 0x1aca358c1690d61 0x5a435646b382d2 0x193e0b4864e8d5b 0x2762338c1690ce1) (w 0x5a44b249d982d2 0x2b7e0b48ade92cb 0x27a259dc1691675 0x5a45c449e982d2)))))))) (q (q (q (q (q (q (q (w 0x1df60b4877c9713 0x2f1a5e0c1691799 0x5a45e84bc782d2 0x1f5c220889c82d3) (w 0x10fc22687ca979b 0x111c3e44bcd979a 0x11344464bd1910a 0x3844344bd58faa)) (q (w 0x1a640d14bef81ae 0x19443584bf38ca2 0x2f465e68bd097eb 0x151429e8a971169) (w 0x2fe65e3835a97ef 0x2fee0bf86510d21 0xab25fec4af0c5d 0xf1c2d54bff878e))) (q (q (w 0x128c2378b049803 0x3016254862e9807 0x1dda603c5e31175 0x229c00d8011002e) (w 0x302632a835a914f 0x302e24e84891791 0xbdc606c2db15bd 0xc8c1a64c0f85e6)) (q (w 0x171c2864c11876a 0xb9c5ed8a0a9827 0x19d25edc19f0b0e 0x80c09f46758706) (w 0x5cc5124205840a 0x4040288118944b 0x2c1c1a08432982b 0x9d40138bfa982f)))) (q (q (q (w 0x2f1c3684bfb84e6 0x147a60cc3270652 0x306e2f381a9067a 0x1bf260ec0b501a5) (w 0x138260fc4a70946 0x3022610c38906fe 0xc7c27f4c23861a 0x309e02a86c6984b)) (q (w 0x30a628d805f0a31 0xa1a615c6c70a45 0x282a143c5f30952 0x17cc47f4c2d8332) (w 0x30c62ae8964985f 0xd32619c5c70f75 0x26ec1394c35864e 0x14d445949bb838e))) (q (q (w 0x2dfe32a8b7e9167 0x2e5627d8b9509f1 0x7862aa855103c2 0x28522aac0f30839) (w 0xa45614c3780b6 0x1645074c3987fe 0x2d6c2104c3b80ba 0x35c1824c3d8952)) (q (w 0x30fe0b0811901c2 0x1aca620c4190525 0x2362621c2bd0586 0x3116477891511d6) (w 0x1fca623c94905e1 0x10940d08585178e 0x18ac4a982750c16 0x24544b988f71416))))) (q (q (q (q (w 0xbc436986d511ea 0xb142f982e104b2 0x96c12e81948fe7 0x2a061938a809893) (w 0x2a0e19880f51505 0xa32625c68f0d59 0x1b344c68a7994f2 0x111c07f8432989b)) (q (w 0xaec16288c6989f 0x4622a8c5510aae 0x31022abc4371656 0x263454048c78d9a) (w 0x15fc4b24a8191de 0x310613782f69657 0x1f4c14e829b03c1 0xa3c05a8bfa83c3))) (q (q (w 0x68412c8c2d04ea 0x17cc1628a130fca 0x23dc3cf86c10d9a 0x31461708c2f0f2e) (w 0x314e1e384a90995 0x10424b0c9610f75 0x95c1464c5581ca 0x2414484878498af)) (q (w 0x2754525478596f2 0x242615d82f0920b 0x1e642e287470f75 0xc9c2bd8a4b120a) (w 0x24f649e8272920b 0x1b4c47a8c2d1165 0xb8458148b385e2 0x31664c282f09607)))) (q (q (q (w 0x1641a04c5b985e 0x317e29f81e098bb 0x317c45f823f1165 0x209441f82e10aa2) (w 0x232c3e9829d0536 0x18a20f0c1e10bd6 0x1d5a2a8c4ab0b0a 0x65428747d38c9e)) (q (w 0x209616c8b16832b 0x20fe25684af0df9 0x192a459c2dd15b9 0xbc245fc6ad032e) (w 0x17436348cb847e 0x317e2f98a4a962f 0x31862d581ef0b49 0x1abe357872708f9))) (q (q (w 0x1aba631c4af095a 0x11d42694c6586ea 0x31a6338869498cf 0xd32635c3710b59) (w 0x68a636c38f0722 0xb743584c6998d2 0x2a2c47f4c6f85c6 0x2882638c57b1517)) (q (w 0x3418f4c7387c6 0x31de019841498eb 0x2f3a530c0ed14c1 0xdc09f4c7980da) (w 0x31f62df850c98f7 0x4ea63fc1991501 0x3d43254c8188da 0x321616d86ac9907)))))) (q (q (q (q (q (w 0x2592541c1a11505 0x2aa616f82ed1552 0xbc450581b304e5 0x321e36e86cd0d82) (w 0x2611380090cf5 0x192a33dc151170d 0x7844614b8781a2 0xe5c1c785aa83c3)) (q (w 0x2ba42798284871f 0x124c09f44f385a6 0x13e02781c29187 0x22f2094c6370251) (w 0xb843154c898b4a 0x323623d835a9917 0x323e2a4854f1635 0x291a648c5090c5d))) (q (q (w 0x97c3584c9385da 0xc441918c08992b 0xaa61548774992f 0x71a56ac02115a9) (w 0x1dd264cc021004e 0x9e264dc54f0a9a 0xd6a64ec17b0586 0x18bc31683930bf2)) (q (w 0x30642fc8774993f 0x33c1f1830d192e 0x30760028c1c9943 0x23f2651c5830c5d) (w 0x1b42652c25902f6 0x23c0304ca78caa 0x1b9419183129953 0x11f439287270d52)))) (q (q (q (w 0xde42b1431386ea 0x11ec23986fc8dcb 0x32ae24a88768e4f 0x1004201837508b5) (w 0x85610a808c995b 0x132a657c5c30c11 0x22a1b7c45b06de 0xca464b4cb18016)) (q (w 0x11c0274c97861a 0x12c02181c2809f 0x54a027c04f083e 0x31bc17882f3047a) (w 0x31aa659c17b04de 0x2c32635c6af06f2 0x115c6354b0d806a 0xb0c1784c6b871e))) (q (q (w 0x2f1c659804e996b 0x32ce1ad86cf0d16 0x107a65bc0630389 0x189c2884cb981e6) (w 0xd4a313c199185a 0x144265dc32900ca 0x175427c4cbd8332 0x330629984f8997f)) (q (w 0x2dfa436c0f310d9 0x63a5bfc029192e 0x8fc2d64cc38ae2 0x33062778cc0998b) (w 0x280a0f4c1e103d1 0x7841684a0383c2 0x27be0f089ee85a3 0x4228bc1e10a2d))))) (q (q (q (q (w 0x78400b401183c2 0x6e0f0801a802f 0x202a575c1e115d5 0x7845e2480b83c2) (w 0x8060f08200978b 0xa320f0c1e11449 0x143c2c685c7042e 0x34a10bc199197a)) (q (w 0x97c15440d3800a 0x2896008801c8553 0x1aaa663c2df0d61 0x6c39c4cc99712) (w 0x6c00b87509997 0x5c5124ccd8022 0x1c02667c01b144b 0xfa668c0110036))) (q (q (w 0xb14308403f80fe 0x33562e1827299a7 0x332a5dcc5371771 0xbc2665c011002e) (w 0x335e1398bfb03da 0x336615e82c30d61 0x107a66accd50c19 0x90c0354cdb8652)) (q (w 0x336e07a8cda99bb 0x1dda66fc0910151 0x7a2670c0d701c2 0x7a2127c249049e) (w 0x4fc09d80810246 0x1a340bf4ce39406 0x339e0678bfa99cb 0x32b2500ca010805)))) (q (q (q (w 0x4841004cad8056 0x100c656827699d3 0x28ac16f8a0a995b 0x2c3c0a9458f8b1e) (w 0x334600b8cd09457 0x2a3e5018a8f03d1 0x68a675c5651015 0x8464f2886d0422)) (q (w 0x68a674c0f919d1 0xc4461142138426 0x33b619388189847 0x33a2677c5830c55) (w 0x1b445f54ce98032 0x18dc1e784e499e3 0x33d62c185a699e7 0x33c068864b0e4d))) (q (q (w 0x32fa67bc40307fe 0x32fe48085410aca 0x18ba67cc7d90faa 0x84c3174cfb94fa) (w 0x195467842139416 0x147a678c3111846 0x33f629e8be797ce 0x253267fc5530a35)) (q (w 0x1cd42d5493b9276 0x340661184028e6b 0x292c3148b611075 0x340e0c28a409497) (w 0x341607c80fd10d1 0x1e02683c5930a35 0xf5c3c04d098906 0x5445f14d0b87a2))))))) (q (q (q (q (q (q (w 0xf6e1ed84e897c7 0x33ca686c4bd0f01 0x2d6c4724cf3897a 0xc8c5a64d0f8952) (w 0x150427d4b4d872a 0x15c40f44d118aca 0x345610d814a9a27 0xa1a68bc0f31845)) (q (w 0xe142bb428788ee 0x307a68cc4fd09f6 0x128c68b4d1b8c96 0x236446d894d069a) (w 0x34761f18cdb064e 0x146a68fc6dd0ee5 0x348e3158d218af2 0x314a692c94118a5))) (q (q (w 0xec5ef4a5f94be 0xa5201dc4fd09f6 0x29525efc3310342 0x349e25383b9065a) (w 0x34a62bf819f0a19 0x6a618c55b1861 0xbd2695c4830926 0x5443d24d2d9a3e)) (q (w 0xe543768c109a5f 0x34ce1e8808a9a63 0x235269ac51d116d 0xa643eb4d3785c2) (w 0x31ee63d831e9a73 0x34e60d889511a71 0x1aba69dc31f13dd 0x62418f4d3d861a)))) (q (q (q (w 0x175427c84fb06f6 0x2e7a69fc5430c36 0x25443e04d41892a 0x34e669c8d438362) (w 0x24643a4879d138d 0x12bc2c2841b0e32 0xecc58a4d45865a 0x34262498d08962b)) (q (w 0x28926a3c2211a0d 0xa3a512c4831a56 0x1c6436687491866 0x333a619c94d0e3a) (w 0x33da6a4c4810922 0x12bc49f891919b6 0xa3c3e286c50d96 0x1cca6a5c25905c2))) (q (q (w 0x12bc1918b7913a6 0x352e1f18d4a9a9b 0x147267ac23519e9 0x253437f4d4f8af2) (w 0x12b438189190dfa 0x1b14365830d095e 0xf8c1478d4b0f8a 0x352e17085f304b2)) (q (w 0x354636e86c119ad 0x33dc21284731845 0x35346a887110f22 0xb846a580f501e6) (w 0x33de12c82c507c6 0x219c0d8887f11aa 0x1f6a6a5c8d31a72 0x6c467b4d53853a))))) (q (q (q (q (w 0x1f6267bc0051a72 0x3e439e4d55853a 0x14f443c4d5781fa 0x304447888e49ab3) (w 0x2f1c325884f183e 0x356e23a80cf01a2 0x1e7a478c8f10699 0x6441484d5d9aa2)) (q (w 0x308c42783fe9abf 0x2c4c0cd86b31ac3 0x24fc3ce82c3057a 0x1c5448c8d510d9a) (w 0x351407980f50e3a 0xf8c1708c3d149e 0xc9c69c82590362 0xbb46938964987b))) (q (q (w 0xa3c13a82db0586 0x1c740cf86cd0d82 0xc9c12c894d0e12 0x23bc51b8d1c9a4f) (w 0x259268ec7070e1a 0x11cc4b24d638b02 0x1f4c2b04d6588f6 0xf1c21788d88fa7)) (q (w 0x23642df839a885f 0x12a41cdc905064e 0xf3c3c04d678af6 0x80427281251ad3) (w 0x8060b18af11012 0x245e212891703b1 0x250620089410995 0x1f1a578c3d509d1)))) (q (q (q (w 0x1f6c6a5829d19ee 0x352a67bcd4b053a 0x4e267bccf71aaa 0xa743e64d4b824a) (w 0x33f62f18cfc9ad7 0xbd26b6c3211a9d 0x28e44004a2b9456 0x23f401183529473)) (q (w 0xb0c15e86cd146e 0x100c4bb87110e1a 0x24126b7c25912fa 0x35bc61184ad0bf2) (w 0x351461980f501e6 0xb841f183270af6 0x245434a82129ae3 0xc4435b864711ea))) (q (q (w 0xb8412c897d04ee 0x11602283549ae7 0x32b64b9893f1959 0x35d60a8824305e9) (w 0x100400184751435 0x286e49f8cad0806 0x11bc08f86810d19 0x2ec16182bd02fe)) (q (w 0x9dc200800301e6 0x25cc49f8cad04ea 0xbc205dc3e304b2 0xefc1ad411f8cc2) (w 0x160c5154661978e 0x2fcc36e876d046a 0x254c4f1879f0f36 0x28ae325868905c2)))))) (q (q (q (q (q (w 0x35de36287970425 0x16926a7cd4f116d 0x1c0c37283710c4a 0x1d741ad83ff0586) (w 0x2f1c5bf8cd71832 0x24643698cdb083e 0x1b2436588f50eda 0x18140d883e3051e)) (q (w 0x12bc170825919ee 0x33c49f8973095a 0x1bc42d24b7f9a72 0xdc43128d79869a) (w 0xd6c1ff870306f2 0x10645e38c230da2 0x9641f18b7f01ea 0x33c49f84ad095e))) (q (q (w 0xdc46bc46259a72 0x308c1ad83ff06f2 0x15ec61980f5178e 0xf8c0678625064e) (w 0x12b425782e11a72 0x34f42004625927e 0xf8c49f86250806 0x12b42578cf70c0a)) (q (w 0xd343308d6e96ff 0x21b466d84191846 0x1b143778715051e 0xf8c25784ad16fe) (w 0x19861708d3904b2 0x2fcc3cd876d1669 0x1a541708a130426 0x33742d64b7f8c8e)))) (q (q (q (w 0x1b2451b876d06ae 0xffc1bc837116fe 0x24fc12c8cf106b6 0x3443228665178e) (w 0xc8c4e28b7e9867 0x6c41f18c33076e 0xb843e280f301ea 0x17e46bb8d3901a2)) (q (w 0x3443238a2b0d2a 0x3d469c82590362 0xb8459387c501e6 0x186463d469587c6) (w 0xec27d8a0909fa 0x14dc34a8d7302f2 0x3cc59388b709de 0x125433087c501ea))) (q (q (w 0x219c69c83e307f2 0x6c41708637119a 0x1f5c43f88d502ba 0x25f24e2ccf71156) (w 0x5e40e7830b16ee 0x22dc2778d1109f2 0x3c461e85650a82 0x219c67b8d0f0c82)) (q (w 0xfe4262845110fe 0x1f5c4e2841702aa 0xffa0e7c3e31a72 0x129c1f18c231ab6) (w 0x1124e2c0cf0946 0xca438c8709146e 0x163c587404599b6 0x347403586cd0eda))))) (q (q (q (q (w 0x199415387110e1a 0x308c6ad89c50eca 0xf8c0228bc70c8a 0x129c1e382590362) (w 0x34e406880cf0946 0x10646118a008b1f 0x13424e2c0f501e6 0x1cbc147827505da)) (q (w 0x1c7447786cd0d82 0x5fa500c25911ca 0x28ae13a82770586 0x23525bbc46f192d) (w 0xac18941cf839e 0x9dc2018401083e 0x1b2c4b9893f1232 0x9641f1828f0d8a))) (q (q (w 0x1c343b685ac8627 0x1ab41ff855f0476 0x192c427865f06b6 0x157e06880cf178e) (w 0x1b343988aa9051d 0x1c4449f82c3057a 0x2aa612c840312ee 0x354459a82bd0abd)) (q (w 0x1b3432f8259051a 0xffc386876d0e22 0x157a59acbc7109e 0x157e59a82db05be) (w 0xffc5278475193d 0x1b3449f89190f3e 0x2cd61f186c50d96 0x35d23c1c78311c9)))) (q (q (q (w 0x30ce1e68151128e 0x293c31785090425 0x1b3450988ef122a 0x1002109c73b0e5e) (w 0x24fc284c40318ca 0x286c1888a2a98cb 0x286e49f840312e6 0xd3263dc4a911a9)) (q (w 0x350427289250766 0x100c3868a37092a 0xcc43844cdd9156 0xb7c5fa4d3d8342) (w 0x27845bf4bf585b6 0x213c32f858117fa 0xb8469c81b108de 0xb6c663465f8caa))) (q (q (w 0x125408684e297fb 0x2332663c1630942 0x2e9c36282010c4a 0x219c2508495198e) (w 0x33dc0e787d7019a 0x138c49288d51a72 0x73c67b849502c6 0x189625088ab0fae)) (q (w 0xc4e25682e10625 0x181469c862511aa 0x2b9a312ccf710ce 0x2b9e6798bd707aa) (w 0x80446a86611199 0x219c066887f092a 0x1f5c45580f10942 0x8063128cf7039e)))))))))) (q (q (q (q (w 0x116461184af11a9 0x1a4451586bf130e 0x337443f83110ca2 0x3d4079815d0402) (w 0x1284312841904b2 0x219c69c81b107c6 0x22ac67b87d7039e 0x96469b87828403)) (q (w 0x16f42ff824e88b3 0x15042b28ae717ae 0x1a5443f46259012 0x4fa515c20110ce) (w 0xc2c01b89770576 0xec27e8ae7863e 0x13bc29b81791412 0xfe46b888b71ae6))) (q (q (w 0x33dc43381b107c6 0x25da5ebcd3904b2 0x28ac5eb4cc78616 0x3cc07a8625119a) (w 0x22ac22c887f02ba 0x73c69c82010fae 0x33dc24a88d519ee 0x116663d82019156)) (q (w 0x17c415d8d5d12a5 0xb8412c890112c6 0xfe40668be89457 0x5542628be9882e) (w 0x30cc3da807901e2 0x3d40798a2b119a 0x33dc43381cf1a1e 0x34e410084590362)))) (w 0x63dc7d705c2 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(3,8892253978219376681096),(4,767548818697306953360269688836),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,810728206269186100),(22,66498889919009148279898245),(23,9187550532977523703905),(29,1044959372592316565),(31,7231862348606625349765),(34,257517825333562071557653839879),(39,846840451219166216171825692679),(40,999917878961578119),(78,67102983767830900373586054),(87,8892262985418631422092),(92,155037179535383),(93,69287976889447553253093457932222365702),(95,4685936918815998263337),(99,12081062043),(105,234198726703366148),(132,75264709141079201391853694),(142,1441214007192395808),(143,34156139369251541321482288),(148,139104395993269),(150,9076770979996205965462),(158,990895284665188492),(160,1121518367436087446),(180,421967749017640905964050751747907429482500),(181,77380144848956866029813934),(182,1153060609606910157),(183,238052790673446),(186,80273342496875),(191,1315075283132653572),(192,1315079681447600132),(199,810742502202318980),(202,3991977687542609296293890848450006720660520964),(205,1720444883154198590),(209,10847144907794660253702),(214,10957834394281592782856),(215,126455515512999),(230,37782916796576829731733536),(231,77682634256467102534393941),(236,1720444885033295959),(240,1040433780048076967),(243,279249567726436374),(244,102266259734690),(252,57128128270896396512624776),(256,74959636293042664209309781),(258,1067474069577007252),(262,1720545490481061935),(263,1720444882952527919),(264,93702598165064095688187910),(265,480527553797316414512964545470421172289542),(266,1216014784571498502),(267,60819442677358918136153680882516410409),(275,11438233373679492153362),(295,1085469776657326242),(308,102266662445202),(312,1387141674136010772),(317,8744680027829260558468),(323,4686035998007800537161),(330,257522661221316976362240917526),(339,257519336601526065335468851208),(340,1860040527677202491),(341,126035017979635242799349786),(342,314470926191642825358326612016),(346,968391031027835033),(347,1108009767241474203),(348,1126004373065261234),(360,103915996954786),(363,1135011022027194523),(380,80273342496835),(383,1153060609606950973),(384,26374619235),(385,887298196832829572),(386,896305396087570564),(387,950348591616016516),(388,124804368744580),(393,172884047579944536825242499694485993340948),(394,1459212463857246212),(399,116561924366468),(409,12027736546106405347334),(410,12027736550504854511622),(415,68010194893611054185111712),(416,126457663250566),(429,15053020595190753755202),(431,923326993851793540),(433,932334193106534532),(435,1153058409375654104),(436,986377388634980484),(437,119860593524899),(439,58487999441028387955943192961319223300),(455,13577312602189103489072),(458,15237582624165011775561),(460,1153060609606778941),(461,2576145827361938065875506511364169),(493,77380144799410672119316625),(507,981902380739747986),(529,9445818463007429746864),(530,1711437685778513980),(532,194067963543584),(534,8302007727800691777696),(535,279805582297442758076450619465),(537,999917878962077846),(540,3121521),(542,1013430876867567764),(556,74959636293042664142200917),(557,22972247214609227875139588),(563,238052790648870),(565,9224385468831423414426),(609,1008928926440472731),(614,29319919527919614859411478),(630,138554573168781),(633,76473782512124570459586708),(634,8597155632980245651604),(644,56494705102122083274512523221138948116),(649,16711590014),(650,16711139380),(651,1013422079700615318),(654,1071984270166769830),(656,9335174030110164943016),(680,14093884496543895789647),(681,131957435981998),(682,1540282755446358035),(683,40878426359450087458638480498427609236),(687,692767312589085338049924112545285101803874014502989217798),(688,1639371844329504812),(689,1639378441399271468),(692,1085495068713197741),(699,1135039063399170220),(709,13503521126143398363182),(710,13503584177088541343790),(711,15438516145080413731603461279171634270816465764373),(716,131957436039342),(717,121510263562405),(720,1139548161390158012),(741,140754468692149),(758,1139547609352544409),(763,1711436584052031547),(768,9076816018191838306482),(769,138555311210682),(777,11275534389),(786,633901773822875877823609118880),(787,7261870199318887106998354420604969),(801,9335174030110970511548),(802,1751936540138848260),(803,1769950938648330244),(804,127558515990565),(805,1787965337157812228),(806,4612100396326377136148),(807,1751958533056086060),(808,1823994134176776196),(809,3318039),(810,1842008532686258180),(811,9335160511064878760114),(812,1878051627853299732),(813,127556503052325),(814,3579091739246321958944),(815,1036062028630844067601034113279347946317002140839382663172),(816,230051983825162246777304353817585108197442),(817,29319919527919614859722784),(820,3350793),(823,3514641),(824,1769972931565568044),(826,1153060606586691772),(827,3318037),(829,1441205211233591313),(830,1153060608666992819),(831,3350807),(832,3186971),(833,8707908162164105052357),(834,3350811),(837,3350817),(839,3252517),(841,3350821),(842,1884585851495729125599677229580169058934341653),(843,3252519),(845,3350823),(848,13023869716791220813832),(849,3481897),(851,3547433),(852,14352044320389790793794),(853,311992929976338370547801489474),(854,1783483730447679532),(855,307041169819187842248950251586),(856,1819512527466643500),(857,1842030525603495980),(860,972895731307806868),(861,38386973855493776128655380),(864,3547445),(865,1531305793096949842),(867,117661570228358),(870,3547447),(871,14942340130748496445506),(872,27381252195),(878,3547457),(879,8117414159882596286597),(881,3252549),(882,1639378441399410732),(884,3318087),(888,3023177),(889,1481734860644696132),(890,3514697),(892,108210298332288151586324518),(893,129661795582611912733114394),(894,14610298737421724516418),(895,26643054691),(896,756685010740740136),(897,1878068121400131634),(898,108202698242201286250930214),(900,3210102802481169088534),(901,114860497536637747409420373),(903,175932665479228),(905,5571308568512540614694),(907,38388006922706997457100873),(909,911158025127196106314228301833),(911,1945622115810689074),(912,3252585),(913,80273342496840),(915,119688268305299409180672066),(918,954843394345042004),(921,1540282755446382662),(922,13023910283276955811888),(923,3514721),(924,1134987379439861884),(926,80273342496894),(927,1080944183911415920),(928,981902380337037398),(929,7674633757517434462344),(931,3449191),(932,3481959),(933,572019281995890755),(936,1035908187637710950),(943,572025878327296032),(945,83572682702980),(950,3481969),(951,9445746394417134698656),(954,1860053722890649650),(955,1008886589873487968),(956,4169450589554852831249),(957,309519165997544756919897989124),(958,51177427936563469212387987540404125700),(959,51177427936563469212387987541813526534),(960,136354073264332),(961,3468379745758382276630),(962,4686035996358532907030),(964,15385147560759206117436),(965,1035926876180766772),(969,586853704657659565798866616452),(970,8855473082259450224692),(979,13577312605488242360361),(989,108202919607636519910301769),(993,77380144848956864486310063),(994,4685896380921659506710),(1001,33853944816841031409844268),(1006,9298267022916855431323),(1008,9445872495206566863053),(1010,1711436586065731629),(1012,1153060608667197628),(1013,1121520016703504534),(1014,115461677079162465094197310),(1015,1013422626436186257),(1016,7047444454062500708488),(1017,38388006922700398977785904),(1019,9076883578782177681577),(1021,2941237),(1023,31060567259791251540050830394205915729809016954901),(1024,99136086640987943144554504),(1025,9187514495383337353363),(1027,37480722203628425615786028),(1029,633901773564598946092073427106),(1031,314470925933356879280844906558),(1035,15975348768584749056008),(1042,1441256892508053536),(1048,15384967400829514850324),(1055,119688342092276803664707650),(1060,990910129817165977),(1061,1657386792460812336),(1062,1108005919353659542),(1063,123314344747336099095494722),(1064,10921224649951651635208),(1065,16980336855),(1067,14429888659),(1069,140754468642997),(1070,1013431976446263501),(1071,9445746396616225054880),(1072,83572547723273),(1074,4685909893919564873760),(1076,136349240836228),(1078,170430141284371),(1080,1531277205727518788),(1093,981901280825409620),(1100,31434358922440823179313160),(1107,1008926177124515936),(1113,210015244632123),(1119,2150098843603384418182525842767876),(1121,8301958174457740820620),(1123,15975308257630592942118),(1125,1441214007326769193),(1132,12618036868861838114889),(1133,12618036870511105556559),(1134,1139548160517644476),(1135,2287666510258040504352),(1136,238048428572710),(1137,1720444885033271358),(1138,1540282755446382614),(1139,779213455983067284),(1140,114860497212369227316109380),(1141,1720444882952806462),(1142,108313439240333),(1143,3383639),(1144,12654934852911363571780),(1145,3800452665382795550742),(1146,3383607),(1147,3416445),(1148,12950091770787864870978),(1149,37783433377471237355864141),(1150,421971238626495623837598853285389619216388),(1151,14093884496544566927422),(1152,1153060609606951132),(1153,36875853429412795251048468),(1154,314473646385417427664969064521),(1155,1013432525396541492),(1156,175934544527408),(1157,936832844864536709),(1158,1130524467246309524),(1159,77380587570808037050065044),(1160,1531274456680013844),(1161,2287666510258040471572),(1162,3383679),(1163,4686035998008136097852),(1164,3514711),(1165,999887088274006158),(1166,1153060609405583580),(1167,14563311688),(1168,1121515614495309896),(1169,119307280056392),(1170,14563409992),(1171,8302025742199402438809),(1172,9445746394416664912032),(1173,31133234447846165530722324),(1174,3121473),(1175,1441184868859117585),(1176,980480550969046753614878007362),(1177,3137889),(1178,38387453493361538668937248),(1179,12147957800),(1180,8302007694811517321352),(1181,13245226163519336554518),(1182,1400652473018236964),(1183,3416405),(1184,29319919527918515348176916),(1185,37783433305411993916112928),(1186,1445708812874547232),(1187,1445708813008764960),(1188,2629941),(1189,3449173),(1190,12618036865013211799574),(1191,9076798003793396162710),(1192,10268082216),(1193,210015244730462),(1194,633901773859697305627943149716),(1195,2629943),(1196,990912327162527892),(1197,1400667318371532822),(1198,999883789940473998),(1199,3137905),(1200,111527465611576750140743753),(1201,1153060609002799292),(1202,262470492037476332793191841836),(1203,15237479035876762239014),(1204,1153060609606779061),(1205,972861642219094152),(1206,84122639433780),(1207,1139529467276443801),(1208,117661100007558),(1209,3416373),(1210,1153060609002676412),(1211,25692699239116721896177684),(1212,1535756613347213332),(1213,25692699239112873404039188),(1214,3136315825087020564500),(1215,119307279974472),(1216,99135754491495030840434705),(1217,29319845709414273399390228),(1218,3137857),(1219,3514709),(1220,1134990675491397717),(1221,1013428677844189334),(1222,3383655),(1223,1080995314088083621),(1224,8560307171481238175876),(1225,13208337187768711561257),(1226,1044959372122824868),(1227,38388006967746290587664416),(1228,115465033918152339079282710),(1229,76473745654672370307825840),(1230,562984041838854176),(1231,1153058409375523029),(1232,314473646385444452012183502896),(1233,9445854497302006898841),(1234,972894631594459269),(1235,38388007008281438160666684),(1236,4686035995257209241638),(1237,127558517137613),(1238,8855482114753982767310),(1239,136903425425460),(1240,170432825540646),(1241,226503556562976),(1242,999903581149773966),(1243,571990141380640800),(1244,4686035995257343541280),(1245,257509664014233394802250252296),(1246,257520848017045989606123896840),(1247,67707742001203571661652110),(1248,1387154318989631508),(1249,11879637126),(1250,9683608115389810435192078404053045376261799731220),(1251,7748766872050519959116362566647870),(1252,2271904730338006202848682145497134),(1253,10921215642752396894246),(1254,3468379744108309430294),(1255,1126036811544150194),(1256,3449175),(1257,3137879),(1258,1724930340168548422),(1259,3449161),(1260,63473212927221098099327446318045315116),(1261,257520848090832965900962103304),(1262,2695465),(1263,12618144956902162448454),(1264,3137847),(1265,4686022485557972975654),(1266,170430141087763),(1267,1139529467276443829),(1268,51509735027119074365772026651791638532),(1269,102767402575405634827206676),(1270,257515709381291302889053274120),(1271,9298240004618700030148),(1272,13208364209916567248966),(1273,3449129),(1274,1139529467275935891),(1275,1878069772278267964),(1276,1589839396126556220),(1277,169328817643556),(1278,34155733401264832295256072),(1279,2793801),(1280,240188780588241035893846229012),(1281,139100905914530),(1282,136354408882380),(1283,572025879736639541),(1284,1139538264241840292),(1285,170428463489062),(1286,972894631594926228),(1287,999894785526513806),(1288,2695479),(1289,170432825565222),(1290,95668787273862),(1291,109413085282471),(1292,99136086640974748803276808),(1293,312063119163649925662444254840028113439426925570457606),(1294,72846082459332233862955144),(1295,574472488588319747308102787092),(1296,15385147574503101579341),(1297,277331515939624790701357154348),(1298,8302030241950336450612),(1299,99136086609449551411879944),(1300,99136086640987943144570948),(1301,348491185451013131035177378317704030732294),(1302,114860497212360430753185852),(1303,1157562001888608368),(1304,77380587498732848476881044),(1305,7674638264415596716168),(1306,169883069726758),(1307,3481929),(1308,2292169806060397558485812705918984),(1309,8560239617486827618436),(1310,1878051627853185044),(1311,1139548159443697837),(1312,1139538264241578148),(1313,1531332180906229780),(1314,102767254974397362526109716),(1315,1720444882952634419),(1316,12544222866021097775172),(1317,7748497017140850126479068299509812),(1318,1720444884026613847),(1319,12618144956902162473030),(1320,1878068121400131637),(1321,972894631594008597),(1322,29319919505397767626555414),(1323,1044959372659425413),(1324,117661570228391),(1325,990895282853150867),(1326,136904701427878),(1327,314470925711973432398193434694),(1328,120960776315013),(1329,963862685744357416),(1330,945853788350218387),(1331,594278926303732231058777817224),(1332,594278926303732227210487120008),(1333,572025878662783014),(1334,7674638252319962153096),(1335,62870636563003480287985680),(1336,74357239914028594649227462),(1337,9076811514592278274246),(1338,3468402264857574031380),(1339,314470925933311840535187865622),(1340,108210298305266001851695142),(1341,8117414164280978440340),(1342,314470321470415540720478142508),(1343,1396143375027191815),(1344,124825428261900238379884582),(1345,13209409045030117236743),(1346,279807698323500495343442067494),(1347,21104030014092485154287791127778426921),(1348,15200626083974682902576),(1349,7748766872050630666602952947974206),(1350,9335065929974743187652),(1351,76472675441738631538278548),(1352,124257968619629),(1353,1153060609606951100),(1354,1035945576267300947),(1355,1080981565830127687),(1356,9076843046387410083975),(1357,119860593524862),(1358,314474553079800153584981114928),(1359,1080943083862237225),(1360,257522661221316978011508359190),(1361,4685968442362444513312),(1362,257517220870620737397615394824),(1363,131951059410985),(1364,1260136399559269761636302698350102545048977428),(1365,1080947483116707881),(1366,314470019275912684102266372134),(1367,9335065929974743187604),(1368,9445746396616224669791),(1369,1108016365787996358),(1370,7969952822021810364549),(1371,99136086640974748803473425),(1372,1720444885033402430),(1373,1589840493758890006),(1374,138004548583588),(1375,1400689310483333182),(1376,208924121587772),(1377,3210030734989714432004),(1378,972895730905170070),(1379,208915598639163),(1380,1121518367436087431),(1381,13208337187768711176199),(1382,210015244607582),(1383,210015244501051),(1384,990910129817288852),(1385,108312969494662),(1386,10920940888539839766533),(1387,940944446718709459338985570348),(1388,990910129817288885),(1389,972895727079120967),(1390,1720444884026376251),(1391,1819512527466668073),(1392,1531274456948449348),(1393,139104865722574),(1394,1139540462862303419),(1395,299483711570413504001314215422639848439828),(1396,1139548160517742780),(1397,42540427923886377474907663916414238882),(1398,1085481319381696648),(1399,1153060609002537147),(1400,77380144799410672119685280),(1401,2941239),(1402,122408425186410819356295234),(1403,1121517267924459668),(1404,1121517267924459673),(1405,1720506457818644542),(1406,609136625549340423124380074134),(1407,279256165601640470),(1408,74357498236005667501834374),(1409,38387232159428960533610504),(1410,29319919527918515347783700),(1411,69823657410009289765077124),(1412,8117490733720645304465),(1413,1589840495839526974),(1414,98967322140813),(1415,13577312605488242302993),(1416,12101960372664677203976),(1417,170431214927919),(1418,12102005474083973177412),(1419,117661570228375),(1420,1117012568382750917),(1421,1711436586065690677),(1422,68010157747887788702957702),(1423,8117490718327079862417),(1424,756688860172288040),(1425,619044376919506660841263349906),(1426,9335065929974743072916),(1427,314470925933343368481962795070),(1428,15680241429891131244592),(1429,18777597050402363529304283675741339692),(1430,1108009217821393049),(1431,1085495067304034468),(1432,609136020532996765652402487430),(1433,74357424381469331744276614),(1434,555392499129436203248796644688209918836798),(1435,14093884491596093440062),(1436,279807698175895011507852148768),(1437,4605276765716465124106420426129301742576713772),(1438,13614192579538177277990),(1439,61147003104704681136571173945312116802),(1440,756688860038086696),(1441,129757943226532),(1442,136905037242564),(1443,9076770979996407218326),(1444,136905171460193),(1445,14130714927699797540944),(1446,314470925970205327583498280968),(1447,9445872506202488479932),(1448,4612122917624860639254),(1449,1711436586065559597),(1450,169328817643540),(1451,990910679573217413),(1452,1139543212446990500),(1453,1544804497686716438),(1454,8191327264457945718919),(1455,9445746397716005191833),(1456,136904700715105),(1457,115461603292147132962422846),(1458,9445854485756463775897),(1459,7969952794534355320968),(1460,8302034753247350751377),(1461,76473450434700800018350225),(1462,15680200877151237996552),(1463,571990141582049302),(1464,131957436039345),(1465,72844237712862870622011528),(1466,609139043437913678975786860679),(1467,17614238568164834107939210088591933458),(1468,210015244755038),(1469,972861642084778007),(1470,8523368657784919343254),(1471,28318010474431262616013807024589004685117711499268),(1472,2576128491667288936085707345477676),(1473,1950091627557437460),(1474,279256165601509398),(1475,119989023840511190087385094),(1476,314468809833471633322033012780),(1477,1121528813937500375),(1478,9445854497302006997205),(1479,75264192600716641195188359),(1480,1153058409979633880),(1481,140754200355032),(1482,8707908162161353261224),(1483,8302007727800557535380),(1484,9076798002144061571207),(1485,999917878962151559),(1486,1062977070576410805),(1487,1153045214564942040),(1488,8707908162161957306536),(1489,74357129229057803783684231),(1490,170432825540630),(1491,170432825565206),(1492,139102651064473),(1493,9445854492353130815685),(1494,8302034736750447935623),(1495,986407079945396372),(1496,1130525566757953671),(1497,9445746396616225063065),(1498,990910679572709523),(1499,238048428654640),(1500,127006747730084),(1501,1013428677710069908),(1502,9335174030110970544343),(1503,1135039063399170237),(1504,34714098371530974360876913147404806476809793323014),(1505,8302034753247350751385),(1506,9335115471767049961634),(1507,15089819494550180372486),(1508,119860593524888),(1509,1153045214430691536),(1510,14564368470),(1511,972861642084778119),(1512,136903760986196),(1513,15385147558008279416877),(1514,1121528263174127700),(1515,1520400215522285977201951128840547079611042661849316343814),(1516,1139538264241643693),(1517,572024229797994543),(1518,127558852313197),(1519,31435871731117794428895239),(1520,12544348973408069525524),(1521,1585320401322975249),(1522,131406002446470),(1523,74357498236005668575559814),(1524,5030592227205892279388511973056533),(1525,15385156568508619440178),(1526,136905037242437),(1527,136349710721158),(1528,1945624866401779772),(1529,252559716987521837668862312452),(1530,32038969473756369778688004),(1531,9187528005079620517959),(1532,2150158272886700134584118252052486),(1533,6247145584145743035067464222392326),(1534,222108462866476),(1535,2576145827361938038853907807453232),(1536,111225344864159682557190192),(1537,29319808824936074953621524),(1538,14093884489946423287870),(1539,136905774579814),(1540,262470492037476332790507159556),(1541,139103053660312),(1542,1819512527802212393),(1543,14906410421716219404320),(1544,99135754568063921825587268),(1545,13208364209916566986790),(1546,67103352950413652806238343),(1547,549710667369995814319500083332),(1548,245138425051357206955090681877),(1549,8560329705974398263431),(1550,234199826416320516),(1551,119687567288493311217205314),(1552,8744770122914773704864),(1553,2150158272886700121074969509773318),(1554,8707881132868618190980),(1555,117661570228361),(1556,9076870068535266394247),(1557,609138438938087858917432672390),(1558,1396172513494868009),(1559,14093884498193834369086),(1560,2535581007852476998544656895000622),(1561,508960090515554321),(1562,99135754595085519656919108),(1563,95668787273879),(1564,6896247072506069346554818867683349),(1565,999908530361467015),(1566,28082517539450735777513540268975530050),(1567,534850247008244319655849689222),(1568,11806154924345126027285),(1569,1842030525804879918),(1570,124826276812127629019258942),(1571,169878707732528),(1572,2150190453584401461496005454520324),(1573,1319612968828518444),(1574,130881457452319483045068838),(1575,1121518367435964569),(1576,4686036006804967145525),(1577,106390158108042179981795401),(1578,972894631594852505),(1579,170436315299878),(1580,210560637960240),(1581,38388006967746290587762736),(1582,126457663250575),(1583,14093884498193834369118),(1584,13577312605488242360365),(1585,2576173060833581340692398989738050),(1586,69288524561551898551211666176337264660),(1587,12986944723789992796192),(1588,262474118076930293647676858374),(1589,61147003104703472210778589161245392944),(1590,12101532538946816909380),(1591,1819524075560099884),(1592,945894393560867997995703517246),(1593,15385147574503235821645),(1594,116561924366483),(1595,8117540287059636330629),(1596,972861642084851847),(1597,5030582326404701661611419736121365),(1598,13208422760010325221414),(1599,124825428261900238379884585),(1600,846764701211852893),(1601,14647106643978392584196),(1602,1783483730783223852),(1603,15975159623998274682921),(1604,111230030337156604477898832),(1605,210015244730478),(1606,1010196854899861889354893475906),(1607,208915598762037),(1608,115457101710114251841454119),(1609,14093884481147914051617),(1610,1819512526996881452),(1611,2150158273491421285300415744196626),(1612,10920940892388331790341),(1613,227056332455986),(1614,1387137825308483604),(1615,8276168942867201469388755357417534),(1616,37726427255218218923819748748294928732881879736326),(1617,14093884491595489198127),(1618,421971238626495623837709520239032994414596),(1619,3763581683684949934084),(1620,7305658333200229924999),(1621,139103052759112),(1622,69287733488148979809861342941117825030),(1623,1711436585126035507),(1624,918828891648401543),(1625,140706710845975469258291614408152939226410013366013952913335197717),(1626,1441185969176182829),(1627,10921089541962830520358),(1628,1540278906820018195),(1629,99135754523020228232028167),(1630,13208364209916567142441),(1631,9445872508950931865769),(1632,132506990731460),(1633,9335119953376042066052),(1634,13577312604388730732585),(1635,59542732931841175828447252),(1636,2150173131189928839054456693186604),(1637,1135026966690889852),(1638,1035947774888738918),(1639,981897982156111924),(1640,981897982156013608),(1641,1711436585126035509),(1642,114859316620739711664037924),(1643,53175366976981385380365088319374245894),(1644,1819512527668027438),(1645,1540278906820042759),(1647,6494042131851214160008),(1648,1008890439170834528),(1649,76472675441733133845823633),(1650,1747420847360221188),(1651,51177002005961792527327099047978901510),(1652,8191345248616261517459),(1653,77380587593332082768945314),(1654,756661368086126632),(1655,14093884496544566591535),(1656,38091802664553436955885051710210602767118512570374),(1657,9335137992517053178016),(1658,13577375657532561621039),(1659,1135000021944164437),(1660,77379369905527145282633840),(1661,63473212919793457863606151971569352748),(1662,75264155684703894810968198),(1663,609139043437913678974176051366),(1664,462801633109047799366691617327193744621574),(1665,1139538264241578153),(1666,136349710737540),(1667,74357830281905344559308966),(1668,136354543149262),(1669,1117016417277452433),(1670,1117016417613070540),(1671,572010484829167638),(1672,1139543212043870372),(1673,1139541010336301218),(1674,8191151602079091572878),(1675,17614096576441723353657453712809058310),(1676,9298240004618699767972),(1677,2150175607069896720337864199553028),(1678,56660493513272687749864098435200262210),(1679,3023169),(1680,9076843046387410321519),(1681,7748489605220487460358430080843838),(1682,103065612104101949751353417),(1683,10323037393357477869347855257266026433221478236180),(1684,13208377720715449483311),(1685,123709890871443),(1686,202864056467488),(1687,810727104273874977),(1688,314470925970250367428062683204),(1689,68009789024702986265403524),(1690,9150657044827889516646),(1692,1384500),(1693,76171182117836391183908996),(1694,3800421137435081228295),(1695,633901773859746845223575756969),(1696,1153060607929073880),(1697,12080980020),(1698,38387232159450403762200638),(1699,74357830281905344559440047),(1700,9335065932723052249140),(1701,990912325283381388),(1702,4686035992510108131401),(1703,9150630004536279687270),(1704,8782446785206923015799314571214854),(1705,16711491710),(1706,138555176591484),(1707,84122774044798),(1708,1121524411662123080),(1711,170435509895190),(1712,4549814822133498157920186015745548731786870790),(1713,21103786620225480697436294949256937516),(1714,2535563671855448907461402672087084),(1715,314470925970277394523921989705),(1716,9150670551779823460556),(1717,136904231428192),(1718,1044962118283944007),(1719,11601851327381153386172213188550924473868577030150),(1721,11601806712279461648088390369100055840098214887430),(1722,1441214009675595793)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2595842,get4 s2595842 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2595842 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x233463d8bd710fd 0x219c67b81b11456 0x1f5c0aa8459039e 0x34e468780f301ea) (w 0x93c3e14bd78402 0x108a167c2cf1406 0x15941678aef049e 0x5545f4424f8a82)) (q (w 0x1e42628d0f01e2 0x233461987b50fae 0x116440481cf049e 0x1274244878105c2) (w 0xb3e1008cf717ae 0x66c26583c31675 0x354448a87310586 0x10043888707127e))) (q (q (w 0x1e0412788cd059e 0x2f5c236849d0912 0x343c17080f501e6 0x20244338cf70362) (w 0x80412c8459039e 0x73e46a83e31a72 0x33dc0e786351ad5 0x3d4611855e8403)) (q (w 0x6c406788830b1e 0x21bc51784a3094e 0x12a41f18d390c0a 0xb3e0e78cf70402) (w 0x1a5c1088a1b0d89 0xd6c69386550d1e 0xc441868045183e 0x2aa412c81b1078e)))) (q (q (q (w 0x129c30284a3145e 0x33dc10084a910de 0xb3c1f18d39039e 0x271410084a91106) (w 0x129c1678883078e 0x18144378a2f0946 0x33dc10084a907c6 0xa743ea4045839e)) (q (w 0xb3e14e81ce8423 0x108e38e86cd174d 0x34e4022845991ca 0x1b146788b348abf) (w 0xf1c6b38b4d16fe 0x1ac5e3825907c6 0x1407986450cca 0x114619855f01ea))) (q (q (w 0x3440d882e10402 0x1b3447e458f9a72 0x1c4416182bd0046 0x96420189771472) (w 0x19961008d671ae6 0x2dfc32f86590d89 0x154c5a446598622 0x2cdc65687968cbf)) (q (w 0xb8412c83e30d2f 0x1f542c787c68f87 0x33dc16781cf0c66 0xb3c33287d48b1f) (w 0x3cc67b81cf0c66 0x157c07a858f008a 0xf8c0d88d39000a 0x19941858bb88ccb))))) (q (q (q (q (w 0x359c3e78d7302f2 0x80469c81b107c6 0x3cc07a8005008a 0x18cc16787d50abe) (w 0x19962c78cf7039e 0x32b45a4879715f5 0x1f0c3e788fd800a 0xb3c3ea858f0cca)) (q (w 0x73c31983e305c2 0x14022820119ee 0x3cc07a8d3904b2 0x1160e78d530abe) (w 0x1954608884f0995 0x24fc0118a370e62 0x100c4be8a390e1a 0x280407980f507c6))) (q (q (w 0x146804201878e 0x1cbc49f83950abf 0x300c1e384d10e62 0x280c575458f87c6) (w 0x1f543e785e30fee 0xc845fb829d0f7a 0xffc20f894d08da 0x1b14365893f1232)) (q (w 0x19961f18417174e 0x2c7409c82d51961 0x2f242fe81250c3e 0x12540ac8cf316d6) (w 0xdb414e87cd0faa 0x3c407a8bc706b6 0x128400280cd0cca 0x33dc02284ad095e)))) (q (q (q (w 0x19960e78d390952 0x108e66d80f50845 0x33c1f186651846 0x34e425684af000a) (w 0x1fde6a087cc8ccb 0x33dc3328925053a 0x12a42508045039e 0xffc1df86ae8ccb)) (q (w 0x1c1c376834d138b 0x139e22784e69403 0x199425480050cc1 0x21dc65584e28cc3) (w 0x198449287f702aa 0x11467b84a10952 0x12543de8cea8cc3 0x141c5f586ae8ccb))) (q (q (w 0xffc1a689c706e2 0x28dc3a4879d1426 0x1c6448c86cd127e 0x3514399871d0e2a) (w 0xf8c33287cf064e 0x1f343ea80050c0a 0x96433082e1053a 0x34e467b81cf008a)) (q (w 0xdc41858cf886e3 0xa743e684950c0a 0x1f1c67b81cf008a 0xe6a1b8c1cf053a) (w 0x1434a439b8af6 0x1f1a1b8c3710cc2 0x73c1b88665853a 0x93c6058a2a86e3)))))) (q (q (q (q (q (w 0x1f5468780f5049f 0x33dc0d882cf0f7a 0x34e400280cf008a 0x17ba330c3710cc2) (w 0x114c3e785e30a7a 0x1f1c26284171ace 0xfe41b88661059e 0xdc602281cf07c6)) (q (w 0x19860028c231add 0xc4c07a80f30832 0x34e41f184af095a 0x141b88cf70c0a) (w 0x18c42838a128d2b 0x17e4366879d0e06 0x198438e87151232 0x141e1938d450e66))) (q (q (w 0x25dc15d849515d5 0x1ef43308c230642 0x329a318c2590f9a 0x19864bb89030622) (w 0x5644ba8cf31791 0x17e433082bb092a 0x191439246af88aa 0x100c200847d0056)) (q (w 0x1c54360893f04ee 0xd6419187330e3a 0x1f3c2f186af0c62 0x11467b860507c6) (w 0x73c2a287cd06e2 0x9643c180f301ea 0x3cc2838d3905c2 0x964170878301ea)))) (q (q (q (w 0xdc469c83e30faa 0xd6634a82cf000a 0x1f1a23eccad0e29 0x3502167c359059e) (w 0xa743e743598942 0x17bc14e84528a0f 0x8442a285070bc6 0x11420b83f9187a)) (q (w 0xb3c26281cf000a 0x141e47e88788423 0xb84254825907c6 0x18c668780f301ea) (w 0x1e5c5098c910e65 0x6c405d86c50e2a 0x844254800506e2 0xb3c68780f505c2))) (q (q (w 0xb3c10886311a72 0x8461b881cf1a72 0x154c114805d0a2d 0x72452e851b19fa) (w 0xc2c5a284fd0ade 0x178c1f184170806 0x2fca167c4ef0a7a 0x1db400f8a1319ea)) (q (w 0x1c342ac831f0d9a 0x13f427d8a090e22 0x1f343e784ef059e 0x150c6b9829d02f2) (w 0xe6c3c180f501e6 0x6c41f183f90d2a 0x16741b88cf7039e 0x34e4170800504b2))))) (q (q (q (q (w 0x3cc32c46318422 0x359c687820101ea 0xf8c31884a9078e 0x34e410883710362) (w 0x31c43e74631800a 0xa742a185ef0bc6 0x249465687450f2e 0xc4c07a80f30832)) (q (w 0x33dc0e7860507c6 0x9641088371008a 0x18c400282e11a72 0x35641b388788cb3) (w 0x249407a80f30d2e 0x73c1f186590f06 0x9641088371008a 0x18c400282e11a72))) (q (q (w 0x3cc3e18506808b 0x1142548d0f01ea 0x96417080050c62 0x34e41f183710422) (w 0x1160e78d53039e 0xc7a108c1791489 0x2ee45048cfd0016 0x32921b8c1790322)) (q (w 0x3d469e450782fa 0x2634313841a8c63 0x277a313c8f511de 0x1adc2fc88ef192e) (w 0xf8c13a89770cc2 0x10045bb84028cb3 0x1afc477898713be 0x141a330c3e30d6e)))) (q (q (q (w 0x1c4438386cd0552 0x1a564bc84008553 0x9dc0be8ca70551 0x96438886c104ea) (w 0x65c19487088553 0x64419087088d2f 0x2f22357c51b0a32 0x1392381c1e90b2e)) (q (w 0x283a392c3a5073a 0x1e0e2cb83ab075e 0x8a411589bf14b9 0x26023e1c599044a) (w 0x349420047f78792 0x1a451348fd87c6 0x20e46b388409207 0x1e0c3e149799076))) (q (q (w 0x271e5f28b008f87 0xc8450dc19114b9 0x291617d8c229473 0xffa554c2091405) (w 0x2bae236861717da 0x273257dc5fd0c3d 0x259258ec0f5032e 0x330c27e4b3b8b06)) (q (w 0x16c28f4b4d89f2 0x2dde67f851e96d7 0x16f25bfc527116d 0x164454d4bd78ad6) (w 0x15b62b681e897d3 0xa7a519c24b1465 0x168445149219242 0x248649085ee97d7))))))) (q (q (q (q (q (q (w 0x2d125f6c985148d 0x1a0e29f84ef0d06 0x17342e78ba11525 0x2e8629f86330aca) (w 0x2c4c4f282db02d1 0x5ec0be86cd185a 0xf8c20086950e22 0xdba5fbc19904b2)) (q (w 0x12a43658b350e6e 0x2f1c44182e11426 0x18c45fb80d1019e 0x21ec43c82590332) (w 0x11b41f180051242 0xfe42b285210d06 0x20cc29f86331742 0x2e540fb84fa86df))) (q (q (w 0x17f424486209243 0x20641b7887e97ef 0x97412d819486df 0xb7453e41958b8e) (w 0x2fa12ec62d0c52 0x6e43ff4c03864e 0x1b7449f8a3705e2 0x277c38e87150e32)) (q (w 0x213c59a83231362 0x19645e382e107fa 0x2c7468780f31806 0x19661f184a904b2) (w 0x26c42bc81910a39 0x277c523862f0642 0x1c1c36688ef122a 0x2cd617084a90e22)))) (q (q (q (w 0x190a61ec221137d 0x2445b946438a7e 0xb8432e81510f62 0x280c09a88bb0952) (w 0x197615d846d0ffa 0x100438886c116a9 0x1fec1394b7387c6 0x140427581790a1e)) (q (w 0x236c10b47fb89f2 0x1c1c36688ef131a 0x1fec18583ff0e22 0x6643188bc70eca) (w 0x15942ce83e304b2 0x1415d853f08da 0x14ac1938b731806 0x114c08b81150cba))) (q (q (w 0x17bc2368417098a 0x190c15d86330a7e 0x189c383421787f2 0x1fec18583ff115e) (w 0x14ac19382590332 0x85c14f844f1146 0x1484341846d07c6 0x2e8429f85ef0aca)) (q (w 0xfe432182bb0c66 0x20e46018846842f 0x85c41d829f089e 0x14845d086830bde) (w 0xdbc1fc85650a7e 0xe7c0a242178c66 0x33442ca809b0b6a 0x4bc24e84891406))))) (q (q (q (q (w 0x17bc14f8115021a 0x14fc2908ba10c86 0x18cc10b87df0aca 0xc8c2c5421787f2) (w 0x24fc3ff883086df 0x162e38c8a370e2a 0x276210bc2170541 0x1aec64e847508de)) (q (w 0x170c2a8465d8952 0x1dfa32ec65d04ea 0x14cc5a14683993a 0x12a46498b048ff7) (w 0xf8c2008707122a 0x1b0413c86950fff 0x20c61f184010e22 0x187c2ac85f11341))) (q (q (w 0x23bc02749a18c46 0x9524eccbc70d4e 0x87605980ab043a 0x358a582c65119b1) (w 0x1b541784b438b06 0x31c62ff8d1296e7 0x1b120b6c56f02d9 0x2d243e74c7b995a)) (q (w 0x141a648c5790af6 0x1c1c02686cd1936 0x1aec53a87ff0e22 0x187c23684011062) (w 0x12a41f182bb057a 0xbc44a985f1000a 0x3cc65686d50f2e 0x9641708d0f01ea)))) (q (q (q (w 0x8fc00284a907c6 0x2c72283c81910fa 0x17c42d047ff84b2 0x1e5c17889530576) (w 0x2c740798cad0daa 0xb8412c83e30f8a 0x21f443b823f06b2 0x220c2838005124a)) (q (w 0xcca1acc819042e 0x30b44ef862f0b02 0x1bac47a88ef122a 0x2c741788bc70da6) (w 0x284a199c25905c2 0x160c0c9862f13c2 0xb8458e865119b2 0x33c06883e304da))) (q (q (w 0xccc43d84a9000a 0x141f1887d047e 0x2cda136c8190952 0xab2199cc2d13c2) (w 0x138c1d982e10942 0x58c27485290af6 0x1f1c6558879047e 0x2e4c40c887d10ee)) (q (w 0x85c1ac826d124a 0x1f0c5a4426d9106 0x169c1b9880686b3 0xc427e45078f4e) (w 0x53c1ac46eb8066 0xd62492c7cf1063 0xccc078887902aa 0x105c3e382e11a1e)))))) (q (q (q (q (q (w 0x21f440c84a90c6a 0x178c1908b008667 0x65c451870909de 0x207c020863101ea) (w 0x18d4199887694eb 0x20cc10b888304da 0xcce00589c684db 0x24fc201830b169a)) (q (w 0x2d242bc87a70ed2 0x105c2f1853509de 0x324e1e3852d07c6 0x1d9c47788d91175) (w 0x1b0464e4c9b87c6 0x11d4237871d100e 0x181421788d90afa 0x22ec652c00507c6))) (q (q (w 0x324c64d85ad0b56 0x234429683c7047e 0x213c2a78a509927 0x30441a68bc71832) (w 0x1cdc26583fd1976 0x1da43b5877113ae 0xf8c5a485790f4e 0x30661e3852d000a)) (q (w 0xc9c46c83fd11e1 0x23c61e383e3085e 0x23442968c191176 0x4343e14c199926) (w 0x2e4c5a4845302aa 0x324e20b83f9098a 0x18c43848d170805 0xf8c12c81991a3a)))) (q (q (q (w 0x232445d8c9b864e 0x14b425184a710de 0x2f1c6b04ca7878e 0xf8c12c8d1d0c62) (w 0x22ec655c005019e 0x329c25184a71192 0x234429683c71926 0xa7a60cc82d1832)) (q (w 0x2e4a649cb93089e 0x324c4574ca7889e 0x113c5d94cad9832 0x187c63886229767) (w 0x3cc5824c719406 0x96447980f504ea 0x1b0449f84030622 0xf8c20d871d0e2a))) (q (q (w 0x23ce19388c910de 0x23cc2508b650fb5 0x204424a8c710412 0x32b445d8c19115e) (w 0x4643538cb691e7 0x273420d80f10e3a 0x138c12c81990942 0x1f6c2278163092a)) (q (w 0x8fc19388f3019a 0x234445d88af0a5a 0x23ce6568c1907c6 0x28020cac3110329) (w 0x23cc4164b059846 0x2d962298b9291e7 0x2e4c086811506b1 0xfe45b284171833))))) (q (q (q (q (w 0x17c41cc4cad882e 0x3274104825d0cba 0x11bc360879d18e2 0x1c7448c846d08ea) (w 0x22d419388d90d76 0x12a41f18805117a 0xe5464e896484bb 0xc4432843998d82)) (q (w 0x80458e8cd901e6 0x82412c86591a1e 0x11b445887fd18e2 0x97447e852d1ace) (w 0x32b41f184a9000a 0x1b141c68cf08403 0x3cc50986c71ade 0x1abc0c8832100be))) (q (q (w 0x29d43e1851b0a32 0x114c086811504b2 0x178c5c9853509de 0xf8c20b83f90a06) (w 0x141a12ec8a510aa 0x1c34360876d193a 0x23fa283c23f0e22 0x141c284465d98b2)) (q (w 0x15ec1cd84af095a 0x97453ac8a30a0f 0x22a442a88a50a5a 0xf8c47986050402) (w 0x7a42ba86228403 0xc7c5a6425d9406 0x80262cc00b0aeb 0x342ba4cad9926)))) (q (q (q (w 0x33141a184029963 0x23bc3b689870836 0x1a0c35b86bd0d7e 0x2fac30d82bb0ab2) (w 0x22c442c852d07c6 0x212c4b088b08687 0x1f3a341c54b0a9a 0x8fc34180050a0e)) (q (w 0xf8c30287d50a5a 0x119c38e4507898a 0x22d446c82590332 0x254c678879688cf) (w 0x160415485f10806 0x82415680f30686 0x31c412c82e10f8a 0x1ffc341839b0ffa))) (q (q (w 0x1284233852d047e 0x2ecc00284e30766 0x1254283844f02c6 0x2d7a1a1c4c507c6) (w 0x32b41a145078942 0x2d92100c8f30402 0x32821a1c41707f2 0xca449f83ff04b2)) (q (w 0x314c52f87310e5e 0x30f24b0c00507c6 0x17c3638a150752 0x4543e1851b0a32) (w 0x2e4c29a84ef021a 0x4561a185e3082e 0xf8c45484a908cd 0xca42c589de8687)))))))) (q (q (q (q (q (q (q (w 0x1b3c1048bc719b2 0x11bc6388d3106b6 0x1ff423683fd08ea 0x141f18d6712c2) (w 0x162e296823f0d06 0x96431386311609 0xe6c25784ad14bf 0x1a0c2c588a3064e)) (q (w 0x4541a1852d047e 0x33c479860507c6 0x324c08ac201000a 0x1e9c31387668b17) (w 0x12840ac84e50766 0x1254193857b0736 0xf8c3ea87cf0a5a 0x119c24a85068c4f))) (q (q (w 0x1dd42f8861a88cf 0xbc408f86d30ab2 0xb84368820919b2 0x2f1c3288c7104b2) (w 0x12841cd87ff0ffa 0x58c5d984e30766 0x33c06883e3092a 0x8fc341844f000a)) (q (w 0x189c22784670a5a 0xf8c10081150b16 0x306440f411591e6 0x47e3df8ca7082e) (w 0x1284227849516bd 0x149c6b3839b103e 0x209c3df811f1042 0x4561f188f3022a)))) (q (q (q (w 0x55430c80e10dbd 0xc2c5a28b4d09fa 0x1da449f840315d6 0x13bc5a485790f4e) (w 0x181451783e30a6a 0x16b208fc635115e 0x1c643b68c01194a 0x8fc29683e311b2)) (q (w 0x128c64d4201878e 0x47c45d8201094e 0x14b4464886f0fb6 0x22bc3028a2f078e) (w 0x30445fc411f8c6a 0xff423a846f1976 0x325c0328a268403 0x132c25384a31846))) (q (q (w 0x275c39b820107fe 0x1da43b58771127e 0x33c1e3852d07c6 0x15f42518caa88cf) (w 0x15e45a488bb11e2 0xf1c08f84671802 0x21bc464852d047e 0x18d43028a2f115e)) (q (w 0xd640788d0e823f 0x22a4283c41702aa 0x47c31a87d50686 0xb8c1cc4343822a) (w 0xab43b9876705ba 0x12a411f852d1802 0x24545664399878e 0x14b460083990ece))))) (q (q (q (q (w 0x19621ccc4a9047e 0x160c2c086cf19b2 0x11d423783990a96 0x14221ccc00511fa) (w 0x24fc48a8395149a 0x162e1f187690ece 0x100c03188170e21 0x20418581790166)) (q (w 0x13ec5ca892102c2 0xecc2ac87af168a 0x162c3d385a7161e 0x8fc296860507c6) (w 0x13bc29a88a510aa 0x8440e0458b8732 0x1c7438a86a7127e 0x26fc1108a0e8423))) (q (q (w 0x189e1d483a502aa 0x644108841f01e2 0x146c190805f0d8e 0x1f342c585790a32) (w 0x105c2f1853509de 0x47c1cc823f0a5a 0xbc2108c3e30c6a 0x84453a458b9a3e)) (q (w 0xf8c1cc8855114a 0x14b408f86350c0a 0x1bb40bd89d88423 0x1604403835b0dee) (w 0x16b423a846f0402 0xf8c23389610f4e 0x1411f852d0c0a 0x257c4254201878e)))) (q (q (q (w 0x14b42548201159a 0x16045444201847e 0x2e521cac3b7072a 0xefc2ac880703d6) (w 0x8fc29687a70b4e 0x2454170862e8733 0x1430283990ece 0xede296823f072a)) (q (w 0x28040e280651845 0x106c38e88ef0d4e 0x146428d83210322 0x18141f183b70af2) (w 0xe541008005019e 0x196277852d047e 0xc841a3885114b9 0x27443b6841b0f4e))) (q (q (w 0x1e7c3cc879b0d4e 0xd1e11f852d149a 0x64420d816f0e39 0x15e428c851b0642) (w 0x14d42778065068e 0xf8c1cd88a30bc6 0x19610088a50a5a 0x1b7400283e31965)) (q (w 0x1d9c47787730d4e 0xd1e20c8ba682df 0xd1c1dbc3bf0699 0x1b344eb816f061a) (w 0x13bc1cc87730ed6 0x229400286050a6a 0x12b4296823f072a 0xd0c108820100ca)))))) (q (q (q (q (q (w 0x5be08a811f0c6a 0x18141f1832714bd 0x229400280cf0a5a 0x1b1c3898626868f) (w 0x146c190805f0322 0x13bc0b785790a32 0xd1c45185e30a6a 0x1f341ca8065095a)) (q (w 0x14b411f82110402 0xf8c20b811f0686 0x20b2032c1150c6a 0x336208fc81f0a0e) (w 0x47c410416f846a 0x18d43df8527023f 0x8460328115104e 0x1efc1088d67023d))) (q (q (w 0x18d440f882d07c6 0x1960328827022a 0x1e9c3b3898d1979 0x85c0328846822b) (w 0xb845ff411f84da 0x12a411f8b490af2 0x210429684c512f2 0x2774400421187c6)) (q (w 0xd1e0108c990687 0x324a1ccc49518e1 0x204c10888390c6a 0x1244483446780ca) (w 0x113c31a84e909ce 0xecc08a449182ba 0x20ec3c587c10922 0x84441c84670f2a)))) (q (q (q (w 0x2104409852d023e 0x19610b826d00ca 0x45630c82d51729 0xbda08fc57d1655) (w 0x9ca108c151128e 0x2fb4489426d82f6 0x141e032887e88cf 0x309230cc0650541)) (q (w 0x21604481fd010a 0x226064846907ed 0x24544b98a4704e9 0x32617886d30daa) (w 0x9641708c4704e9 0x189e036886888d3 0x30aa32cc0f50d2d 0x1a5e04d80970456))) (q (q (w 0x2bf222dc2fb08b5 0xbf464b46df8bce 0x1ffe2a48c308e27 0x47a40bc0f517bd) (w 0x88c34b411f8a96 0x1a5e29389048447 0x327a1cdc5270735 0x212c63542fd85fa)) (q (w 0xbee17d8cf09097 0xbf2428c0d719d1 0x144c03242fd959a 0x23ce14d87be91e3) (w 0x24162b28b9d1525 0x2382490c14f1561 0x2cdc556879f0b8e 0xa6c3e348e18af6))))) (q (q (q (q (w 0x9fc3fd494780ca 0x25861fc85650c86 0x1f346018b910f9d 0xa6c229c41708a6) (w 0xab24bcc3f90c66 0xf1c296823f1922 0xb843e687d50952 0xefc0338c0893b3)) (q (w 0x12a45b08bfe9403 0x21b40278a44949b 0x1d9c36686a711de 0x2912027c3e30ee6) (w 0x23d4477886d19b6 0x33141a581c70d3a 0x13f42ac8179009e 0x14b41f1830b09f2))) (q (q (w 0x212c202404f847e 0x2634522893f0ece 0x144425680f30e8a 0x205c593857b14ee) (w 0x27621a5c199064e 0x1d12425c9790536 0x2404287846d147a 0x14ac2ea84eb0616)) (q (w 0x13ec2808199064e 0x190c14d827f0f9e 0xfe44b0853f0aca 0x145a3a2c84b0c6a) (w 0x15e428d85190442 0xe6431189a10ade 0x1f1407882d3092a 0x1ef4277863505c2)))) (q (q (q (w 0x14d414d823f0a5a 0xf443d049618bc6 0x15642b787791792 0x172c0ac862309ca) (w 0x12b402782d3092a 0x8fc1ca89610942 0xa6c3e887d50a5a 0x18d4170853509de)) (q (w 0xd2a027c7451096 0x1f3c296823f072a 0x141f187d10faa 0xbf4399434b85c2) (w 0x3cc47789150caa 0xbc43e286d301ea 0xa6c1a5496185c2 0x212c2628745009e))) (q (q (w 0x14ac45a404f8c0a 0x13c479434b8a5a 0x13e03288f1128e 0x17fc2b646658cca) (w 0x15b6501861f0c46 0x140d88633049d 0x354c027424f8f7a 0x34fc12485bc8e8b)) (q (w 0x1d0c26b814a9097 0x146c54c805d0452 0x69c0488cfd14ba 0x135e0af84ef0bc6) (w 0x1f5429389250b1d 0x3c407a80f3049e 0x1f443e684a91a1e 0x1d1420b829d0f82))))))) (q (q (q (q (q (q (w 0x2ee22c7c04f0cca 0x1d0e1f18b351486 0x294425487971599 0x153c2a6883d114a) (w 0x1d141f1858f008a 0xaec663454d809e 0xfe42b28643168a 0x284c1b882768b1f)) (q (w 0xb3c38886cd0d82 0x1f3c12c84ef0b1e 0x105c1fc829d0f82 0x11b448842cf87c6) (w 0x1afc1858987197e 0x190c15d827512ee 0xfe43e087d504b2 0x114167852707c6))) (q (q (w 0x153431a829d0fa2 0x13c33285430e8a 0x146a027c04f0532 0x284c07881910f86) (w 0xb3e27785e3174e 0x1f5a1b8c4b71a19 0x14146a7454d809e 0x284c31783210322)) (q (w 0x11f4362879713be 0x149443383e30176 0x3d425482e104b2 0x188205dcd0f01e6) (w 0x1594688846d0baa 0x149c19388cd0d76 0xaec0bc8743116e 0x2ec330827504ee)))) (q (q (q (w 0x6c44338d0f01e6 0x96446081cf0a4a 0x210c45588d5009e 0x189205dc04f0c32) (w 0xc4c3e2447d8c6e 0xec573431385c2 0x13bc1fc8bb91412 0x35cc1868c628a0b)) (q (w 0x14140bc897d0d2a 0x3cc12c81b107c6 0x22dc302831301ea 0x219c46a887f0a4e) (w 0x131446081cf0a4a 0x210c24a847d119a 0x186405d854d02ba 0xe9c58b40bb809e))) (q (q (w 0x13bc59a89ea8627 0x22dc2b2853307c6 0x2ec14b88291806 0x22ac46a854d10fe) (w 0x4843134297809e 0xb4c09d802d0232 0x2ec47e846d01c6 0x3c41fc841708a2)) (q (w 0x30cc3da815b1a1e 0x15341708297119a 0x2354455887f0952 0x31343834297809e) (w 0x4a405d45058e22 0x4a602788cd052e 0x712287caf30a1d 0x27441448733068a))))) (q (q (q (q (w 0x1e5c3cc86a705f6 0x29142fc89530f3e 0x1f1407a80f307c6 0x38c279428985c2) (w 0xa9e03382a685f7 0x148c28e85d305f5 0x17c414685790322 0x254c523862f0642)) (q (w 0x1b3447789150e66 0xa2420187110e0e 0xe5417088c107c6 0x153443f852d047e) (w 0xa5c09488b709de 0xa2602780bb11aa 0x195451b83b706b5 0x2a9420180670e1a))) (q (q (w 0x3cc07a8419148a 0x1b121a2c52d07c6 0xefc15343b798ca 0x14743f682fa854f) (w 0x107c31583210af2 0x100c38388ef122a 0x170c0c88197148a 0x21b4147829304ae)) (q (w 0xa242568345076e 0x23041f18605116e 0xa5c26282e110ce 0x14b411f83950176) (w 0x13c46a887f0252 0xd1414a42898a9a 0xc9c1cd8199095a 0x219c46083e30512)))) (q (q (q (w 0x14b411f839505c2 0x13c46a887f0252 0xd3450083528253 0x24dc3eb42898a5a) (w 0x13c05d8129052b 0x2ee29481c0809f 0xbca094c125028d 0x18cc229429788ce)) (q (w 0x8fc2968a4c85f7 0xb843e782fb0faa 0x1f1c3df87db1806 0x17ba17dc7cd07f2) (w 0x6644fe43459742 0xbec14d8064876f 0x85c10088cc85f7 0x20a402788430a0e))) (q (q (w 0x12741c3813e8403 0x14cc27784f9063e 0x159443f8c03116e 0x55416980cd07f2) (w 0x3d41358c1d003e 0x12a417087c5009e 0xd5c4ee8c98842f 0x8fc43f83c70a5a)) (q (w 0xa40108217119a 0xb843e280f5183a 0x12a43eb820104d6 0xbec41488ab11aa) (w 0xd0c0e34201809e 0xf344a28d74842f 0x1cc08c42fb82a2 0x4fc69984e48687)))))) (q (q (q (q (q (w 0x15bc5e48159097a 0x28c4311818b031a 0x18d424a82d30b96 0x6642958aa088a7) (w 0x13c066845288cf 0x19414d80650402 0x114e68a8a0e80cb 0x13a427183d506e1)) (q (w 0x5641b884e489e7 0x141e03282a489cb 0x1c64366874914f1 0xf443c0454d8e3a) (w 0x6342b7808b09ca 0x76c5188623027e 0x12541cc82d30b96 0x3340ae86191012))) (q (q (w 0x141c0328201009e 0xd5c2fc89c489cb 0x24fc48a86f50c5a 0x326434f869d0d4a) (w 0x1f1456180290042 0x163e296839507c6 0x1b22042c5710109 0xa3c66286258eda)) (q (w 0x13fc12b83cb0ab2 0xdc56182850f6a 0x33400f818d00fe 0x1986296826b10ce) (w 0x291401081ad1931 0x199605a8ac30832 0x2ada34ac11700c1 0x2c438c87b5146e)))) (q (q (q (w 0x1a541908055083e 0x2334296816309ba 0xe0404544dd8c6e 0x137408c84e1014e) (w 0x6ac5d6821b0cca 0x34144348041012e 0x13bc04281e90cc2 0x4fc40483e307f2)) (q (w 0x58c09d81230242 0xe5424a80cd05a6 0x163c25684a10a5a 0x9ac28382e110fe) (w 0x18dc466823f0c32 0x131446088671052 0x139446a8605009e 0x119a042c0650402))) (q (q (w 0x21445b88170cca 0x14b41ca858f095a 0xf8c30282e110fe 0x219c46084c5009e) (w 0x2334414823f11aa 0x19410084e50c6e 0x23fa032c61904d6 0x2afc589408598fa)) (q (w 0x2e42053c2e10b0e 0x55c1ac42018c66 0x203c61987cf0f42 0x3c407a824f0faa) (w 0x33c25482e11a1e 0x105c3e087c70fb6 0x13c3e6806507c6 0x93e6a980648437))))) (q (q (q (q (w 0x25821acc5651095 0x90c2508cd906da 0x1e840a586510a2e 0x135c114804100ba) (w 0x146c67e851f0446 0x178c2778b93034e 0xd643ea85270f9e 0xe64104824f02b2)) (q (w 0x33c06885250f8e 0x1ef43e887c1008a 0x86c31a8495000a 0x13c03283f9082e) (w 0xf2410984d08437 0xa7410d421382a2 0x86e032829900ca 0x93e03281b10529))) (q (q (w 0xa5611d82350d65 0x1ed21acc21b10fd 0x194403c86990426 0xb8407880f50232) (w 0x219c0d884a91a1e 0x194066815511aa 0x105c1ac84511156 0x1f5c06880cf07f2)) (q (w 0x210a109c21b009e 0x84e10d8213049e 0xd6624a816308f9 0x23d44b986d319ad) (w 0x2fcc66c8a130d8a 0x108c32882e104b2 0x84a1c0ca8f0412 0x86c3eb806506b2)))) (q (q (q (w 0x6c41f1838086b3 0x344067880910ce 0x22dc2778d03092a 0x149443f88cd0a4e) (w 0x84c3eb816306b2 0x33403288c1039e 0x235410d8843009e 0x86c127404f8436)) (q (w 0x55409f404f809e 0x73e1bd831e80cb 0x2fea109c5d50c3d 0x2e9a0ebc1d7057a) (w 0xfc4532421b81e2 0xd6631a8b8c849f 0xe0627187e1120d 0xe56242849719a1))) (q (q (w 0x27d2211c73509a1 0xe420a445181ba 0x135e15e8ade88fb 0x31bc179816f05e9) (w 0x1fc076813e82df 0x12f4049814a89bb 0x141e1cf80b089cb 0x74a28bc0930296)) (q (w 0x126c675458f96e2 0x28e10a80a28c33 0xbcc17b823b18dd 0x8540ea8cd8842b) (w 0x37452d416f82de 0x198667f8a5c842b 0xb0c13c81ed05ed 0x9e62248b9283db))))))))) (q (q (q (q (q (q (q (q (w 0x1996161823b08d1 0x1f2413cc63504f1 0x12a45b14695809e 0x5e42c7469985c2) (w 0xe9c54c82771456 0x13bc5a48a5d19fa 0x12a42f18005082e 0x21b4360853d0362)) (q (w 0x2e9c07a825905c2 0x1e7c3668a130322 0x13c3e4849b0d32 0x1f5c34a87cd053e) (w 0x3244317458f8f82 0x134234cc2e10952 0x1f341e386bb9062 0x2e9c07887c70faa))) (q (q (w 0x1e7c3ce86cd0e6e 0x1f3425484170d32 0x1f042c786330faa 0x163e3ed87d70d2a) (w 0x17342ea85f11a45 0x5c00d83028d2b 0x1a6618e831706d6 0x5a237ac26f05e1)) (q (w 0x31040e3416982f6 0x2d6c4f089988e6b 0x1d0e25482e1174e 0x5a230cc6330c31) (w 0x1cd20b4c00504b2 0xa7a39ac6dd0d4e 0xcc05546198c32 0xfa420e4745806e)))) (q (q (q (w 0x19cc06a441d895a 0x9ca322c0050c8a 0x1912339c645004e 0xfac2aa47c38042) (w 0x1f160ab8ce28aab 0xa62968029068d 0x18bc0c88d6d13bd 0x23bc48a89b111d6)) (q (w 0xd1e17084a911ea 0x3c41a3872f0d75 0x12a420b853d0e86 0x9e43e683c70fb6) (w 0x9643ea804f0f92 0x1aee05a8644868f 0x8fc3a1802901ea 0x1f343ed83470f7e))) (q (q (w 0x1f5402787c904f2 0x1f1c3eb87c10b1e 0xb9c0c98a0a868f 0x1ef430c83468b1f) (w 0xd1e02787c90fae 0x90c3d1461981ca 0xebc03047ed847e 0x2aa407c33b0a46)) (q (w 0x7445f34831811e 0xc1c0b9815d0232 0x7462ed85d1082e 0x6a4038880f0d31) (w 0x1744592831d03a2 0x2abc1f783f10bb6 0xa8430c83470896 0x2c9418e886883a3))))) (q (q (q (q (w 0x112c0728aaf07e2 0xe8400b4619868e 0x3f430c480f86f6 0x29fa0e8c1d1068e) (w 0x744455461981ea 0x212e013864483a3 0x462475c67316a9 0x22c52e806d00b6)) (q (w 0x1ddc45382050676 0x175c01b838711ba 0x25bc2288415175e 0x39424d813b027e) (w 0xb3a02dc44d0576 0xbc436988f50a6a 0x8fc20b805b05c2 0x804454829d103e))) (q (q (w 0x14b4587405b889a 0x14d428d88770af2 0x6440ad87af09de 0x1b6447a876d1426) (w 0x53c17082f50da6 0xa7440f823f00b6 0x9e441c88af1152 0x74422685e30402)) (q (w 0x1a2c0a9405b868e 0x13c02d888e83a3 0x113c31a8b92859f 0x16c44382cf0d17) (w 0x52a02dc347009e 0x24428b81430986 0xa442e2850e859f 0x357c28f44c38e12)))) (q (q (q (w 0x14842ea8b9c8a1f 0x14fc2b2890112c6 0x1c262eb8a8c8a2f 0x1dde5538861038d) (w 0x2404478c5cd06b1 0x255247ec48d0a7e 0x1c22492c449091a 0x12345a7861f09e2)) (q (w 0x1124246861f11e2 0x21f4294887889e3 0x149c410434b8696 0x1c261a588271032) (w 0x8be171822f05e9 0x1912478c24b03d1 0x17041cd49378aaa 0x8ec5fe439b8d2e))) (q (q (w 0x151a34bc2f705e6 0x5e427f850109de 0x16b40e3830b0ab2 0x90612080691302) (w 0x320a2a3c0931369 0x152c644494581e6 0x9418a49478a92 0x307a18ac355069a)) (q (w 0x32e24aac3150dc6 0x1ac333864707d6 0xc8420c850e87d7 0xd5401283ea8a1f) (w 0x141938a83069a 0x2586047873c87d7 0x75a4b1c4a91105 0x296428d41d784b6)))))) (q (q (q (q (q (w 0x13dc14249778a32 0x25f610f81d292f3 0x916122864f0d69 0x127a35ac2e11059) (w 0xf1c43d449f88c6 0x251a4c0c8bd128e 0x2ef24a3c8bd078e 0x164455949a18a7e)) (q (w 0x271629a8518936b 0x10024ecc6990819 0x64c45f49c19382 0x192c3938644917f) (w 0x18e446749dd800a 0x167c58d49df915a 0x1b0448a87910c56 0x96413a84690d6e))) (q (q (w 0x14b4600459f8be6 0x27d627584fa93d7 0x1d240e0850d02f2 0xddc2b0450d8d46) (w 0xac412881e886ef 0x13940498145143a 0xac60b383cf1466 0x9ca272c15109a1)) (q (w 0x1462500c1c11892 0xae250bc51b142e 0x25ea15cc5cd0ba6 0x2e7a50ec17d0622) (w 0x8a417444818902 0x20d4027883685d3 0x1d04027888a9457 0xe7400b83409463)))) (q (q (q (w 0x120625a8480947b 0x18ba521c4bb1a81 0x30d2523c4ab0b02 0x15745fd4a4d8a4e) (w 0xb1c15f8b8094b3 0x297e5fe8afe94b7 0x74a53ac6410c45 0x29de0c484fd0066)) (q (w 0x27162f184ef1389 0x10f2136c2c904d9 0xc1c21842c981de 0x18ac39e443d860a) (w 0x18e45c94a798af2 0x902541c44314ff 0x1d742b142418796 0x12a41cd45638d66))) (q (q (w 0x2a3629a84fc9513 0xbc2481c9d71205 0x2cf44f54a8f858a 0x12b446c4a938a52) (w 0x14fc4c84aa187d2 0xdae241836a9323 0x77430285351a31 0x1cfa0eec17702e2)) (q (w 0x743f38c511716 0x6400780150536 0x2d40138bf2954b 0x6cc1058aad8096) (w 0xbc45d389fb04ea 0x1e7c36e86cd0d82 0xb8412c8a6b14f2 0x1f9c00a800f0032))))) (q (q (q (q (w 0x2a0c3fc82c50be6 0x1ff428f851b0aa6 0x17940f1817702e6 0xa743ef41b39022) (w 0x2a943fc8a6b0332 0x6414d801d0366 0x6ce4088015001e 0x64628853f0e7d)) (q (w 0x29e63f38015001e 0x29e43fe853903b9 0x77414d87e283bb 0x29720d9c8110366) (w 0x7760f181730cbe 0x15ec61686250f4d 0x641e381dd0ea2 0x20441708015001e))) (q (q (w 0x14420eec8050a5a 0x1d243b681c50e36 0x66461686c90d46 0x18d45c987510af6) (w 0x14b411f81dd0ff2 0x20441708447100a 0xa74380829b003a 0x268400c8015001e)) (q (w 0x111c39181b3101a 0x6ce00a800f0032 0x297428d85910d8d 0x14fc0b980150bc6) (w 0x68466b41dd82ee 0x1b04509886d185a 0x182c3c886dd0d9a 0x204417085f304b2)))) (q (q (q (w 0x203416281dd0ea2 0x14fc27d85590aca 0x1fd43f3817702e2 0x202414d801d0366) (w 0x5c600c800f002a 0x2120d9c29d1011 0x1b2436687490f3e 0x1c040cc8c2d0a52)) (q (w 0x742bd82e10366 0x6400780150536 0x1cf44048171100a 0x5400780190f7a) (w 0x178c29a8660801f 0x5c400787fd002b 0x78c0bb81731012 0x15943fd400f8f7a))) (q (q (w 0x5c61eb885c8033 0x12c20b9c49306d5 0x15bc27f417791f2 0x33c06880088367) (w 0x33c5c3400984b2 0x2741d4814483bb 0x111c434409d8866 0xdae1ce834083c7)) (q (w 0x23a2288cd2d1801 0x105232fc30d0ab6 0xdf42714661891e 0x1f9e23f84e28e37) (w 0x1b1a164c48f0591 0x110c21847258e4a 0x3fc4c547f58bca 0x179443447f9888a))))))) (q (q (q (q (q (q (w 0x78e0f18bc88ffb 0x197a402c4730c19 0xd7c0f1465f88f6 0x78e007836906c6) (w 0xc1c18280ff086d 0xda41b1835f1792 0x78e3fe81e3001e 0x16623fec48f0819)) (q (w 0x89628f8519044a 0x892404c43f0821 0x15dc27f480d8a6a 0x23e623b84ca90bb) (w 0xd8c1af829b1791 0xa224c5c00f06d2 0x3d40798a450de6 0x12b439e46f387c6))) (q (q (w 0xd8c1b481e30e82 0x1cf253cc00f06be 0xda40f18741095e 0x2a0e007835f06c6) (w 0xbe40ba8a790de5 0x1d045418723064e 0xda41b1835f03c6 0x31443554a79801e)) (q (w 0x2a0c53c847b08e6 0x262c00e82f902ea 0x78c3a0804f0e72 0x3c1b4836306be) (w 0x1aac1cd873c8d57 0xd8c0f187410e46 0x1aae007836906be 0x2f24355829d0e01)))) (q (q (q (w 0x3c1b4835f06c6 0x21760c7885c8d57 0x13fc53cc1fb14f5 0x1bcc3804a7b840a) (w 0xc242ce89ef0a86 0xc9c18182f902ea 0x11dc21784a3094e 0xf8c391804f0e72)) (q (w 0xd7c1b181e30e82 0x1aae355800f06d2 0x1aac3a8853513dd 0x13c18183090b3a) (w 0xd7c1b181e30e82 0x9d2355c00f06d2 0x334a0cac403032a 0x280423681791522))) (q (q (w 0x65406680d114f6 0xb1411f82f7029e 0x1b0449f88f70e92 0x1c5438c86dd0d4e) (w 0xc9c4a681eb0e3a 0x150c3a8870110ba 0x16744f785250a6a 0xc0c17c81750612)) (q (w 0x1c8c4c5801d07c6 0x78c3a0804f0e72 0x3c1b4835f06c6 0x11243fe41758d56) (w 0x3c1838303032b 0x20320bac1750e5a 0x1cf454487510bc6 0x1d0418283090b3a))))) (q (q (q (q (w 0xd8c0ba88a703c6 0x1c8c007836906be 0x7ae2268c5482eb 0x21a217cc44b0cc1) (w 0x12d45cc417582ea 0xffc4ff8a4c86bf 0x328c358436387c6 0x544497436998de)) (q (w 0x25cc47b8cd48cc3 0x1bce2df860c8d57 0x1c8e027847711ad 0x103c20a8bab121d) (w 0x1d4619b89b48e5b 0x5aa3fec52b1105 0x5ae0ed81f703fe 0x22ea406c51511a9))) (q (q (w 0xb144dd485d8a6a 0x234446b823f0a5a 0x11f2487c6390c6a 0x14fc0b5447d807a) (w 0x2cc1d180a882d7 0xb143f488d68747 0x24bc0bc89fa925f 0x9ac0c781ff03f6)) (q (w 0x2ee11f80ba925f 0x1af4351816b11a2 0x2e4c45d8199125e 0x63c226882d02f2) (w 0x394032416b84d6 0x2582032c63f0936 0x56c08c80a901b2 0x18c3fe81c28153)))) (q (q (q (w 0x198407887b90152 0x23d435186d50522 0x27ec35b86bd12e6 0x1942ce8a2f058a) (w 0x1314226882d0332 0x2134613406584b2 0x2a643c18b010d32 0x2d9a089c4ef0226)) (q (w 0x11340898155089a 0x17a65a485eb0bd2 0x14423fec2c511bd 0x17a2497c23f0a5a) (w 0x19445d8b451aae 0x7fc0fd81fd02d6 0x9ac0bc818f03ee 0x253428788ba80cb))) (q (q (w 0x143e47a88ef083e 0x27ec1e382c5145d 0x143c35b872f09a6 0x42266c259099a) (w 0x126c24c863f15da 0x143e26281510f72 0x143c4418b7b0999 0xf842e8846d0bd6)) (q (w 0xfb445083ef0bb6 0x1336073844d0822 0x143e0cc83270985 0x55408c80f110ba) (w 0x13344d185251106 0x22842e88259105a 0x39c226841107da 0xc401e803508fa)))))) (q (q (q (q (q (w 0xd6226817900ca 0x18c03480a90f71 0x355c0fb81fd121e 0x11f4441818f02d6) (w 0x1134416826b02f2 0x123c12c8035115e 0x2a3a01ac035115e 0xd43094065847e)) (q (w 0xa7446a403591aa 0xed452a4035806a 0x1b044fd40a9894e 0x7de1f6880882d7) (w 0x1f6a0fec4c10d31 0xd6449880d006a 0x1a6223ec1db0b31 0x2c1c21b845d074a))) (q (q (w 0x132a1d2c5e707da 0x2c02266c34d15b6 0x121c00845e996d6 0xcdc53848098932) (w 0x122c578480d8bce 0x2f4061813690bb 0x16361cb858c921f 0x4fa428c15510a1)) (q (w 0x253a09cc13905ae 0x18e426f42d7896a 0x13bc54644df879e 0x262e25f869892c3) (w 0x235a4ddc487081d 0xd124ffc2c512de 0xfa1a2c53f0c66 0x39417c403f863a)))) (q (q (q (w 0x13bc603810885f3 0x239e473818e8213 0x103a500c0fb086d 0x29361fc846d12da) (w 0x316a52ac317172d 0xe042484a7185c2 0x5742268635091a 0x13a41ea89068703)) (q (w 0xf3c512449189c6 0x113c0ae849107aa 0x139c2498906944b 0x113c2488a25120f) (w 0x312c0c0449182ba 0x8c0f88b13057e 0x7140e08caf0c22 0x1da436686a711ee))) (q (q (w 0x66411f8cc50ee6 0x171c58941f18a52 0x604346864f1a52 0x26340e281c10046) (w 0x1dcc3b386cd0d4e 0x8e2948199047e 0x28961eb83d1199d 0xbb404680490525)) (q (w 0x23d433780a50142 0x1f40e0869d0d4a 0x1c1407b40498302 0x66414682930b8e) (w 0x1f417680a280fb 0x1a9447a898d0cde 0x71400180010d3a 0x28943d280690092))))) (q (q (q (q (w 0x19e4335868d1066 0x1154338864f0cda 0x1e9c08f857d0afe 0x20f441782bf0046) (w 0xecc2948199047e 0x8c53888468047 0xecc0f8855b0aba 0x2e4c41d823f107a)) (q (w 0x8c4838bb28047 0x138c2368163089e 0x265c470814f0942 0x66411f884705c2) (w 0x2e4c41d829d1026 0x14fc4208525089e 0x21141c08a2a8047 0x10ca03ec0230093))) (q (q (w 0x12e45ae84e706d6 0xb8432e408d889e 0x186c42382bb0be2 0x3524667856f0c46) (w 0xe7421940a1908a 0x1e940348b028147 0x2340a78167108e 0x210411f88331076)) (q (w 0x1f424080a101fe 0x21040118845047e 0xa7440985250a7e 0x8e2278b931076) (w 0x238454388c70f3d 0x2104294823f185e 0x66441e882f0922 0x2e4c41d829d1026)))) (q (q (q (w 0xb842f785e5106e 0x124011844f108e 0x113c01185ef0bca 0x14a460989b08047) (w 0x1d1c4a8857b0332 0x30bc3cf86cd0f32 0x211c31a884505c2 0x12601186391082)) (q (w 0x1f6338868702a5 0x20c36e8909027d 0x4645bc807b0f3e 0x78c58380d70942) (w 0x29ec09c408d85c2 0x384043c0870636 0xb5c6678493011a 0x8fc27788450fc6))) (q (q (w 0xcdc07f81631026 0x18e44208b8f1602 0x13bc14e85e3108e 0x113c024883b0a6a) (w 0x285a046c0230c6a 0x13ec1d3857703b6 0x1744f78ad30d8e 0x28600684ef0bd2)) (q (w 0x13bc0508493010d 0x13b45df890e810f 0x239c4b084fb070a 0x174043801d0186) (w 0x178c31c85e9020e 0x58c29a84ef053a 0x8c31a80491076 0x10b418f4087811a)))))))) (q (q (q (q (q (q (w 0x28654c8b010d8e 0x28408c80e5063d 0xa742f1863913de 0x20ec0b1853509de) (w 0x8c31a844f0092 0x52050c087011a 0x1b1c5ca805f03b6 0xd742778535070a)) (q (w 0x2943c98b44814b 0x18e4050835d044a 0x14d414e85e30046 0x234024883b09de) (w 0x38437581188047 0x13bc0b180870046 0x113c024883b0a6a 0x12607081188047))) (q (q (w 0x21e08080fb0039 0x14d427783130bd1 0x8c41c80871692 0x2694043c29d0bc6) (w 0x2f94017408d889a 0x2342ed83ed0bd2 0xa742f180231072 0xbe29a80870016)) (q (w 0x21e1a3844d1725 0x2362f78447053d 0x2382050c489199d 0x29629482e10332) (w 0x2104319849b0a2d 0x105c51588471512 0x2ffa061c833108a 0xb84420852d047e)))) (q (q (q (w 0x2d2404385790c66 0x20cc40980c31076 0x105c51588470952 0x1f02043cd43108a) (w 0xc341ff40c3853a 0x23fc56e85c112ca 0x1cc4397893f122a 0x2ce4269823b046a)) (q (w 0x24d425588650a4e 0x2f5a083c3c70af6 0x40c21e418187b2 0x1e9a0f8cb07020a) (w 0x14ac4208795078e 0x2d8459c42ed9076 0xf1c06188130a5a 0xb2189c8331082))) (q (q (w 0x14d40f881150c2e 0x12845c98b4509de 0x1cdc26684cb0616 0x1e9c3b5877113ae) (w 0x1f0422380ff16c2 0x21143f18313029e 0x14b404388370bca 0x210411f8833078e)) (q (w 0xbd208ac0c31026 0x2454170862f0992 0x1e9c3b987670dba 0x20cc1e3852d108e) (w 0x2d840618813047e 0x28208ac841022a 0x16442c9856d093a 0x4543198b490fc6))))) (q (q (q (q (w 0x1d1c37c40a1908a 0x3fc14f41158d9a 0x10cc1908cbc8627 0x14ac04388370626) (w 0x30c40980a11076 0x111c3e043819066 0x292043c087106e 0x1d9c4c683810942)) (q (w 0xd14420879505da 0x20cc0618813010e 0x211c050883b108a 0x8e01187c0810f) (w 0x2e4a043c0871072 0xea462e40a18886 0x1cbc48a8a4a85db 0x21c2f984770996))) (q (q (w 0x27e42654345878e 0xade04482b68703 0x262a216c25f117d 0x4543cc443d8982) (w 0x20d208ac62b0f3e 0x4940a44345868a 0x14b411c85ac8923 0x146c02f87248473)) (q (w 0x178c29a84ef138a 0x146c02f89c2899b 0x2243ee405f8a32 0x19762a98a168113) (w 0x1782335c123026d 0x2f4060843508ca 0xe9406285e08183 0x304207841108c2)))) (q (q (q (w 0x30627785e707da 0x33021d2c5e70ea1 0x119634c84618ace 0x253a2f0c00d0181) (w 0x15e4645466d81fe 0x1794223866c8cdf 0x10fc1f684308cdb 0x245454544318bca)) (q (w 0x322a33cc57b131a 0x130466746a58b82 0xc3452446eb897e 0xe9629983a48df3) (w 0x132a382c06d1061 0x306a392c4ab076a 0xffa3a8c4ef0a6e 0xcf45be4793948a))) (q (q (w 0x21960738ab48fbb 0x1a62463c0e718ed 0x36457b81f708ba 0x10dc0968055003a) (w 0x210c2f2814110ca 0x219607f844107da 0x25aa473c0e51271 0x21941fc88ff92da)) (q (w 0x1f04432c44101fe 0x50405e8304920f 0x352a05ec4311592 0xc745684431890e) (w 0x2d5c05e8af69213 0x2e8a05ec3ed087e 0xb8433d490f820a 0x24e65e6840e8cf7)))))) (q (q (q (w 0x15ec08a85bf1509 0x8a42cc498b85c2 0x13bc29b8d02932f 0xdc1c3831e8a6f) (w 0x270e6aa882a934b 0x7142d381911a41 0x10041ba845a938b 0x80c14243758806)) (q (w 0xc0a101c18b09f6 0x1cfa4fcc4fd14ae 0x27e40c6873f82ea 0x195e1f9865693f3) (w 0x634008831b0365 0x1f5411f85a68367 0x13c3e54a258f7e 0x13c40e4a2b8f92))) (q (w 0x1a6427c4a499036 0x223c027889c9497 0x292c13d896094af 0x9ee29a84ef0d32) (w 0xe2e1c583871689 0x2aac51386f113d5 0x1bc63e387d510c2 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,67),(3,8892253978219376681096),(4,767548819398301249159160832006),(7,163),(8,119860593524869),(10,9187559539626686660774),(11,119860593524871),(12,139104396042404),(13,119860593524883),(14,810728206269186100),(17,136904298627124),(20,34155733401252737667211269),(22,66498889919009148279898245),(23,616563962889325829190572998708),(26,11073994836),(29,1044959372592316565),(31,7859051647112750104709),(34,761166618121920597),(36,7969714099905612546181),(39,16979255381),(40,999917878961578119),(45,1139537711398125655),(47,9076870068535266394289),(50,11806479219254102499369),(62,32040076255883895471611920),(66,7748766872050630666602952947908646),(67,136901278269492),(68,76171403451737080864342171),(70,77380440041898040649744552),(78,549710667369788644338594611334),(80,1153058409308496087),(81,8191327264458080379030),(82,572019281996005417),(83,572013783833526319),(84,29319661214948090383171606),(87,8892262985418631422092),(92,155037179535383),(93,10920981455021548027940),(94,9187478468785342161058),(95,4685936918815998263337),(96,571994494808431418821982707844),(97,136901278638132),(99,12081062043),(100,38386863039906499495591956),(105,234198726703366148),(131,172882219891467664331114629535527541915680),(132,9187550532977522884710),(137,334877564442668544044854458458423029842057),(138,38387896273771601955635238),(142,1441214007192395808),(143,279808000370424893023302664236),(148,999919526551486614),(150,9076770979996205965462),(156,76170444013856571874508940),(158,990895284665188492),(160,1121518367436087446),(180,51509734987502575367690101888523583492),(181,238048294379556),(182,140754468946125),(183,122113314269304002955354144),(184,1013431976446238865),(185,123709890871459),(186,80273342496881),(187,262472306053458114634320543810),(191,1315075283132653572),(192,77380587593332631518183569),(199,810742502202318980),(202,1121520016569286852),(205,1720444883154198590),(209,10847144907794660253702),(214,10957834394281592782856),(215,126455515512999),(217,9335070434673412186245),(230,37782916796576829731733536),(231,116562259910788),(232,224856570601488),(235,93089723346285693870686214),(236,1720444885033295959),(238,14647097636781151133702),(240,1040433780048076967),(241,118207298977924),(243,279249567726436374),(244,102266259734690),(245,1121513419298078873),(246,11807303344999421444116),(248,74357461301979627019059332),(251,1121514519011033236),(252,57128128270896396512624776),(254,1004422578101199045),(256,1139547611097522392),(257,8560307163234766790804),(258,1067474069577007252),(262,1720545490481061935),(263,1720444882952527919),(264,3579091732649117876241),(265,1153060608063275196),(266,990909028627644563),(267,2292169806059954773563903186337800),(269,170434436784181),(270,594274089346039146732810502280),(273,9076838540038198648975),(274,74357793388417197140459718),(275,11438233373679492153362),(279,1441221702901375008),(284,111225344855139287552073769),(288,500950148459655933251004264184224936173585),(290,277330607474187983474303238160),(295,959364587232329875),(302,77380587498742194661343394),(308,102266662445202),(310,11363757328498919055401),(312,1387141674136010772),(316,1139547610426384597),(317,5050891985501732191076794517225604),(323,4686035998007800537161),(324,3657476037802967013552518815928230494878187526),(330,1842034377115516977),(331,38386863039906499495460884),(339,18777455038867376406279992088407121925),(340,464166252124781132244031106019451172175878),(341,126035017979635242799349786),(342,314470926191642825358326612016),(344,4888617854600751663620689457455240),(346,968391031027835033),(347,9076816015442857910427),(348,135802438254779),(356,123709488275637),(359,4543789646985258791548578461524104),(360,103915996954786),(363,9076811514592278274198),(372,16040583354),(374,15436669071),(380,123709353918617),(381,508960090381336593),(382,123324527485173324740878398),(383,1153060609606950973),(384,26374619235),(385,887298196832829572),(386,896305396087570564),(387,950348591616016516),(388,124804368744580),(393,118209580957847),(394,812186592599899358982828531782),(399,116561924366468),(409,609138741206458775317888958597),(410,12027736550504854511622),(415,68010194893611054185111712),(416,126457663250566),(417,65287897906426778783719557),(418,5050844932292270801412548402421812),(419,1139537711398584407),(421,131956831232041),(428,9335174032859749687509),(429,15053020595190753755202),(431,74357239927539943622721671),(433,279805582112943788293202976836),(435,1153058409375654104),(436,1000371008844342418965220769836),(437,126457864577158),(439,906205962775484170202218291246),(440,136354543165644),(442,841824919413315696059228405764),(443,1639371844329447468),(448,37783433305411993916276796),(453,136904701485197),(455,13577312602189103489072),(458,9335047913926496157736),(460,1153060607928680610),(461,4685981958111276752969),(465,7637744768020833730696),(466,132506655056079),(475,34155954870281759080390664),(493,77380144799410672119316625),(501,59489890207579535826670932936966340624),(507,981902380739747986),(526,1540300897656692758),(529,279807698175895012607363776544),(530,1711437685778513980),(532,194067963543584),(534,262463237486290336104581316612),(535,279805582297442758076450619465),(536,986405427121127564),(537,999917878962077846),(540,3121521),(542,122609976647877),(552,139102718173331),(553,999896434793955470),(556,4685896380921659432982),(557,2804229396311381688324),(560,132506654974148),(562,8892371094902989766861),(563,31133049957880832490545174),(564,571990141582049300),(565,9224385468831423414426),(574,131957436039341),(576,9445872500154771898583),(584,999919526551486606),(591,9298167940976408625307),(609,31435871731111196553953302),(614,633900564528076345723970044064),(619,14905446626656480796713),(622,8117526762517664243845),(623,75264524615086170844102863),(626,1585320401457250321),(627,77380439947316950446899353),(630,138554573168781),(632,9445872513349314060476),(633,77380403125888047138930848),(634,8597155632980245651604),(642,12581147889260707692582),(643,67405252188283597323616392),(644,56494705102122083274512523221138948116),(646,8620608459372258919443031734427686),(647,31435871731112845821419542),(648,279807698175895001061283725344),(649,16711590014),(650,16711139380),(651,9445872513350387859624),(654,1071984270166769830),(656,9335174030110164943016),(667,139103724478633),(675,8191286718313780134033),(678,12654934865555545899046),(680,14093884496543895789647),(681,131957435981998),(682,188022797295635),(683,40878426359450087458638480498427609236),(687,56494339979131811446129347815173931014),(688,1639371844329504812),(689,37480722275684918933962796),(692,1085495068713197741),(694,9445872508950931685538),(698,626467785914823264191076696196),(699,1135039063399170220),(709,202864056565808),(710,13503584177088541483054),(711,1396185707030372393),(716,131957436039342),(717,121510263562405),(719,38388006967723750465118228),(720,1139548161390158012),(741,140754468692149),(752,69823546729544850930417811),(756,74357498236005667501834391),(758,1139547609352544409),(763,1711436584052031547),(768,9076816018191838306482),(769,138555311210682),(777,11275534389),(780,1396163716596441095),(786,3023159),(787,9150274191577006022788),(792,463918595878305799),(801,1139547611097366716),(802,378313914779222020),(803,1769950938648330244),(804,127558515990565),(805,1787965337157812228),(806,4612100396326377136148),(807,1751958533056086060),(808,1823994134176776196),(809,3318039),(810,1842008532686258180),(811,9335160511064878801074),(812,3210102804130436554759),(813,127556503052325),(814,609139043437913678974176051368),(815,114860497212371975625351241),(816,1441205211099373585),(817,29319919527919614859722784),(818,572019278640160788),(820,3350793),(821,846779545021481100),(822,1121518367704539289),(823,210022760964218),(824,1769972931565568044),(825,762596453855854163665126309894),(826,1153060606586691772),(827,3318037),(828,124826276857169123924820030),(829,1441221706256818193),(830,1153060608666992819),(831,3350807),(832,3186971),(833,69517404073944176476626992),(834,3350811),(837,1139547610426384537),(839,3252517),(841,3350821),(842,115461677083684206663426110),(843,14906410425567597264928),(844,119861063303365),(845,3350823),(848,13023869716791220813832),(849,3481897),(850,210015244632147),(851,3547433),(852,14352044320389790793794),(853,15385147558008749203492),(854,1783483730447679532),(855,4990062092083231716573771790172182),(856,1819512527466643500),(857,1842030525603495980),(858,11274805288),(860,972895731307806868),(861,378315014492176388),(864,3547445),(865,1531305793096949842),(867,117661570228358),(870,3547447),(871,14942340130748496445506),(872,27381252195),(878,3547457),(879,70126220933327874010955926),(881,3252549),(882,1639378441399410732),(884,3318087),(885,1004420928095289396),(888,72541157635654984177074217),(889,1711436584522055740),(890,11806195459491289669653),(892,12544222866021097775177),(893,129661795582611912733114394),(894,14610298737421724516418),(895,26643054691),(896,756685010740740136),(897,591805162288193768964094181528),(898,7674566194725924208775),(900,131956831748201),(901,114860497536637747409420373),(903,175932665479228),(905,262470492369558262365773406226),(907,38388006922706997457100873),(909,77379554490087315038904480),(911,1945622115810689074),(912,3252585),(913,567506885604466773),(914,12987079838376689000521),(915,119688268305299409180672066),(918,77380587629354832205881492),(921,1540282755446382662),(922,1072087508048020365558646218760),(923,3514721),(924,1134987379439861884),(926,80273342496894),(927,131951194325124),(928,981902380337037398),(929,572010484828905494),(930,7674732831760427630725),(931,3449191),(932,3481959),(933,572019281995890755),(936,127008022798471),(943,572025878327296032),(945,83572682702980),(950,3481969),(951,9445746394417134698656),(954,1860053722890649650),(955,89469365773264254690205732),(956,4169450589554852831249),(957,309519165997544756919897989124),(958,51177427936563469212387987540404125700),(959,51177427936563469212387987541813526534),(960,136354073264332),(961,1076487318427402390),(962,4686035996358532907030),(964,15385147560759206117436),(965,1035926876180766772),(969,56494339984085082871243868794341441542),(970,8855473082259450224692),(979,13577312605488242360361),(989,108202919607636519910301769),(993,378313914779246598),(994,9335043388883439091857),(1001,33853944816841031409844268),(1006,8523368657784918950023),(1008,9445872495206566863053),(1010,1711436586065731629),(1011,77379554490088964776173728),(1012,1153060608667197628),(1013,1121520016703504534),(1014,92368641335345),(1015,1013422626436186257),(1016,7047444454062500708488),(1017,38388006922700398977785904),(1018,9187491980683735875782),(1019,99135754568056224505733137),(1020,123709488152729),(1021,132506990731428),(1022,4611965270744698748960),(1023,309519165997544756919495245870),(1024,99136086640987943144554504),(1025,9187514495383337353363),(1026,14020088513048997437500),(1027,37480722203628425615786028),(1028,121510330744965),(1029,633901773564598946092073427106),(1030,8523409190731657134287),(1031,1076480171736342663),(1035,3837386685927465140231),(1042,1441256892508053536),(1048,7674566190327542120583),(1055,119688342092276803664707650),(1060,990910129817165977),(1061,378322711073669126),(1062,1108005919353659542),(1063,123314344747336099095494722),(1064,122060555886739),(1065,16980336855),(1067,14429888659),(1069,140754468642997),(1070,77380144799408472895103136),(1071,9445746396616225054880),(1072,83572547723273),(1074,968391029953863732),(1076,136349240836228),(1078,170430141284371),(1080,1531277205727518788),(1093,981901280825409620),(1100,31434358922440823179313160),(1107,1008926177124515936),(1113,210015244632123),(1119,262463237744544753136515039236),(1121,8301958174457740820620),(1123,8117540287059971874949),(1125,1441214007326769193),(1132,12618036868861838114889),(1133,12618036870511105556559),(1134,1139548160517644476),(1135,2287666510258040504352),(1136,38387564205356127059689510),(1137,1720444885033271358),(1138,1540282755446382614),(1139,8302007727797067497608),(1140,114860497212369227316109380),(1141,93090387433575947713003526),(1142,108313439240333),(1143,3383639),(1144,8892168410377017901201),(1145,136901345738792),(1146,3383607),(1147,3416445),(1148,12987070831177568526416),(1149,37783433377471237355864141),(1150,9445872513350387900629),(1151,7969682573058013560884),(1152,1153060609606951132),(1153,127243611915489679723798545),(1154,77380587633869977779191989),(1155,118211795648564),(1156,990910129816895621),(1157,936832844864536709),(1158,1130524467246309524),(1159,9076798001593970188423),(1160,1531274456680013844),(1161,2287666510258040471572),(1162,3383679),(1163,4686035998008136097852),(1164,3514711),(1165,999887088274006158),(1166,1153060609405583580),(1167,14563311688),(1168,9445746396616224137249),(1169,119307280056392),(1170,9445872513349314060436),(1171,8302025742199402438809),(1172,9445746394416664912032),(1173,31133234447846165530722324),(1174,3121473),(1175,34156213124698790477242400),(1176,980480550969046753614878007362),(1177,3137889),(1178,38387453493361538668937248),(1179,103366625956796000312016900),(1180,990909030103941206),(1181,13245226163519336554518),(1182,1400652473018236964),(1183,3416405),(1184,29319919527918515348176916),(1185,37783433305411993916112928),(1186,1787976885251268612),(1187,13577884560991651110985),(1188,2629941),(1189,3449173),(1190,12618036865013211799574),(1191,9076798003793396162710),(1192,10268082216),(1193,210015244730462),(1194,3657466509564528247290731527540701578840817730),(1195,2629943),(1196,990912327162527892),(1197,1400667318371532822),(1198,999883789940473998),(1199,3137905),(1200,136904701411492),(1201,53332690001992),(1202,262470492037476332793191841836),(1203,15237479035876762239014),(1204,1153060609606779061),(1205,972861642219094152),(1206,84122639433780),(1207,1139529467276443801),(1208,117661100007558),(1209,3416373),(1210,1153060609002676412),(1211,74357719601440902302318798),(1212,8744644003431160627348),(1213,25692699239112873404039188),(1214,72241877799447149084442760),(1215,119307279974472),(1216,1657456611449176161),(1217,29319845709414273399390228),(1218,3137857),(1219,3514709),(1220,1134990675491397717),(1221,38387564223371075928850470),(1222,3383655),(1223,1080995314088083621),(1224,75264524619575474135564420),(1225,13208337187768711561257),(1226,1044959372122824868),(1227,131957436039359),(1228,115465033918152339079282710),(1229,76473745654672370307825840),(1230,562984041838854176),(1231,1153058409375523029),(1232,1139547611097399511),(1233,9445854497302006898841),(1234,14228693133),(1235,38388007008281438160666684),(1236,4686035995257209241638),(1237,127558517137613),(1238,8855482114753982767310),(1239,136903425425460),(1240,170432825540646),(1241,226503556562976),(1242,9076883579334148350150),(1243,571990141380640800),(1244,4686035995257343541280),(1245,986407079945846932),(1246,257520848017045989606123896840),(1247,67707742001203571661652110),(1248,102770058275970783923052564),(1249,138555176222760),(1250,4103740051730536010594129705137440744288886792),(1251,609138741206458775317888958598),(1252,2271904730338006202848682145497134),(1253,10921215642752396894246),(1254,3468379744108309430294),(1255,1126036811544150194),(1256,3449175),(1257,3137879),(1258,1724930340168548422),(1259,3449161),(1260,8117549295912521187534),(1261,257520848090832965900962103304),(1262,309517049787010546424902369284),(1263,9482761497890326970464),(1264,3137847),(1265,4686022485557972975654),(1266,170430141087763),(1267,1139529467276443829),(1268,51509735027119074365772026651791638532),(1269,111225344864155832655675433),(1270,257515709381291302889053274120),(1271,9298240004618700030148),(1272,13208364209916567248966),(1273,3449129),(1274,129757942677603),(1275,1878069772278267964),(1276,594281344893407867997734977670),(1277,169328817643556),(1278,34155733401264832295256072),(1279,65289853518005418546667573),(1280,74356907868128918665109651),(1281,139100905914530),(1282,136354408882380),(1283,572025879736639541),(1284,1139538264241840292),(1285,170428463489062),(1286,972894631594926228),(1287,999894785526513806),(1288,2695479),(1289,170432825565222),(1290,95668787273862),(1291,74357719601440902301991080),(1292,99136086640974748803276808),(1293,136904701427751),(1294,210474592351280099663320088581),(1295,574472488588319747308102787092),(1296,15385147574503101579341),(1297,277331515939624790701357154348),(1298,111230030598389572322558056),(1300,99136086640987943144570948),(1301,139102583947416),(1302,114860497212360430753185852),(1303,1157562001888608368),(1304,9335034403677772824780),(1305,8892267488468502978696),(1306,169883069726758),(1307,3481929),(1308,136904700387367),(1309,8560239617486827618436),(1310,1035947775090065607),(1311,1139548159443697837),(1312,1139538264241578148),(1313,1153060607929024727),(1314,262470492295739760873408970758),(1315,14093884491595690663998),(1316,1139528367697362984),(1317,8707908162163903733966),(1318,7969952822022145548340),(1319,12618144956902162473030),(1320,1878068121400131637),(1321,972894631594008597),(1322,1013428677710028948),(1323,139104865665236),(1324,419248647526212502388084480795719975976966),(1325,2576175536713622981926657091674158),(1326,136904701427878),(1327,122105418761064641724776470),(1328,120960776315013),(1329,963862685744357416),(1330,945853788350218387),(1331,594278926303732231058777817224),(1332,594278926303732227210487120008),(1333,572025878662783014),(1334,7674638252319962153096),(1335,62870636563003480287985680),(1337,9076811514592278274246),(1338,76473708756679523212951740),(1339,8560307160485383684229),(1340,990887036851585172),(1342,314470321470415540720478142508),(1343,1121528813870391512),(1344,124825428261900238379884582),(1348,4685981958111478079561),(1351,1441220604396478512),(1353,2292184663154700393794777030926374),(1354,1035945576267300947),(1355,1080981565830127687),(1356,9076843046387410083975),(1357,119860593524862),(1358,314474553079800153584981114928),(1359,1080943083862237225),(1360,12618144960200965808201),(1361,4685968442362444513312),(1363,131951059410985),(1364,139100905816111),(1366,252559716987521837670137520149),(1367,9335065929974743187604),(1372,1720444885033402430),(1373,1589840493758890006),(1374,138004548583588),(1376,208924121587772),(1377,3210030734989714432004),(1378,972895730905170070),(1379,208915598639163),(1380,1121518367436087431),(1381,13208337187768711176199),(1383,210015244501051),(1385,108312969494662),(1386,10920940888539839766533),(1387,940944446718709459338985570348),(1388,990910129817288885),(1389,972895727079120967),(1390,1720444884026376251),(1391,1819512527466668073),(1392,1531274456948449348),(1393,139104865722574),(1394,1139540462862303419),(1396,1139548160517742780),(1399,1153060609002537147),(1401,2941239),(1402,122408425186410819356295234),(1403,1121517267924459668),(1404,1121517267924459673),(1405,1153060607593504956),(1408,74357498236005667501834374),(1409,38387232159428960533610504),(1411,69823657410009289765077124),(1412,8117490733720645304465),(1413,1589840495839526974),(1414,98967322140813),(1415,13577312605488242302993),(1416,12101960372664677203976),(1417,170431214927919),(1418,12102005474083973177412),(1420,1117012568382750917),(1421,1711436586065690677),(1422,3468379744108309454855),(1423,8117490718327079862417),(1424,756688860172288040),(1425,619044376919506660841263349906),(1426,9335065929974743072916),(1428,15680241429891131244592),(1430,1108009217821393049),(1431,1085495067304034468),(1432,609136020532996765652402487430),(1433,74357424381469331744276614),(1435,14093884491596093440062),(1436,279807698175895011507852148768),(1437,21103786620225480697445307646606786604),(1439,61147003104704681136571173945312116802),(1440,756688860038086696),(1441,2576145827664243249198766473297964),(1442,136905037242564),(1443,9076770979996407218326),(1444,136905171460193),(1445,14130714927699797540944),(1448,4612122917624860639254),(1449,1711436586065559597),(1450,169328817643540),(1451,990910679573217413),(1452,1139543212446990500),(1454,8191327264457945718919),(1455,9445746397716005191833),(1460,8302034753247350751377),(1462,15680200877151237996552),(1463,571990141582049302),(1464,131957436039345),(1465,228702579818544),(1466,609139043437913678975786860679),(1467,74357793388417197140197542),(1468,210015244755038),(1471,1117019159009239113),(1473,1950091627557437460),(1474,279256165601509398),(1476,314468809833471633322033012780),(1477,1121528813937500375),(1478,9445854497302006997205),(1479,75264192600716641195188359),(1480,1153058409979633880),(1481,140754200355032),(1482,8707908162161353261224),(1485,999917878962151559),(1488,9335174033410109112488),(1490,170432825540630),(1491,170432825565206),(1492,139102651064473),(1495,986407079945396372),(1496,1130525566757953671),(1498,990910679572709523),(1499,238048428654640),(1501,1013428677710069908),(1502,9335174030110970544343),(1504,34714098371530974360876913147404806476809793323014),(1505,8302034753247350751385),(1506,9335115471767049961634),(1507,15089819494550180372486),(1508,119860593524888),(1509,1153045214430691536),(1510,14564368470),(1511,972861642084778119),(1512,136903760986196),(1513,15385147558008279416877),(1514,1121528263174127700),(1516,1139538264241643693),(1517,572024229797994543),(1518,127558852313197),(1520,12544348973408069525524),(1521,1585320401322975249),(1524,8892407130847169839230),(1527,136349710721158),(1528,1945624866401779772),(1530,32038969473756369778688004),(1531,139104060399804),(1533,6247145584145743035067464222392326),(1534,222108462866476),(1535,2576145827361938038853907807453232),(1536,111225344864159682557190192),(1537,4685936918815998287913),(1538,14093884489946423287870),(1541,139103053660312),(1542,1819512527802212393),(1543,14906410421716219404320),(1546,67103352950413652806238343),(1547,549710667369995814319500083332),(1551,119687567288493311217205314),(1552,8744770122914773704864),(1555,117661570228361),(1556,9076870068535266394247),(1558,1396172513494868009),(1559,14093884498193834369086),(1561,508960090515554321),(1563,95668787273879),(1564,6896247072506069346554818867683349),(1565,999908530361467015),(1567,534850247008244319655849689222),(1569,1842030525804879918),(1570,124826276812127629019258942),(1575,1121518367435964569),(1576,4686036006804967145525),(1577,106390158108042179981795401),(1579,170436315299878),(1580,626467785914823264191076696199),(1583,14093884498193834369118),(1584,13577312605488242360365),(1587,12986944723789992796192),(1588,262474118076930293647676858374),(1590,12101532538946816909380),(1591,1819524075560099884),(1592,1153060607593136290),(1593,15385147574503235821645),(1594,116561924366483),(1596,972861642084851847),(1597,51675462543998844493885899392403259398),(1598,13208422760010325221414),(1599,124825428261900238379884585),(1600,846764701211852893),(1602,1783483730783223852),(1603,15975159623998274682921),(1605,210015244730478),(1606,1010196854899861889354893475906),(1607,208915598762037),(1610,1819512526996881452),(1612,10920940892388331790341),(1614,1387137825308483604),(1620,7305658333200229924999),(1623,1711436585126035507),(1624,626467785914823264191076696211),(1626,1441185969176182829),(1630,13208364209916567142441),(1632,132506990731460),(1634,13577312604388730732585),(1636,2150173131189928839054456693186604),(1637,1135026966690889852),(1638,1035947774888738918),(1640,981897982156013608),(1641,1711436585126035509),(1644,1819512527668027438),(1645,1540278906820042759),(1647,6494042131851214160008),(1648,1008890439170834528),(1650,1747420847360221188),(1651,51177002005961792527327099047978901510),(1654,756661368086126632),(1655,14093884496544566591535),(1661,63473212919793457863606151971569352748),(1666,136349710737540),(1667,74357830281905344559308966),(1668,136354543149262),(1669,1117016417277452433),(1671,572010484829167638),(1677,2150175607069896720337864199553028),(1680,9076843046387410321519),(1685,123709890871443),(1687,810727104273874977),(1690,9150657044827889516646),(1693,76171182117836391183908996),(1696,1153060607929073880),(1698,38387232159450403762200638),(1699,74357830281905344559440047),(1702,4686035992510108131401),(1704,8782446785206923015799314571214854),(1705,16711491710),(1706,138555176591484),(1707,84122774044798),(1714,2535563671855448907461402672087084),(1716,9150670551779823460556),(1717,136904231428192)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2595842 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1efc378898f0159 0x274c4a946f18af2 0x122c668498f8e66 0x166c00c49d388fe) (w 0x4222cdc5651982 0x7bc30541098a6a 0x1092513c2c705e2 0x256c1494a71925a)) (q (w 0x426281810892b7 0x2492336c4bf0cd9 0x18d427849258c6a 0x26d629989b489e3) (w 0x28021afc3f306bd 0x112c4734a0187ea 0x281e5038c5091cf 0x158a12ec49d04b9))) (q (q (w 0x3b401f45638a92 0x7c62f381f0807f 0x2a200ac4ef0029 0x12f415840a98646) (w 0xc8e295850e8563 0x2872287c12d0aad 0x14004455781a2 0x9060d882408013)) (q (w 0xff4669865b0d55 0x196e16288f70616 0x2c3409c81fb027d 0x13b4102813883f7) (w 0x146c10c8a16943b 0xf3c1d845b98b72 0x2a0e008873e94f7 0x2a162fa84570c19)))) (q (q (q (w 0x2b5a1edc63907b5 0x1b7423b85f3144e 0x2a1e3cb88f70f3e 0x2d7a545c3bd18cd) (w 0x3745da4a8d8906 0x61c0e785b89523 0x1fec27785e7031a 0x2e2a0e7c5331982)) (q (w 0x1c6c3b745b98a7e 0x158c2d24aa58976 0xf4425c84e09557 0x138c25b8ccc9563) (w 0x18d4224849510be 0x225c0278889116e 0x2ad609884f09567 0x18d43f08ab3124a))) (q (q (w 0x13c44488b70892 0x2ad427447e1912e 0x112424a86350fc2 0x225c0278889116e) (w 0x13c44488b7124a 0xd043fa47e1912e 0x186c2eb84bb1762 0x110c31a849506fe)) (q (w 0x12545e5461b86ba 0x1fd63f086350886 0x186c66684b91a81 0x110c31a84810fea) (w 0x4a230dc8b70fc2 0xa6c043412982aa 0x1f9e25b87e68fc3 0x2e2a3fac48f0179))))) (q (q (q (q (w 0x28e420d4ab38a8a 0x2ad647a88ef1426 0x277c190852d1431 0x2e4c2778a7f044a) (w 0x1a455a86ed0a6a 0x235c25089c3098a 0x1f841f184bd089e 0xf6c4674a198bc6)) (q (w 0x1b4c0a9849302de 0xf6e3db84c5118a 0x23bc48a82fd0835 0xb8445c8a1907b6) (w 0xdb40ae844f11ae 0x194425b84bd1996 0x128458e80f30caa 0x155c43589450d12))) (q (q (w 0x270c1f187e104b2 0xc9c2a688d885fb 0xf6e1f181990a56 0x1f841ed82fd08b1) (w 0x235c17084a11386 0x224418b82f885fb 0x12dc25e8ccb05fa 0x287427d42fd8fb2)) (q (w 0x138c2ed86390bd6 0x394247840f03f6 0x270c0d8829b02c6 0x116644887d905fa) (w 0x2c040668a99179d 0x178c27785350a12 0x22e425684af0642 0x231423388e5083e)))) (q (q (q (w 0x14261f181b110d6 0x2a644ae89711601 0x178c27785350112 0x28dc52283528113) (w 0xf6c6a286c9095a 0x22e42958327185a 0x33408c80630112 0xfe420b81b1118a)) (q (w 0xf8c42282590cb2 0x157a044c0f301e2 0xf6c6a28505095a 0xf8c0cc852b064e) (w 0x27bc1bf8bc28abf 0x2444185846d168a 0x13bc53f85350806 0x2242af88b90552))) (q (q (w 0x196443588c501e6 0x270c1f1884504b2 0x2464284408982ba 0x2e9c36286cb127e) (w 0xbf44e184c50112 0x1f6414d884505c2 0x19bc28d408988b2 0x22422787d885fb)) (q (w 0x116625b8a8c8113 0x2a943b7839d1995 0x57422787f90cda 0x22604488808a13) (w 0x14242afc89f11ae 0x226044889e8a13 0x273a2afc0ff0abd 0xabc06386038c06)))))) (q (q (q (q (q (w 0x1ec04187ef027e 0x135405288b901ae 0x4b421a8ccb0942 0x270c0d8873907ea) (w 0x277c46b816304d6 0x157c16b84c50a12 0x1f72157c44f0bca 0x143226acb8f0bb6)) (q (w 0x66411f898b0ab2 0x30b436485290af6 0x38439c84d51172 0x270c08c85eb01ae) (w 0xb840b1855f089e 0x131428489df11ae 0xc42f584fc89ab 0x1542ed82af0066))) (q (q (w 0x157c26a87f90fd6 0x1f8446b80890a12 0x12bc52240558fb2 0x1b1c1124089895a) (w 0x11ae092846a855f 0x234a1bac02506e9 0x14b444044d580aa 0x30141b7852e8a13)) (q (w 0x2454616858f149e 0x1d943aa88f511de 0x2464527436f85c2 0x6fc365852f0692) (w 0x2b7c45f858f014e 0x9cc15e82c319b2 0x33c06886510eaa 0x2f1c1b786b70d3a)))) (q (q (q (w 0x12a41f18259163a 0x6fc0dd86f4837f 0x2f1c170836f0da6 0x12a41f18259163a) (w 0x1354456886b118a 0x31ec61641bb908a 0x7ea0dfc2590a56 0xc2c4c8896101c2)) (q (w 0x13bc200840308da 0x5540df88b90552 0xb843a187d901e6 0x211412c8b1d0376) (w 0x234c1f1886b118a 0x22b446b84a91056 0x1f620ddc8cf09aa 0x6ec0dfc8d30536))) (q (q (w 0x26fa0ddc82b0a12 0x88c11486c700ba 0x34ea111c553074e 0x894580835d0016) (w 0x55411142a989de 0x14d45a484ef0552 0x234c2f183f9082e 0x22e42ce84d5115a)) (q (w 0x1b1c58043498fb2 0xe1418f800b06df 0x27941ba81c28a13 0x1afc47a86a3130e) (w 0x25ec13b86b70d7a 0xf8c12c86310332 0x143637c8c1e86eb 0x1a7c34e893f1502))))) (q (q (q (q (w 0x8fc0e0452f87c6 0x155c079864b0a5e 0x21ac46288810646 0x18c441581990376) (w 0x22b442282590692 0xf6a297c3e309aa 0x19445fe85050a1a 0xc8c19380f3128a)) (q (w 0x6640dd886b118a 0x22b412c86311056 0x5ec44083e309aa 0x14bc1edc82b02fa) (w 0x21121a4c8450692 0x194426b43db87b6 0x9cc13b81c101a2 0x1b1436489730d46))) (q (q (w 0x6640dd886b118a 0x211412c86311056 0x2ff2286c3db07c6 0x702297c8c50586) (w 0x27ec35e86a3181a 0x231406886510a5e 0x346c540452f90d6 0x1adc1ba8311061a)) (q (w 0x30b4297897b04ee 0x6ec43588c50a1a 0x964318882b0332 0xf8c26a88ad108a) (w 0xc8c1ba450d87b6 0xf6c28680f3019e 0x211412c81bb1056 0xf6e25488d686eb)))) (q (q (q (w 0x9dc35b88ef0aaa 0x96426a88ad019e 0x13541ed88ac8a1b 0x1ccc389888087b7) (w 0x23bc4c3840108de 0x25ec13b86b70d7e 0x135445683e3118a 0x157e28683db04b2)) (q (w 0x147446b85791809 0x23bc48a87330642 0x234c29c84d5115a 0x3364139464b87b6) (w 0xa2c32586b70cdf 0xa2e0c88259118a 0x239438e86c10cdd 0x157c06886510516))) (q (q (w 0x21ac46281970326 0x22e428683db04b2 0x135c0e0428b908a 0x1b244b986a304e6) (w 0x14bc328828d0d8a 0x96443588c501a2 0x6ec286828b0abe 0xf6c12c83e3163a)) (q (w 0x21141a488cf06ea 0x164428441bb9056 0x2d2427787fb12c2 0x178c29c81bb02f2) (w 0xd2446783751172 0x135445683f9082e 0x1f64469829b11a6 0xa2e11e88988377))))))) (q (q (q (q (q (q (w 0x6ee0dd8d5511a5 0x13ec4d281850271 0xd262778a1d168a 0xdd608080fb0e71) (w 0xf6e1f7847f124d 0x291226ac29b11a5 0x101420083e507ce 0x142624d8ad889af)) (q (w 0xd6c5c4867f044d 0x89e2e483e507ce 0x20d2286c11f0f75 0x322a297c477120e) (w 0x157e2bc88470be6 0x23c2325c3190829 0x564494425184a2 0x20e429780868cdf))) (q (q (w 0x1a0408d452f8046 0x1bec2008757016e 0xdb451182270ac2 0x2b1c5a986090e4a) (w 0x24fc47b87370dd6 0x1e7c3cb879d0d9a 0x20f4419834516f2 0x105c0118839105e)) (q (w 0x20d42f984a10a5e 0x2de0438847120e 0x46e3cf86dd0cf5 0xc840398d2f1379) (w 0x10d42198803060e 0x20cc29785e50fc6 0x14403180231072 0xf1c3e080ff016e)))) (q (q (q (w 0x14641980231072 0x14bc59c8795108d 0x20cc0118839078e 0x210411f85350a4a) (w 0x29a2113c0c31026 0x30fc19c805908a6 0x89c0a781510f4a 0x20e43f180ff0866)) (q (w 0x14d402880b70046 0x14fc3e085251082 0x2ae1c380aa80a3 0xce402c80171476) (w 0x1e9461f81610016 0xd343fb80630766 0xc8440987e306a6 0x20ec2af8b48844f))) (q (q (w 0x245451b82270a56 0x14bc1ff87070e1a 0x20e441980c31026 0x144043894f0046) (w 0x179421a83e10866 0x89e4328835016e 0x28ec018803912d5 0x176c113830b09fa)) (q (w 0x2dc06185e5086a 0x1f0407f87c100a2 0x21c14388468073 0xe441b80231072) (w 0x3c447f40519066 0x211c25482e10f0a 0x20dc03187c1010e 0x14401188390072))))) (q (q (q (q (w 0x172449d899280a3 0xeda05bc3230b8e 0x8c41c883b0f16 0x25440288039106e) (w 0x2a6458040c38f82 0x19244004227984e 0x1dac35389d7038e 0x2d242bc89eb0ee6)) (q (w 0x14b4061853509de 0x8fc02880231072 0xffa028c7c112a2 0x20ca061c47707c6) (w 0x46c0ec405180a2 0x55401781188237 0x300c41a896d1076 0x8c41c8847050e))) (q (q (w 0x254401c8837010e 0x2d22017c8330f82 0x741f884110226 0x178c29c807300da) (w 0x46c41a883b0f4a 0x8c41c82871806 0xa7401c8837010e 0x1f04087810b12a2)) (q (w 0x2104419802f108e 0x17044fb401d80a2 0xa1c419402f8e62 0x20d40118839010e) (w 0x742238837089a 0x2d4c637401d908e 0x17cc3cb8a8711ee 0x743e040238eb6)))) (q (q (q (w 0xe60708342803b 0x11e426583730c11 0x21e263895480a3 0x8e2087c2df0c9d) (w 0xb7c3ff41138aba 0xce62478b688473 0x7c415080770091 0x74421404981fe)) (q (w 0x13bc2998568803b 0x97c17282aa868b 0x17a421d42ab8bf6 0xfb44fc833d16ea) (w 0xede27785e7001e 0x104608c80790541 0x35443682df1909 0x5fc348868f0cee))) (q (q (w 0x121c4ac40d5804e 0x25946778a228a5f 0x157e471862b072e 0x192a2b0c72509ad) (w 0x4043ee448b8916 0x10b6130842c8bf7 0x192644f81bb1121 0x1cfa325c4770801)) (q (w 0x269a06ec0ed01ba 0x12dc23546778be6 0x19fe013893688d7 0x258427d83170aed) (w 0x13ea340c53509de 0x123c0728a1d03f6 0x154c154468f82c6 0x14d427785e3142e)))))) (q (q (q (q (q (w 0x4fa348cb930c72 0xe144b0828304fe 0xe2627685770712 0x13b619e85e90fb9) (w 0x1bae547892d1635 0x2e5237ac2690cad 0x145a37cc59903b6 0x17c2dd46fb8b36)) (q (w 0x13ec0c68b9480bf 0xd744f78577063e 0x14640ed81ab0d8e 0x14662778a170a36) (w 0x2e522ddc05d0295 0xe841ee46c78aee 0xd7400582ae8e27 0x25844f781ff031e))) (q (q (w 0x14d427785e3168a 0x1d6e18d8010855f 0x22b23b2c1db0aa5 0xe14157476b80aa) (w 0x1e2e0ed8b950d8e 0x1bda3cacaf502dd 0x1a40a887f70e6a 0x1eee08287dc8f4b)) (q (w 0x33423e0c2c70d65 0x126c57b47e187ae 0x124c24180108fc7 0x124e4048b568907) (w 0x1fae2c883370a39 0x4223f7ca990e79 0x1ffe185846117d2 0x964404c2c504e9)))) (q (q (q (w 0x1a4453f878a9027 0x1a4629a84ef089e 0x202209bc49f026d 0x22bc32587110d82) (w 0x6ec1f183f90d22 0x9646a988a1009e 0x127e3ed8513003a 0x192e18f89911a75)) (q (w 0x1dd439985f51261 0x6ec1f1800511de 0x1ffc1574775809e 0x1dd438383ff0616) (w 0x1b441b68361183e 0x19640ee8bc70a06 0x220c002849f04b2 0x20b4289801d0e46))) (q (q (w 0x228402783e31aa6 0x2c32542af9192 0x4241578535138e 0x13c1fc85e309de) (w 0xabe45085131aa6 0x1f6c1578691115d 0x22840278d530a26 0x1d942bb42af87f2)) (q (w 0x13ec1c285af0552 0xb14139817912c2 0x178c3ed84471726 0x6c412c82af07f2) (w 0x42429a84ef0c0a 0xb141858a2c893f 0x111c5c985af168a 0x22bc23b81090fb6))))) (q (q (q (q (w 0x1afc4c382af0b72 0x15de24f86c10f22 0x2a7c3dc83cb0b51 0x25840c78031015a) (w 0xe2c2ac838506fe 0x87c11586c7172a 0xaa42a9852d03b6 0x1af43b6857711a2)) (q (w 0x14d40848579093e 0xfe42f1860509de 0xc60d8826b1106 0x15d454d800d0de9) (w 0x7942cb8b950ade 0x3162006c4ef03b6 0x154c2cc8b0106ba 0x18cc37d40ad89de))) (q (q (w 0x14d4084800d015a 0x235c15783f90bc6 0x3613581b10062 0x36006829d1059) (w 0x1f6a018c63506cd 0x354c416400d801a 0xabe2dc88ae815b 0x72006c00d0a29)) (q (w 0xa6400e43cb8536 0x99406f8284893f 0x176c54c830681bf 0x15de07287da8aa7) (w 0x1fba2d4c00d1126 0x2fa4357464b8066 0x23444b2853906da 0x142f1823f046e)))) (q (q (q (w 0x28e420f46919192 0x1b4c47a88ef0522 0xb7c16d869105ee 0x220c0548b8516a2) (w 0x204a054c2c504b2 0x3436a89730ce6 0x462148c2c504b2 0x23440ad85390c96)) (q (w 0xa44330811d0f72 0x178c05480f101e6 0x19640068893089a 0x2a616282591106) (w 0x46401c806d060d 0x4e404981f88523 0xc6401b8a9b0273 0xa446ab810b09ba))) (q (q (w 0x2a40a781510f72 0xf8400e881111ae 0x103c1f783f10bb6 0x228405687db089a) (w 0x224c2d488af15ee 0x95453740a9801a 0x15642cb83af0ef2 0x1a6432589c7101e)) (q (w 0x14d408484fb1482 0x1814100872d145e 0x176c1f883ef0152 0x178c3ed844d081e) (w 0x16a457b830b006a 0x6c4441800d1126 0xa7a054c513015a 0x13bc29a83590d1e)))))))) (q (q (q (q (q (q (q (w 0x112453f85e30362 0x144c00688930152 0x123c31f40a9815a 0x13ec30b800d1126) (w 0x3401a84ef0a6a 0x16bc27d410b8152 0x3401a84ef0212 0x2ff45c241f98a72)) (q (w 0x102c0fc8b9084ab 0x42c00688930152 0x224c054840b1726 0x10fc20640a9801a) (w 0x2a44b0410b87da 0x842006c00d006a 0x8ec06a40a98486 0xca421040d58d9a))) (q (q (w 0x9c4a241f981ea 0x143fe8b851226 0xe02108c2c504b2 0x19da18cc4710bea) (w 0x3d407986c114b2 0x1e143cf8259058a 0xa6417081d9003a 0x3425481b1000a)) (q (w 0x9d407a867e8653 0x1b044e88ba704e6 0x7643cf87990d9a 0xb1412c800d0952) (w 0x2f221acc299003a 0x1d8c25f8a910932 0x1eec3f5849303e2 0xfb40068a6b0322)))) (q (q (q (w 0x14f41ac87cb17a2 0xa6400e87c90f7a 0x8041a38bcc86b3 0x1f240d883591386) (w 0x3b40ba43598532 0xfb43dd87e308a2 0x1f241a38bd10f96 0x1f2c31f899e82eb)) (q (w 0x1f540ba84c50f92 0xa6429e829d06b2 0x1f540ba89c30652 0xa7414c81b106b2) (w 0x64448a82fc82eb 0x17cc21289a90f0e 0xbc406a827285fb 0x35612c86dd0d82))) (q (q (w 0x2de437f855b107d 0x1e443cf871f0c16 0x1428183e101aa 0xb842cf85f304b2) (w 0x167c0668bbb058a 0x35600e82c505c2 0x2bdc506847f1791 0x3543e583ed101a)) (q (w 0xb14170859f019a 0x18d43ea876b001a 0x1f342248a7f171a 0x1f443e4801d02ea) (w 0x6c42f1829d0532 0xa743e540d58a7a 0x30ec250898e82eb 0xca628f8d070642))))) (q (q (q (q (w 0x2944257879716f1 0x1c8417e83010e4e 0x17cc29884ef0e9e 0x1f4402282c5001a) (w 0x142f18503053a 0x7412c853d0362 0x5d406a83e30532 0x11b40ac8348808b)) (q (w 0x14f42f184ef05fa 0xb1412c860507f2 0x35400e80cd001a 0x5d4170859e82eb) (w 0x74162859d001a 0x11614c80451ad6 0x1143b5829d1455 0x32022c0d507f2))) (q (q (w 0x35423b82c5122e 0x26025800882eb 0x1b045d38a1304ee 0xc0612c82e10d9a) (w 0x2f821a3c2c31685 0xb1449f8d0f1872 0x140ec89170f2e 0x721acc47707c6)) (q (w 0x1f643e5829902ea 0x3541fc829d1456 0x13243174045808a 0xe06180879e82eb) (w 0x1fac206c8531791 0x202c2b6856b034e 0x114007853d0c66 0x5e40a788de883f)))) (q (q (q (w 0x40c0908a090286 0x29dc42987631792 0x87c114822b0b2e 0x3c15d8a03034e) (w 0x1a52210c75109de 0x282431081790702 0x103427782e10ade 0x108420b8599034e)) (q (w 0x5ba206c25905c2 0x1b34369879f02ea 0x29740c88a1311ea 0x10341c683370d9e) (w 0x107c3ea8b490af2 0x11bc3ec800d05c2 0x14f4002847708ea 0xa6400e804501aa))) (q (q (w 0x27d20bac46d0fa2 0x1b140a78a51143a 0x6440e48a13136e 0x167c06685f304b2) (w 0x7416282e10faa 0x305c0788b848393 0xd2453b814f09b2 0x5428d821f0b2e)) (q (w 0x9642f184ef0ea2 0x2acc1708031003a 0x72429e844306ce 0x1f542cf80cd07f6) (w 0x3c06a83f91566 0x114221803108da 0xb8400e82c50a7a 0x11422180310ed6)))))) (q (q (q (q (q (w 0xa640ba87cd0a7a 0x13bc17e4015801a 0x96429e85e3001a 0x5414c801d058a) (w 0x1b340048ba682eb 0xb8453584250f22 0x2414641c9858a 0x1b34004c259051e)) (q (w 0x17fc13389ce8693 0x1e7c35283fe84cf 0x146c2bc83010e22 0x2b4c1fa826703c2) (w 0x28245a281790616 0x105c29e85e30ade 0x5406a8299003a 0x14dc022875109de))) (q (q (w 0xfee0ba87d9001a 0x31c06284a10299 0x2f243cf86570c5e 0x8ac2cb85790602) (w 0x7840f4851b0452 0x6243b183f504ce 0x35429e85e302f2 0x1d44277801d082e)) (q (w 0x341708537008a 0x25f428d40c5801e 0x1f32063c1e103d2 0x322c2d085791692) (w 0x1e7c1ff85c11406 0x284c36286cd127e 0x7942ff8b770322 0x31d43b18033018e)))) (q (q (q (w 0xfec06289610616 0x13bc3a88537001a 0x1141fc853d0bc6 0xa6400e80d5001e) (w 0x3160ba87d9002a 0x1b7a018c4430061 0x2e9c50980f10322 0x3162ce80c4818f)) (q (w 0xf4c39b8be30f41 0x72c509899b0d96 0x743f585910322 0x1f543e380150532) (w 0x1f6401887cd018a 0x5629e804502ea 0x1f6400a8c0b083d 0x3406287d502ea))) (q (q (w 0x40439f4015853a 0x17c26d84cc8063 0x2e4c29a84ef0bc6 0x6444e58680808b) (w 0x15e450b851b03b6 0x1b5c48a89f30c56 0x14d427785e30da6 0x2dd41e88338818b)) (q (w 0x1a64101833b11da 0x10544fc8baf0bbe 0x2a4409d840f027e 0xaec0a7848f01de) (w 0x14b406282f105ea 0x3417085f30f8e 0x1f642778535053e 0x29fc3ea823f04f2))))) (q (q (q (q (w 0x1efc00785e30892 0x230c69d40c5802a 0x13ec4d2818d0506 0x35629a84ef168a) (w 0x3541c481db0cb9 0x14d427785e30552 0x3140ac859d002a 0xb1400e82bb0f9a)) (q (w 0x5e45ee40d58fb2 0x178c4308777138a 0x8fc2ce853509de 0x543df87c70a5a) (w 0x1b643b686d713e6 0x71c031821c82eb 0x62c4d2831f06f6 0x2f745a28179031a))) (q (q (w 0x8fc2ce85350ab2 0x543df87c70a5a 0x5d60ba86d713e6 0x28942f985790211) (w 0x23dc3b681750c16 0x14b42ce86d50db2 0x42600a87bf0f8e 0xbc40bac2e10019)) (q (w 0x1efc11f80c50212 0xa7c3ec8159002a 0x3563e680d5002a 0x4264e481d51445) (w 0x50c25b82b31645 0xadc61b8057028a 0x7a4009832904c6 0x5640228593138e)))) (q (q (q (w 0x3414f85f3068a 0x1f5431c8b8b0f96 0x178c277853501aa 0x3143e48015001e) (w 0xa4a022c7d90f9a 0x356002828f085a 0x31451586350141 0x139a022c7cd008a)) (q (w 0xf2a050c44f0e36 0x50e02280c5858a 0x111c31585790a31 0x14d45c989151346) (w 0x18fc0a188cb0da6 0x5d402285e30b3a 0x17cc3028015103e 0x9646434143801a))) (q (q (w 0xde41cb81088313 0x4265bc862b08ae 0x1e443cf84250c16 0x140c14d801d0312) (w 0x22940ba8045000a 0x342f98015103e 0x31602280c50286 0x111c14d805b1129)) (q (w 0x154c08c41438402 0x126c10a896f003e 0x284c45f80f101ca 0x7415e82c3174e) (w 0x21b4443844d0536 0x229400285e3009e 0x15644e241c78576 0x6dc0da84ef09f6))))))) (q (q (q (q (q (q (w 0x221c0ee827702f2 0x163c02586ad1752 0xaf41618ba71426 0x225414d801d04b2) (w 0x229400285e3038e 0x1db436086a70d9a 0x8fc17a814f0f36 0x207c29a879f0dba)) (q (w 0x6de0aa81c6836b 0xc1c148805d0bd1 0x4fc10280370116 0x23d436982f5029e) (w 0x176c46e8385036e 0x2a444b784150bae 0x113429a80e50936 0x207c2f1804f110e))) (q (q (w 0xcc5a2405d8576 0x38401681190c2e 0x10419a8350805b 0x21dc03d852d061a) (w 0x207c28187af078a 0xd42045c0631152 0xc341df8a010642 0x1b443b81e30a5a)) (q (w 0x207c2f180630116 0x22e44a84471152 0x1f7419e85db16e9 0x2594045811919c2) (w 0x17e42c185810dd2 0x1284316862f06d2 0x221c189802d160e 0x7415e82c31752)))) (q (q (q (w 0x142f1829b06ce 0x111c0da82bb114a 0x28dc006805d112a 0x1b4c17a814f0d92) (w 0x50c454823f11ea 0xf2a016c535103e 0x2c1a045c0f1174e 0x12842b7894f0022)) (q (w 0x15e40ed862f172a 0x297428d8b77066e 0x74509819109de 0xb404585350536) (w 0x6d402e8895088e 0x22a411f800d0bc6 0x2d12016c81f0286 0x2c1c3ad88a70ade))) (q (q (w 0x31c0458337129e 0x178c223829b003a 0x3484317405d8a6a 0xa6c02d408b8322) (w 0x12840458a1280b7 0x225414d805d003a 0x178c277853500b6 0x1b4c48a88f5001a)) (q (w 0x50c454823f05e2 0x3143b5881f005a 0x5d4022800f002a 0x2b040848b1a805b) (w 0x6243c8879f084a 0x16e16280050be6 0x1a2c3b58503001a 0x1760228175005a))))) (q (q (q (q (w 0x113c02e8a7f104d 0x17600a8045005a 0xf2a018c031160d 0x2f0202ec04500ba) (w 0x322c5098581032e 0x152447a897316f2 0x1b543c8879f016a 0x6245b786eb0da6)) (q (w 0x17cc002823f00ca 0x22e162859f04b2 0x14d427d816303f5 0x18342ac846d09de) (w 0x7416285f31636 0x2ab2062c76b0536 0x2e9c509827319de 0x1e1c36686c1122a))) (q (q (w 0x33404580c50f22 0x7412c82c50b3e 0x1428185f30536 0xb4345876b00ba) (w 0x3400a804502ea 0x3642fd8302805b 0xfb457b810b16ae 0x17631f8b92808b)) (q (w 0xc601880fb160d 0x24e2045c0ff1589 0x1f2c1f6846d01de 0x31e0088574818b) (w 0x3206cc3d31335 0x30043b3891503b2 0x8fc3e587c70a5a 0x2d242bc80150f7e)))) (q (q (q (w 0xfbc4dd4109805a 0x46c0ab87a08287 0x6d61ac87c8832f 0x65c29784651791) (w 0xb442c887bf01de 0x164c0078015001a 0xb40da802d1692 0xb8402d801d001a)) (q (w 0x1f2c08487d5001a 0x181400a85030f7e 0x65e0ad87048213 0x18fa0dac2e100b5) (w 0x13ec18f89a30b5e 0x13bc26285e312c2 0x6de0168b490a6a 0x3435b891503b1))) (q (q (w 0x7412c82c504e6 0x71e0bc802d0316 0x71c0e5c29b031d 0x71e3028015036e) (w 0x180a0e5c0150395 0x62c1348a4b07ee 0x13bc0e581df0ae6 0xd841ae80130a6a)) (q (w 0x72c4ca89608397 0x542f189c7038e 0x14d427781090c0a 0x2d24199802d1692) (w 0x542f184ef0a6a 0x18645fa41c7805a 0x96400286cd0312 0x75614d81088397)))))) (q (q (q (q (q (w 0x25840db89ad0155 0x1eb40bc8783011e 0x47433089fb029e 0x3f43b986dd0d82) (w 0x271c4f5800b1532 0x181426285e310ea 0x15e429a84ef0212 0x74162802d1692)) (q (w 0x207444d823f03aa 0x32055c015038e 0x1814281859d036a 0x20740ea801d0156) (w 0x172055c015038e 0x111c302802d098a 0x17600a829f0156 0x14d45ee870b12c1))) (q (q (w 0x27ac3b488f7127e 0x1f1c11f8b490af2 0x1f2423b80150f7e 0x41436f4109805a) (w 0x7040f18191067a 0x12840848179031a 0x14d43e484770996 0x1dcc353852d078e)) (q (w 0x15e44f587710e6e 0x1f1c016823f1692 0xedc00a87bf0156 0x215c05580150a6a) (w 0x17414d805d0156 0xa6c02d801c80bb 0x1f54413800d05c2 0x181400a850300ba)))) (q (q (q (w 0x42630281b480bb 0x31623b80c50f91 0x206a0dac92f0f8d 0xbf42d784771496) (w 0x13bc5a48b930cda 0x29ac02d81910fd6 0xa6c00e8259058a 0x542f18503088e)) (q (w 0x1674055802d0c0a 0x71e02e81750a72 0x8c3928ae10d9d 0x1184232830b0f92) (w 0x2f2449f873706da 0x98c30087970f3a 0x1f1c06281e90c56 0x742b485790b26))) (q (q (w 0x16c2778b49074a 0x17cc0e387d10f7e 0x3c00285e30a06 0x105c0168605002a) (w 0x5d429c859d0156 0x283a011c00d00ba 0xebc1d5842702ae 0x101c5e48a2b0b2e)) (q (w 0x10ac0a6405b88be 0x89451584bf08c6 0x165c115840b1792 0x9f417481e912c2) (w 0x1e8402d89cf04c6 0x3c2f1846d05f6 0x1f545ec8b9305c2 0x1f6414f84ef120a))))) (q (q (q (q (w 0x5400685350046 0x1f644b4802d1692 0x16e00a829f0046 0x16c2fe85ff0e05) (w 0x2f640168b49001e 0x8c3ec8015053e 0x19d202dc4ef0a6a 0x15bc5048b4504fe)) (q (w 0x1f6400a829f00b6 0x16e29a84ef0046 0x14b410b80630de1 0x5e411583210616) (w 0x8945a287c7135a 0x15bc504838b0b32 0x13bc26285e306ba 0x8fc0168b490a6a))) (q (q (w 0x1f6402d86330faa 0x17600a87bf0046 0x17a43c1814f0369 0x128424840ab874e) (w 0x14b449782ad029e 0x8ac3e3823f078e 0xb841b28599132e 0x343df86330faa)) (q (w 0xb45a48579002a 0x31601187d900b6 0x17406280ab1791 0x15e402d86330faa) (w 0x1f6427785351692 0x5401685e30f7e 0x16e00682e10046 0x18ac2e18a1b0519)))) (q (q (q (w 0x1dcc3b386cd122a 0xe9c170852d1802 0x15e4006802d047e 0x25fc0f8887480bb) (w 0x2c0a78aa30952 0x14d42f48b010f06 0x178c11f805d09de 0x341708015001e)) (q (w 0xeac2bc805b005a 0x111c045405d874e 0x1fb45518a630157 0xb843c1814f02b6) (w 0x15e402d802d001a 0xe9c2f184ef0bd2 0x17602e80150a6a 0x3161168a6d154d))) (q (q (w 0x2a8c25480ab1135 0x14c0628783029e 0x14d452e85e91602 0xe8402e882709de) (w 0x15e42c883af074e 0x3417080150bc6 0xb45a4805b005a 0x1a641f681ea80a7)) (q (w 0x2ae10086f880bb 0x17444588910ade 0x8c00a84470536 0x14d4277805300b6) (w 0x1eaa02ec02d1692 0xdec36e81970cf6 0x15bc6028b450f3e 0x8c32488851492))))))))) (q (q (q (q (q (q (q (q (w 0x15e402d800d05c2 0x14d41b7802d1692 0x178c029801509de 0xa6c13d414d8716) (w 0xdbc0058017029a 0x16c00a85e300ba 0x17629a84ef00a6 0x14d4277829b0155)) (q (w 0x2e54290847c8157 0x15bc5a283830536 0x8c00a86491462 0x14d4277805300b6) (w 0x1741fc802d1692 0x5d62b780aa829b 0x2c1c25083810c5d 0xc6c27d837502f2))) (q (q (w 0x5d431f84610b5e 0x8c00784c5002a 0x15e4277800d05c2 0x2e4c20b802d1692) (w 0x16c14d801d088e 0x31c66541758a6a 0xfe40a6829b02ea 0x14c277853500ba)) (q (w 0x14e02d8023002a 0xfbc0f28269139d 0x8042fe85750b32 0x14d4277836106ca) (w 0x19ec0cb87b680bb 0x16c4586879f0dba 0x20ac31f81b7180a 0x2e4c14d805d113e)))) (q (q (q (w 0x341708023098a 0x2d242bc836100b6 0xdbc0058013005a 0x14c1b284ef0a6a) (w 0x1eb2009c5e3002a 0x1b5c43a889b1206 0x17655182f50952 0x31402e814f0445)) (q (w 0x1c4c190805914da 0x2d142b2822516e2 0x11343248a49063e 0xdbc113800b0026) (w 0x8c00a84c50bc6 0xd9402d800d05c2 0x14d4277805306c2 0x360168b490af2))) (q (q (w 0x7940228cb104d1 0x2ac32b85990c2e 0xd9400785e30402 0x2d24277805306c2) (w 0x14d414d8015005a 0x16c00684471726 0x2b4c060831e8027 0x16bc27d8b45007a)) (q (w 0x2e4c27680130c7e 0x2d24006844707e6 0x14c1b084ef0a6a 0x131400a85e300b6) (w 0x3312006c00f005a 0x34ac18240138ed2 0x10244bc40158906 0x5c54140238bbe))))) (q (q (q (q (w 0xf5c5b4402d8036 0x14e2c08934808b 0xb202cc93f09ad 0x244a02dc489093a) (w 0x125c016405d857a 0x31a4509402d890a 0x3062478a908157 0x3161fa81030869)) (q (w 0x244a063c6350bdd 0x2ea0a6c25905c2 0xb6c08740bb8332 0x5d62f28a72821f) (w 0x28427383cf19a1 0x281c4c788270942 0x113c22c882d0be6 0xc9c262804f0ed6))) (q (q (w 0x2860b1800d1042 0x18e44168a07104d 0x1dac00688210142 0x2864a884c5009e) (w 0x217a0dac9d313b1 0x1b3450541b7891e 0x7561e38818838f 0x2f20efca891031)) (q (w 0x77c41041e1887a 0xc7435c41e3801a 0xee425384ca83d7 0x80607287be83f7) (w 0x80e26e82150e01 0x20a2102ca850965 0xc743804217801a 0x88e164801c843b)))) (q (q (q (w 0x137a077c0ef0039 0x80450642258972 0x1c02100c43f07da 0xf6404181971006) (w 0x53c0a887a30072 0x65e07f8447001a 0x1efc0cb86b51371 0xb14100881b08ee)) (q (w 0x720cbc82b105a 0x720cbc19711e6 0x2084100c29b140e 0x20ac4138227801a) (w 0x65e3df8197105a 0x1efa114c0e51419 0xc5c20a426792a2 0x113407282698932))) (q (q (w 0x14fc32d42798f7e 0x10bc38a88270f12 0x18c40ee8c1f11b2 0x208c40a881904b2) (w 0xf8c1b6800d1042 0x207423b82c50c9a 0x9e440d882b032e 0x18c40ee419792a2)) (q (w 0x65e0cb87be84f3 0x193213dc0e30039 0x38c00e827d858a 0x38e066882b08ee) (w 0x1efc07180e51035 0xf0c2ad81cc81c7 0xa66148850e839b 0x1efc07f84471006)))))) (q (q (q (q (q (w 0x1f7c0a781510f46 0xd0a14dc5e5001a 0x20944a8429f82b6 0x1cec36e81550296) (w 0x1c0414f87a317c6 0x13040458b5d05da 0x19b407f8cd11006 0xa6c4158477001a)) (q (w 0x111c40c819701c6 0x334214fc7bf1036 0x872154c45d0982 0xaa40a08ac90206) (w 0xa7c57b81f7032e 0x2c843df410381c6 0x7de132801c8283 0x87616289171059))) (q (q (w 0x2074415846d04ce 0x11343df42658206 0xaa646c8818853f 0xab62fa84711285) (w 0x208423c8ced0cc5 0x1ad410842b3801a 0x205415682b30dfa 0xe3416284a11046)) (q (w 0x84640e840f07c2 0x1e8c3a281410521 0x1efc108814f02a2 0xfc466883ad073e) (w 0xa7c20a840f07de 0x20ac3ef826504ce 0x50608180e3032e 0x208441687171031)))) (q (q (q (w 0x20ac0a0881b001a 0x26ca0a0c103103a 0x20b453186b5188a 0x207400688211032) (w 0xb1413342118206 0x846415821104cb 0x334446380370271 0x10540a187010406)) (q (w 0x9ac226885118f2 0x54413387a30f7e 0x11dc40d8211029e 0x38c0a0819708da) (w 0x40c40e821d1056 0x38e3df89511056 0x12ec426817119a1 0x112c073848a8273))) (q (q (w 0x65e0e8835a8283 0x72074c0e90039 0x3ac00e41d1850a 0x36e06d801c81d7) (w 0x72101c2810039 0x98c00e42118506 0x98e165801c843b 0x72133c2cd0039)) (q (w 0x62c00e4187830e 0x6360c6801c8317 0xa82140c26b0545 0x9ac0c7428384d6) (w 0x9fe13f801c831f 0x72142c2d30039 0xad400e429f85a2 0xa8e4f3801c8543))))) (q (q (q (q (w 0x72156c8570039 0x172c00e42b39092 0xb2642d801c856b 0x232165c26b1741) (w 0x6cc00e408d84d6 0xb361358a1c8367 0x72168c3db0039 0x135400e41cf839e)) (q (w 0xbf6284801c85a7 0x1220dfc1bf0039 0x9ac208404984d6 0x37e06f801c84d7) (w 0x72182c3450039 0x34444401d8046 0xe5c0bb4023911e 0x5de2f9862b11c6))) (q (q (w 0xc1e011804f112d 0x87610e826303a1 0x732131c2bf0f81 0xdf43c041cd88f2) (w 0x8f4581431388ba 0xb2c29f80c6862f 0x223c14e844f0637 0x264a194c88f0796)) (q (w 0xcce4c6828d0b8e 0x1220ddc04f0375 0x126222800d0976 0xcd64b9893f1381) (w 0x31a219cc0ff0875 0x1b040eb8d510586 0xd0e0cc8a6a83af 0x3444e4345903a)))) (q (q (q (w 0x31f21a2c345112e 0x1b2408a83518e92 0xb84509857b06c3 0x226c29488a106cf) (w 0x225c40e81990636 0x11b4490431b801a 0x17cc4d489b713c6 0x227c16288a105c2)) (q (w 0x6641e582590636 0x2074227800d112e 0x66417081148637 0x14a41b7c57b06d3) (w 0x228444d85f306eb 0xc6c31a8639113e 0x22740068897103a 0x9f218dc89d053a))) (q (q (w 0x33920e4c4770392 0x1b041a489fb021e 0xb84083410f81a2 0x90c0a88510820f) (w 0xde614e889c8693 0x1d021bec57b0f4d 0x122409a822d015e 0xaec30a82f102da)) (q (w 0x145c16589a30c86 0x18cc33d87ad0a7e 0xd9c47a889b0da6 0x66445082e11426) (w 0x225444e800d112e 0xde40aa881d0636 0x227c1a288a0815f 0xde418d8895015e))))))) (q (q (q (q (q (q (w 0x2bc2958874815f 0x207444e800d112e 0x2be44e83cb06f2 0x30b209ac3510d91) (w 0x93a165c19906c2 0x98407b41f783ee 0x6440cc8d34849f 0xd1640385ac8637)) (q (w 0x23bc4c689f10835 0xd46253857d065a 0xd863d183b316d1 0x13921bcc0470ca9) (w 0x126458443818792 0x13041ca89d8870b 0x20a421f83ed097e 0xe2424d80bc8713))) (q (q (w 0x1fd21c4c8290fbe 0x20a4081881f0fbe 0x12d40da438b8712 0x10fc1f6838b0972) (w 0x20a41c48103103e 0x1efc1138828836b 0x138c0ae87be844f 0x20a431c84490713)) (q (w 0x20b41138827091e 0x18d42468388844f 0x20a4224822700aa 0xe263198516844f) (w 0x207441481e31059 0x78e113881f036a 0x126c0f18517104d 0x20a4113881f01c6)))) (q (q (q (w 0x18cc0ef882683c7 0x207c071882d03c6 0x20a40068821044e 0x20b20efc1b5103a) (w 0x20a400688210736 0x207440c81df0942 0xeac2da41e3836a 0x159428b8395073e)) (q (w 0x209c31981df0a7e 0x35420f1c82903c6 0x1e7c0d086cd10da 0xb1412c8b7913c6) (w 0x17cc3df83cb0d6a 0x344108815105a 0x12840da881d1052 0x6d60f1882b03be))) (q (q (w 0x3344082836b02e9 0x12ec0b8813909c2 0x110c2f281651562 0x2c3c40e88290f46) (w 0x140c40c87090736 0x1e6c3b6857b0b3a 0x23dc2128477103e 0x6d440d8c5f0f2e)) (q (w 0x1ad4317413984ca 0x7cc2d341658af6 0x5c6161823b04e6 0x8ec2d381f505e1) (w 0x78e600881883bf 0x1b943ae8c430795 0x78c17785a3099e 0x15643118635103e))))) (q (q (q (q (w 0xaec0ef882b1046 0x18d40b384e883c7 0xecc3f681d5103e 0x20ac0f185a50b4e) (w 0x206c0dd881d088e 0x43c5aa4167836a 0x208c3df81670796 0x1b040da881b0376)) (q (w 0x23840cf86dd03be 0x1e743b687370d6a 0x15ec0b2879f0f36 0x167438481391052) (w 0x40c40f410f8a06 0xf8c15441038b72 0x20a41c48103103a 0x209c0da881b13a2))) (q (q (w 0x1ad44714139821e 0x6d440d881d0376 0x59c081882882cf 0x43c41381390f32) (w 0x4e41c488288273 0x20a2087c10f104e 0x4e60da881b0142 0x23e2087c10f1059)) (q (w 0x85c4104167878e 0x2d74668410f821e 0x1efc223866d1682 0x213c1b681070536) (w 0x205441186b30ac6 0x38c30281b51036 0x7d42c58c00820f 0x15ec29381070476)))) (q (q (q (w 0x10cc22387be820f 0xc842e1828f01e2 0x1b3448a86791916 0x41c2d287730ece) (w 0x15ec29388290d6a 0xa6a083c3c71042 0xc345458405019a 0x1284255810683ab)) (q (w 0x5d41af834083c7 0x19e20bac5e50886 0x1143d141f38d6a 0x33440f98767161e) (w 0x12841c6839102ea 0x110c410857b0a4e 0x138455887e0808b 0x1284258815f08aa))) (q (q (w 0x19c4394881f082e 0x16ac2d287a303de 0x207c2218823161e 0x138c15d870e83df) (w 0x20ac2f886350c3e 0x1b742bd8c2f0c56 0x1ad43b389150ee6 0xd840f741f38886)) (q (w 0x110c02281f3161e 0x12840f1881f1052 0x20842bd8527021e 0x5d46684045842e) (w 0x1e8c5b483d707a2 0x1db44148443161e 0x15ec2938add0f36 0x7520f1c2dd1042)))))) (q (q (q (q (q (w 0x1db439b8b3f08ea 0x1e5c3cd879d127e 0x20a407186051166 0x207c1e384a50956) (w 0x6d440d881503c6 0x20842bd85270942 0x1efc1908c4e83ab 0x8d460087670cf2)) (q (w 0x78e2bd852705c6 0x7be41084a11052 0x8d458783610b55 0x1284414844303e6) (w 0x207c410857b0a4e 0x85c0ea804503de 0xe240814045821e 0x206402288271052))) (q (q (w 0x40e0718828808b 0x2062022c0451059 0x207c40d87bf0142 0x6d4524882901c6) (w 0x5d2022c045103a 0x209a050c00d06ca 0x342dc88210402 0x11424a882b1052)) (q (w 0x206409c881d105a 0x43e02084d681c7 0x282a071c0e30f7d 0x4da09cc2e7033a) (w 0x40a09bc9a50706 0x40e071881f0c0a 0x128445981e3020d 0x3441081650af6)))) (q (q (q (w 0x206439789151052 0x6d440d81bb103a 0xaf419a879682cb 0x15ec0f181071166) (w 0x3414d8821019a 0x128426981bb103a 0x33441c681650996 0x40c4158489093a)) (q (w 0x20641e3804508da 0x38c40f81b51036 0x232022c829105a 0x20a42f2853f0c66) (w 0x6ec40e8045104e 0x40c41581b51036 0x190a022c7bf12a2 0xd640dd408d850a))) (q (q (w 0x31b41c0806a81c7 0x77432386fd0cce 0x11d41a68047019e 0x40e1e388711002) (w 0x41e3c0800d1999 0xb220b2c2870375 0x245404241758c82 0x1832042c57b131a)) (q (w 0x17d440241b594a6 0x78e034828a83ab 0xd5c1a6802106f1 0x8402380d283df) (w 0x2282023c357069a 0x4fa069c893009e 0x23dc4744137826e 0x1d6c59741f3927e))))) (q (q (q (q (w 0x18c437f41f58022 0x10940ea86fd13ba 0x17cc47b8c7314a2 0x34412c83e3058a) (w 0x27c1a74201819e 0x1bf452281530782 0x251425684190d12 0xbc45d38cdb12a6)) (q (w 0x1bbc38a879705e6 0x33c10086d50d8a 0x17cc1f182c501a2 0xdda04fcd4d050e) (w 0x1d5c2018b1b144e 0x1aa44c386d50f22 0x11ec35f89730d82 0x9f45aa859f08e6))) (q (q (w 0xb142f98d4d013e 0x175430e409f87c6 0x159429f863309f6 0x85e0d886128403) (w 0x18aa0c3c1870089 0x2bc3e542279696 0xa1e579899284cb 0x40607d810110d1)) (q (w 0x1d9a145c3d30f01 0x30c0dd429b810a 0x1c603880448187 0x200a154c19913d9) (w 0x3ee223800d01f6 0x25cc47b81b516a9 0xb262a18044836b 0xbdc16e82370d65)))) (q (q (q (w 0x8be1178c4305e6 0x1f32013c0270d75 0x36c09d42dd82a2 0x8d455540db8242) (w 0xb8e55e8620846b 0x1cfc173c53f10d1 0xc0e007830285ef 0xc4a1abc4c11735)) (q (w 0xb743d04313873e 0xe60b0803885bb 0x521acc35d08c9 0x3c018401582e6) (w 0x5ce2a487d28063 0x288a1aec52b18fd 0x35340dd435f8a92 0xa460b0829086c3))) (q (q (w 0x5a2054c3cd0151 0x96452f416982fa 0xde611e87a486cb 0x11214ec29d0089) (w 0x93402243838a8a 0x60e0c18044849b 0x1121c4c5410089 0x94c022438b8a76)) (q (w 0x926124804484a7 0x112123c2470089 0x1dc022407980f2 0x1d603a804480ef) (w 0x112037c06f0089 0x69c02241a5834a 0x6a60d48044834f 0x1120c2c1850089)))))))) (q (q (q (q (q (q (w 0x74c0224395893e 0x6be0d881ae808b 0x63a0e9c1b11429 0x6c4152418f8362) (w 0x1ee0d8807a854b 0x9020d8c1b10505 0x15242af42418b3a 0x159417384f88507)) (q (w 0x1ce418483030e7e 0xe6e0c384fc85cf 0x17cc305816b0f21 0xe6c173873d058a) (w 0x13f40bc84f90ab2 0x5ae17b83030612 0x5ac0c783cb0ec5 0x21a427c84fd03fe))) (q (q (w 0x5ae17b83030612 0x13e427e81ff031d 0x213a0ffc3cb053a 0xb9e26984d10956) (w 0x3dc346800302fd 0xaf416186530c9e 0x68413a827719b2 0x9641468009051e)) (q (w 0x334a001c6c10d9a 0x110c11240f788ee 0xbde03381c4844b 0x3e607e80f902d5) (w 0xb64616895700c9 0x1b3c4a2836481fb 0x17d42ad83038dfa 0xc26162860d0c22)))) (q (q (q (w 0x2c4c05d82db02d1 0x23d4351828d13ca 0x66412c86b70d7a 0x1e44379899282d3) (w 0xe6e35b86c1131a 0x2d1a18ec31d0541 0xbb40a543a19662 0xa1c61643a78866)) (q (w 0x2cdc56d8678850f 0x3b40b543ab922a 0xe821d7c7e308a2 0x27c0dd43a187da) (w 0x27721dbc2e1013f 0xf0631880d1019e 0xf16409802713f5 0xe5c2ac87270c1d))) (q (q (w 0x13ac3998cbd09f6 0x153447b87490b7e 0x5e436286c9050e 0x9b44fd89e917fa) (w 0xb1412c81991026 0x163465e43978376 0x23bc4c68b130e66 0x96435b816911ea)) (q (w 0x840d68ad4879b 0xaec0bc82008043 0x204c13a8277115a 0x2b5432241ad84b2) (w 0x3cc4b986a3035a 0xc8c36286c901ea 0x964509809f1152 0x21540cc82e106ce))))) (q (q (q (q (w 0x34451852b114a 0x6b61df8806813f 0x21dc457809f0795 0xf4c02f409f853a) (w 0x22aa02fc4ef0a66 0xafc03e409f813e 0x14a40cc836680fb 0x5c00d816a8403)) (q (w 0x68426b40118022 0xf601e818e8037 0x4213bc565039d 0x13ea1dfc7e7097a) (w 0x5aa0c2c571030a 0x225203bc07100ee 0xa541ad43d9813e 0x40e1fe8102852b))) (q (q (w 0x7be06783fd03dd 0x101415d80cd026d 0x24fc18589a50f12 0x186c45c413788ee) (w 0xcbe197850a87b7 0x18421f8c0930021 0x1c9c0ea86fd0ab6 0x116c2be832e87ef)) (q (w 0x18342ad877b0b7e 0x11dc3c481d50c22 0x17144b3432f91ee 0x81c1bf83dc87f7) (w 0x20604080b30746 0x7ca059c3d90f99 0x32a20f9c5590616 0xcf40d4806f020a)))) (q (q (q (w 0xdfe0b08b08840f 0x7a40e081790439 0x8120e0c1910442 0x32643bf4205871e) (w 0xddc30840018002 0xdde23b88f70f12 0x17da1eec25904d9 0xb140c442c18582)) (q (w 0x1bc03a873e8313 0x1d666c877c80df 0x101e17685bb0681 0x42018c4410061) (w 0x39c0f54409871a 0x102e0b0800681cf 0xfb422080e91419 0x35c070873c881b))) (q (q (w 0x1c1f880b081af 0x1e412980e182ae 0x3841e9801087e3 0x322a003c253000e) (w 0x2f12070c54f0a96 0xf1c1be4185830a 0x1324117884e86fb 0x2aa44b2422f8956)) (q (w 0x3c0bc817b05c6 0x1046136817285c7 0x8c62c1823113d5 0x216202ec25b00b9) (w 0x12ac029425b8e96 0x1db411d823480a7 0x291c2c0879b17fe 0x160c6214235878e)))))) (q (q (q (w 0x213c14a8bff0192 0x132423a846f046a 0x2a8c1dc82948193 0x2ca436c423b926a) (w 0x12ac2638795052a 0xa5c1a3823a8773 0xa743e3423b80ba 0x22ea1a3c87f052f)) (q (w 0x7b41758423023e 0x1b0436e800d04ea 0x40a0f6c4d10e76 0x24fc4eb81038e6e) (w 0x34436a86d70db6 0x105605688d485d7 0xa544b285830a21 0x251c4af80e0852b))) (q (q (w 0x174332829481c3 0x14c367816f05d6 0x5be1e3847508de 0x2b3c15e8b830f3d) (w 0x32626482590192 0x1b2c49f8a370205 0x2406886c50d92 0x105c002816f0192)) (w 0x181420a80e105c2 0x1c3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,3434717672510530833112377367758066559683469317),(1,8782545832802514872084874456842280),(2,67),(3,8892312516217432768552),(4,11437368682001281228821),(6,2040039),(7,163),(8,14631420108),(9,15348200035464847687721),(10,1013431426019287174),(11,119860593524871),(12,139104396042404),(13,6896281739663130883595462037004308),(14,8744716073670656098356),(16,257513593650417501797993324549),(17,14227914836),(19,378322711207911430),(20,34155733401252737667211269),(22,1139542661952872654),(23,1589839394113216572),(24,72544072572557133366894724),(26,11073994836),(28,972861642219069573),(29,1044959372592316565),(30,887303695665373225),(31,959356890315292805),(34,8560081975006121230376),(35,812120100794327292645579333650),(36,69823768085940995202687029),(39,16979255381),(40,114860939934234693262360653),(41,38387564173818284277743648),(42,138555177050236),(44,1032474032692810695355735900166),(45,139104328851662),(46,279255616047022100),(47,77380329338918899864428689),(50,11806479219254102499369),(55,1080944184649654312),(56,84121834545192),(58,67132261031759413856219153544220033028),(59,84122438541352),(60,84122371432488),(61,648593671881523241),(62,309517049897614463419134779408),(64,4868332958840008307124918316834952),(66,124826276857169123924754470),(67,3657466509564528247292545026968602363369668674),(68,2576128491667288976621953020477446),(69,972895730905170073),(70,1139547611097366580),(78,549710667369788644338594611334),(79,123155570753623),(80,136904298946775),(81,8191327264458080379030),(82,572019281996005417),(83,572013783833526319),(84,508960090515537937),(85,51510160965159271914128184831625199622),(86,16711139368),(87,14362550358),(89,15034138720),(91,31435871731112847163596822),(92,155037179535383),(93,1333127619021185060),(94,9187478468785342161058),(95,4685936918815998263337),(96,123709555384467),(97,1531277205459083332),(98,1108007568621101203),(99,9335174032859749687512),(100,95044010363630346573378735743273925551756279598555156),(105,139102583947390),(106,93695662009124756369096708),(107,84122639843454),(108,626472924403076057561642172561),(109,990895282853142580),(110,131955690741894),(111,959370085729984564),(112,344405636524861143170760251235701753290792),(113,69825498636373),(115,972895731307454597),(116,117108257234996),(117,10000310324),(119,14295408692),(123,14020088505352818696245),(124,10268893316),(125,136903627317395),(126,7047219248239789645865),(128,1117010915356762244),(131,119860593524838),(132,4686036006255144116265),(133,1121517267924459716),(135,841840031871594702192673103892),(137,111225787599515054718165033),(138,38387896273771601955635238),(141,4686035998007800176657),(142,1441214007192395808),(143,279808000370424893023302664236),(148,999919526551429270),(150,9076770979996205965462),(154,11474428817081627369510),(155,8458388794210214603648135489921109),(156,1396185707030372359),(158,990895284665188492),(160,1013427027905290373),(161,120411020501140),(166,571990141581918228),(178,572010484829167689),(179,106390084321065885277790281),(180,93393689006828953293725737),(181,9798992004),(182,140754468946125),(184,911216960371609822567739047981),(185,4132561606655657492524),(186,9335169525961050464308),(187,63473212974266446591045718230008610878),(191,1315075283132653572),(192,77380587593332631518183569),(193,95118829854760),(194,626468995062066866895239528488),(195,11073388584),(196,1950127362289344553),(197,11611185204),(198,11074052148),(199,774709854475821097),(202,1121520016569286852),(203,262472305868936625203332784144),(205,1720444883154198590),(209,10847144907794660253702),(210,96218475716648),(211,127005338427432),(212,127004801294376),(214,2515298598248234991777954761556012),(215,126455515504681),(216,16643432489),(217,9335070434673411792948),(218,1032507282617525139290985037877),(219,9445746394417000472736),(221,8322211925),(223,16912449588),(224,49185310210178036911043230293551349801),(227,238048428597286),(228,4686035998007733428277),(229,8782545827965852218809440375291908),(230,4612194978516762591264),(231,72846562344937013605204020),(232,846774597487591476),(233,95668719894569),(234,1711436583985127484),(235,4828255632154450126863094850012084743646101510),(236,1720444885033295959),(238,14647097636781151133702),(239,111232981829720296198225965),(240,9187469458837174001826),(241,31434764813860839572635665),(243,279249567726436374),(244,102266259734690),(245,972895731307413637),(246,12504759119209004061318978496627297651926202944750792451817492),(247,67963434172373460583078148600001634325),(248,8523395679932774629508),(249,15385652018895737552981),(250,8892375598502147031173),(251,959349193935314996),(252,1540282755446284295),(253,12987016787981905879119),(254,1004422578101199045),(255,9187523508078875189380),(256,572019281995669545),(257,12684795956),(258,517290349306787930545568838176837355405360),(259,1040449721154461736),(262,1720545490481061935),(263,1720444882952527919),(264,11074183220),(265,1153060608063275196),(266,990909028627644563),(267,10200981545),(269,170434436784181),(270,102815344263220),(273,123709488275508),(274,9187564039927376830671),(275,314473646385444452012183388222),(276,972894631594926233),(279,53171695959888906963222652252062130217),(280,111225861386500695405223977),(282,172884047721941211696153895954762795827258),(284,309519165997544756919495286842),(285,1416251145350781404314624104437488252092678164),(288,7464738912279246670979978561396753),(290,277330607474187983474303238160),(291,97318524297256),(292,132503030849576),(294,97318390079528),(295,1252047978831732742),(296,1085469776657268881),(297,132503030603816),(298,122105418761064641456242710),(301,1035897740867534915),(302,9445872489157440684194),(305,1842040974185308206),(306,1753174),(307,139100906020916),(308,118761551667348),(309,614083547383455043128749334581),(310,11363757328498919055401),(312,1387141674136010772),(315,76473450493252542641373236),(316,8052371654595078839085860039049237),(317,10268876852),(318,563000536660877332),(319,12684927028),(320,16644243509),(321,519972560685230348484112524615078029770796),(322,16980090932),(323,31435871780650793260458025),(324,3657476037802967013552518815928230494878187526),(325,9150670547930928742545),(328,534853873785703163543575216273),(331,16710697000),(332,334876068736615101952359464885940806369425),(333,111528092841408203002986534),(334,16711360552),(335,103915527094324),(336,968391031027605556),(337,1139529467276443700),(338,16644243497),(339,18777455038867376406279992088407121925),(340,257522660963022026932721360904),(341,1878070867628875802),(342,14429610036),(343,1121528812795838560),(344,596755108650588329170550530184),(345,990910129816936500),(346,140754468692020),(347,9076816015442857910427),(348,135802438254779),(352,1711436584052023349),(356,16712015912),(357,38387453524891682654822441),(358,76171182140351087295758389),(359,4543789646985258791548578461524104),(360,1013430326977044532),(361,138548733771828),(363,9076811514592278274198),(366,123155504037921),(369,23112626427709380134107316689744313809728071606309),(371,8276094666464844360088008698380320),(372,16040583354),(374,15436669071),(379,89464347903039054343880709),(380,123709353918617),(381,508960090381336593),(382,1139528917520515124),(383,1153060609606950973),(384,15975452372269852434468),(385,144294679154193265947890660727594902978564),(386,132506654711860),(387,1139537163924963430),(388,4237311747681774469810706184014048685703135236),(393,136354408931537),(394,812186592599899358982828531782),(395,38387232159425111638810632),(396,4612122919274396909628),(397,9150657044827888492583),(398,968391028141760564),(399,116561924366468),(401,3800421132487279058966),(404,9335137992516515864660),(407,4650192679014545312837061555430286757042733060),(409,1022632168038130917407990292518),(410,15384998935372755279892),(412,9076798001593970114713),(415,68010194893611054185111712),(416,126457663250566),(417,4686036001307006246953),(418,500916249433725888358710319855722331242540),(419,589864),(420,34156213156237182746738705),(421,131956831232041),(424,124825760307802113252712527),(427,118761685901447),(428,1085494518420775117),(429,15053020595190753755202),(430,15237474527328594370601),(431,33853944744784538091667500),(432,572004987136761929),(433,279805582112943788293202976836),(434,122105418761066290992218134),(435,4685981958661636268070),(436,4686022494356885004329),(437,126457864577158),(439,4686022496006152445993),(440,136354543165644),(442,572024230469492777),(443,1032552009625782555438439956524),(444,257520847316015660612569964561),(446,911162256478245238453016535081),(447,8117490733720175542417),(448,1585320401457192977),(449,136905372803112),(450,7859236316688711581841),(452,16175145000),(453,132506789404712),(455,13577312602189103489072),(458,16710533160),(459,2476809144555742059695476784814182555683560164552261812228),(460,1153060607928680610),(461,765084727047614655724807225385),(464,74357424381469331945603206),(465,7637744768020833730696),(466,132506655056079),(467,69521425955105634350530710),(469,8377170021390408568896684271919166),(471,9335174016365934321798),(475,38387305874368004446765109),(476,95043005547803563779826540951826491713294783589294112),(479,77379554494590914934702240),(480,170158797820731854187705306005900068536341),(482,93091900174680231445192710),(485,16711360564),(486,498224729159437187670282039982888499716137),(492,123159664861280),(493,126458937704550),(494,1387177408263987241),(501,59489890207579535826670932936966340624),(504,8892312542606248779816),(507,8032775075259019681438149892390972),(509,15237479035875755606054),(515,8486502186286723874976),(516,14631403599),(517,8892253978218906919048),(518,968391031631585332),(520,51177813416251232398275582572271878185),(526,1540300897656692758),(530,1711437685778513980),(532,194067963543584),(535,279805582297442758076450619465),(536,986405427121127564),(540,3121521),(542,122609976647877),(552,139102718173331),(553,999896434793955470),(560,132506654974148),(563,31133049957880832490545174),(564,571990141582049300),(565,137454054760658),(576,9445872500154771898583),(609,31435871731111196553953302),(632,1139547610023633084),(633,77380403125888047138930848),(634,8597155632980245651604),(642,12581147889260707692582),(643,67405252188283597323616392),(646,3991987215448883082576913226881419789734461484),(647,4990042280206309504203040901742740),(650,16711139380),(654,1071984270166769830),(663,986405429000274068),(675,8191286718313780134033),(678,12654934865555545899046),(680,14093884496543895789647),(682,188022797295635),(683,25692699261630871540932613),(688,58492928148270350067500758414794063878),(689,4575283464424686731308),(694,9445872508950931685538),(699,14295408766),(711,1396185707030372393),(716,131957436039342),(717,1139543212379840724),(732,136905372737751),(752,69823546729544850930417811),(758,1139547609352544409),(765,8523368657784918974599),(780,1396163716596441095),(781,139103657795686),(786,3023159),(787,9150274191577006022788),(792,463918595878305799),(801,1139547611097366716),(802,378313914779222020),(803,1769950938648330244),(804,138552828133500),(806,4612100396326377136148),(808,1823994134176776196),(809,3318039),(810,1842008532686258180),(812,3210102804130436554759),(815,114860497212371975625351241),(818,572019278640160788),(820,3350793),(821,846779545021481100),(822,136903896260761),(823,1153045214162190541),(829,1441221706256818193),(830,1153060608666992819),(833,69517404073944176476626992),(834,3350811),(841,3350821),(843,14906410425567597264928),(844,119861063303365),(845,3350823),(848,13023869716791220813832),(849,3481897),(851,3547433),(852,14352044320389790793794),(853,15385147558008749203492),(856,1819512527466643500),(864,3547445),(865,1531305793096949842),(870,3547447),(871,14942340130748496445506),(878,3547457),(881,3252549),(914,12987079838376689000521),(918,77380587629354832205881492),(922,1072087508048020365558646218760),(923,3514721),(927,131951194325124),(929,572010484828905494),(931,3449191),(932,3481959),(943,572025878327296032),(945,83572682702980),(949,138555176222816),(950,3481969),(951,9445746394417134698656),(960,136354073264332),(961,1076487318427402390),(962,4686035996358532907030),(964,15385147560759206117436),(969,56494339984085082871243868794341441542),(979,13577312605488242360361),(993,378313914779246598),(994,9335043388883439091857),(1010,1711436586065731629),(1011,9445746396066469290144),(1012,1153060608667197628),(1016,7047444454062500708488),(1017,38388006922700398977785904),(1019,99135754568056224505733137),(1020,123709488152729),(1021,132506990731428),(1033,169333179719700),(1035,3837386685927465140231),(1048,7674566190327542120583),(1061,378322711073669126),(1062,1108005919353659542),(1063,123314344747336099095494722),(1064,122060555886739),(1065,16980336855),(1070,77380144799408472895103136),(1071,9445746396616225054880),(1072,83572547723273),(1076,136349240836228),(1125,1441214007326769193),(1132,12618036868861838114889),(1133,12618036870511105556559),(1134,1139548160517644476),(1137,1720444885033271358),(1139,1013427024415604872),(1141,93090387433575947713003526),(1143,3383639),(1146,3383607),(1147,3416445),(1149,37783433377471237355864141),(1150,9445872513350387900629),(1152,1153060609606951132),(1156,990910129816895621),(1157,936832844864536709),(1158,1130524467246309524),(1159,9076798001593970188423),(1162,3383679),(1165,999887088274006158),(1166,1153060609405583580),(1167,14563311688),(1168,9445746396616224137249),(1169,119307280056392),(1170,1139547610023633044),(1173,31133234447846165530722324),(1177,3137889),(1178,38387453493361538668937248),(1182,1400652473018236964),(1183,3416405),(1184,29319919527918515348176916),(1186,1787976885251268612),(1188,2629941),(1189,3449173),(1190,12618036865013211799574),(1192,10268082216),(1193,210015244730462),(1195,2629943),(1197,3210102802481974394902),(1198,999883789940473998),(1199,3137905),(1201,53332690001992),(1202,262470492037476332793191841836),(1207,1139529467276443801),(1209,3416373),(1210,1153060609002676412),(1211,74357719601440902302318798),(1216,1657456611449176161),(1217,29319845709414273399390228),(1218,3137857),(1219,3514709),(1220,1134990675491397717),(1222,3383655),(1225,13208337187768711561257),(1228,115465033918152339079282710),(1230,562984041838854176),(1231,1153058409375523029),(1232,1139547611097399511),(1234,14228693133),(1236,4686035995257209241638),(1237,127558517137613),(1239,136903425425460),(1240,170432825540646),(1242,1108018014988132550),(1246,257520848017045989606123896840),(1249,138555176222760),(1253,10921215642752396894246),(1254,3468379744108309430294),(1258,1724930340168548422),(1259,3449161),(1260,8117549295912521187534),(1261,257520848090832965900962103304),(1262,309517049787010546424902369284),(1264,3137847),(1265,4686022485557972975654),(1268,51509735027119074365772026651791638532),(1277,169328817643556),(1278,34155733401264832295256072),(1279,65289853518005418546667573),(1281,139100905914530),(1282,136354408882380),(1283,572025879736934453),(1286,972894631594926228),(1287,999894785526513806),(1288,2695479),(1289,170432825565222),(1295,574472488588319747308102787092),(1296,15385147574503101579341),(1300,99136086640987943144570948),(1301,139102583947416),(1303,1157562001888608368),(1305,8892267488468502978696),(1306,169883069726758),(1307,3481929),(1310,1035947775090065607),(1311,1139548159443697837),(1313,1153060607929024727),(1314,262470492295739760873408970758),(1318,7969952822022145548340),(1322,1013428677710028948),(1323,139104865665236),(1325,2576175536713622981926657091674158),(1328,120960776315013),(1330,945853788350218387),(1331,594278926303732231058777817224),(1332,594278926303732227210487120008),(1333,572025878662783014),(1336,1445725307763654716),(1338,76473708756679523212951740),(1340,990887036851585172),(1341,72846562295392469364818062),(1342,314470321470415540720478142508),(1348,4685981958111478079561),(1351,1441220604396478512),(1352,120960776315027),(1353,2292184663154700393794777030926374),(1354,1035945576267300947),(1355,1080981565830127687),(1358,314474553079800153584981114928),(1360,12618144960200965808201),(1361,4685968442362444513312),(1362,9445746394417134674080),(1363,131951059410985),(1367,9335065929974743187604),(1372,1720444885033402430),(1373,1589840493758890006),(1377,3210030734989714432004),(1379,208915598639163),(1380,1121518367436087431),(1381,13208337187768711176199),(1383,210015244501051),(1385,108312969494662),(1386,10920940888539839766533),(1393,139104865722574),(1394,1139540462862303419),(1396,1139548160517742780),(1399,1153060609002537147),(1402,122408425186410819356295234),(1403,1121517267924459668),(1404,1121517267924459673),(1405,1153060607593504956),(1413,1589840495839526974),(1416,12101960372664677203976),(1417,170431214927919),(1418,12102005474083973177412),(1420,1117012568382750917),(1422,3468379744108309454855),(1423,8117490718327079862417),(1426,9335065929974743072916),(1430,1108009217821393049),(1433,74357424381469331744276614),(1437,21103786620225480697445307646606786604),(1443,9076770979996407218326),(1449,1711436586065559597),(1450,169328817643540),(1452,1139543212446990500),(1462,15680200877151237996552),(1465,228702579818544),(1471,1117019159009239113),(1477,1121528813937500375),(1490,170432825540630),(1491,170432825565206),(1492,139102651064473),(1496,1130525566757953671),(1499,238048428654640),(1502,9335174030110970544343),(1506,9335115471767049961634),(1507,15089819494550180372486),(1510,14564368470),(1512,136903760986196),(1513,15385147558008279416877),(1514,1121528263174127700),(1517,572024229797994543),(1521,1585320401322975249),(1527,136349710721158),(1528,1945624866401779772),(1531,139104060399804),(1533,6247145584145743035067464222392326),(1534,222108462866476),(1537,4685936918815998287913),(1541,139103053660312),(1543,14906410421716219404320),(1546,67103352950413652806238343),(1551,119687567288493311217205314),(1552,8744770122914773704864),(1556,9076870068535266394247),(1558,1396172513494868009),(1561,508960090515554321),(1569,1842030525804879918),(1570,124826276812127629019258942),(1577,106390158108042179981795401),(1579,170436315299878),(1584,13577312605488242360365),(1588,262474118076930293647676858374),(1592,1153060607593136290),(1600,846764701211852893),(1606,1010196854899861889354893475906),(1607,208915598762037),(1610,1819512526996881452),(1614,1387137825308483604),(1620,7305658333200229924999),(1623,1711436585126035507),(1626,1441185969176182829),(1632,132506990731460),(1634,13577312604388730732585),(1636,2150173131189928839054456693186604),(1641,1711436585126035509),(1644,1819512527668027438),(1647,6494042131851214160008),(1651,51177002005961792527327099047978901510),(1655,14093884496544566591535),(1661,63473212919793457863606151971569352748),(1666,136349710737540),(1668,136354543149262),(1669,1117016417277452433),(1699,74357830281905344559440047),(1704,8782446785206923015799314571214854),(1714,2535563671855448907461402672087084),(1716,9150670551779823460556)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2595842 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2334081c29d0fa9 0xee411d40e181c2 0x5be23a846f00ba 0x8ec0b784ab1675) (w 0x11d4237866500ba 0x3841a3416f85c2 0x2a8c1dd824481c3 0xb842558935014e)) (q (w 0x25d42048964814f 0x1a11dc2bb0586 0x2bec11d424582ae 0x1740a682bb0477) (w 0x3c170856d0412 0xbcc4ab8008852b 0xaf411d42eb85c2 0x3c2b682090576))) (q (q (w 0x8ec17582948477 0x442ca80d88477 0x214c11d82dd0302 0x111c26284170fa2) (w 0x3c319856d177a 0x15b412480050fb6 0xe0c5de8633088e 0x82c0e340d9801e)) (q (w 0x16243178aa30f3e 0x2aa0c0c2e10956 0x2aec4ed86cd0086 0xb9c53e83930e76) (w 0x259457a83b5126a 0xb8402e8c4319b2 0x2f6a055c14d0586 0x29f4589819f026a)))) (q (q (q (w 0x13bc0c2413584b2 0x616007838b0aca 0x10c0268b6d0d91 0x61445b404d8272) (w 0xb0c0558209026a 0x219c460814d00ba 0x11bc23a80e101b2 0xb9a055c2e108da)) (q (w 0x259418083b50e76 0x4d615e82c31886 0x1e7c0f784c7041d 0x1b2436681e7146e) (w 0x2f1c09c819d009a 0x9bc09a8181109e 0x105c05583fd05d6 0x38406c88671182))) (q (q (w 0xb84236846f08ea 0x1e44298006809b 0x1e0a781510f6a 0x21fa053ca7d014d) (w 0x3643eb8007009a 0x11b4237847501c2 0x11d407080d911aa 0x24d2026c46d08de)) (q (w 0x2ae25583b50b0a 0x1f5a06cc5d90c41 0x29c2984007800e 0xb0c62189650eaa) (w 0x219c460814d00ba 0x4d202ec2e104b2 0x230402e82eb04de 0x15945e2405d90ce))))) (q (q (q (q (w 0x280c5ed85f1147e 0x1ed2053c00f0412 0x3861d983c907e2 0x1b3c3a980a70a61) (w 0x11bc20b805d0302 0x167443388c108ea 0x11b402688d5000e 0x29e175814c80bb)) (q (w 0x29a02ec05d10fd 0x105c029884f1886 0x23341e388671182 0x17443f88d505c2) (w 0x3c3208c7080a7 0x1f5c03c8a66826b 0xcdc10f822b0f6a 0x147c28d814f02a2))) (q (q (w 0x4d410481a700a6 0x21fc5bf84ef0bce 0x13429284c508da 0x42029c05d119a) (w 0x16dc2ea85951356 0x2404429805d8b7a 0x18cc2b682490aca 0x1f3a09ac00f0a4a)) (q (w 0x342938139853a 0x14c09a8103052e 0x1e02026c46d009a 0x2ea43eb405386b2) (w 0x1f2209ac04d111e 0x13409a814d853a 0x2f442981fc809b 0x4d4026800f0216)))) (q (q (q (w 0x149c3e3404d88da 0xe0c5de40bd8f9e 0x2f34072840e826b 0x6061f684170fae) (w 0x234c23b888f08da 0x7840854185809a 0x676236810b801e 0x614236810b0299)) (q (w 0x1340c289c308ee 0x14e1d28052809b 0x1f3a0c2c181111d 0xd0c44941c781ca) (w 0x11dc0c2810b0046 0x1320c2c04d08da 0x32741a241e18362 0x1b5436c89730eda))) (q (q (w 0x15f43d341e7847e 0x14a436c81e70eda 0x58407f829883cf 0x111c07d87b103df) (w 0x3341fe87cf06f2 0x3443c834b0bca 0xb8406441fd801e 0x8c0fe88bb02de)) (q (w 0x11b443c834b0216 0x21640c288b1009a 0x3260f0800d116a 0x17545ac803d09f1) (w 0xf629f85651202 0x5be319856d03b6 0x13423688b90192 0x3c0f0800d030a)))))) (q (q (q (q (q (w 0x223410088928193 0x224c2bb8af683fb 0x674100888c8417 0x784026846d0416) (w 0x7bc3dc419d8192 0x3444180fb06f2 0x111c29480cd0bca 0x23441fe87db001e)) (q (w 0x32d2105c20103df 0x2b3c3178a7d046e 0x1b34369879f045e 0x6641708a1311ea) (w 0x7bc10588bd041f 0x7be002847508de 0x7b44b283911525 0xb0c15e82df023e))) (q (q (w 0x14a411f811d05ea 0x4761e3819904b2 0x2ea08fc219035d 0xb6c35e82e30d46) (w 0x213c62188cb04ea 0xc84549857f0afa 0x20c41bd811f1952 0x44533856f0106)) (q (w 0x5ac0368357011e 0x4740a887b90072 0x13141e380fb03ce 0x2324223823f001a) (w 0x554429819904b2 0x235c3ed886f01fe 0x11b4237847503de 0x80405dc8d11106)))) (q (q (q (w 0x8bc5678cfa823b 0x25cc369879f193a 0x284c36288f50d9a 0x218c45e819905c2) (w 0x11d423780bb023a 0x614026819d03de 0x13205dc0c903c2 0x2684448411d842e)) (q (w 0x11b408e844715f2 0x47605d81e1030a 0xf20cec4471341 0x67410b403d8c66) (w 0x11bc10788d6835f 0x6bc462800508ea 0x78406480bb023a 0x5ba026c04d030a))) (q (q (w 0x186c45140bb801e 0x267c5c588868193 0x2ee31980bb0706 0x7f208ec10b0f91) (w 0x34064811d15f2 0x31e16480c6823b 0x179408588870886 0x13423680bb023a)) (q (w 0x42c2dc88868177 0x22345038892823b 0x1dac08e810b0046 0x8e026846d0176) (w 0x1f34223803d0269 0x3c319856d03b6 0x86c1d540bb8b72 0x22ba085c2e111ea))))) (q (q (q (q (w 0x34064811d8402 0x2ec3e6829d1152 0x290a05dc46d009a 0x2ee05d84430c6a) (w 0x5da0b7c04d0f99 0x22941708a1313c2 0x105c0cc88af10aa 0x5bc14e800d1146)) (q (w 0x2ec3b5847b08e6 0x420b7c023009a 0x1f3a0bbc3d107ae 0x2840bb8aa70fe6) (w 0x110c270800d000a 0x16e40ac87db0976 0x13405d876b08da 0x7fa011c16f0046))) (q (q (w 0x28f4005837b0bd6 0x13842ed833f0682 0x2cb43fc866d09c6 0x110c2f2800d0976) (w 0x5bc236802302c6 0x441ea866e8017 0x110c11286390142 0x8c50387d48047)) (q (w 0xa743ed800d0f9e 0x2ec3b5816f0016 0x1b52005c04d08da 0x2c1404023836a) (w 0xb5c2e6846a8177 0x2524547416f87e6 0x4ac57488d31026 0x2ec40a282d9019a)))) (q (q (q (w 0xdac1768407182a 0x308446682430092 0x342c00887b507aa 0x3fc270833f02de) (w 0x58c22284bb0ff2 0x11b405d8049801e 0x2e026800b1156 0x136480856500b9)) (q (w 0x89a02ec24719bd 0x11dc44640bb8af6 0x11dc444412b919e 0x26243e4416f9172) (w 0x616487816a82ef 0x141a0d7c5fd0099 0x121c00841db875a 0xc341af41e18932))) (q (q (w 0x1004202860907ca 0x7a20f3c93f11ee 0x3c50141e9801e 0x7be007829e83db) (w 0xe620fec00f1789 0x3c12e41ff801e 0x83e007856c8417 0x1f1210cc00f18e1)) (q (w 0x3c158421b801e 0x7c600781f0843f 0x942112c00f0bc1 0x3c1484227801e) (w 0x3e00781c08457 0x4b4426802d13b1 0x8940b5402d87da 0x163c31282308383))))))) (q (q (q (q (q (q (w 0x14c07381c0844b 0xfb420b8bcd0bf6 0x2354053888f00a7 0x21a2073c7d7082e) (w 0x2c403f839d1952 0x283c22981210fe2 0x13040498547028a 0x82a049c0ff02aa)) (q (w 0x20c02e81ed027a 0x1e40498ae30f02 0x234c0c887b510a6 0xb840e4836705f6) (w 0x55446a800b082e 0x149c3eb8441111e 0x20e43f88b7119a 0x24c5f7808f14d1))) (q (q (w 0x16ac03c826b045a 0xd240c887670f6a 0x20c17083670216 0x149c3eb815501fe) (w 0x15ec455887f078e 0x190445b88cd11aa 0x233445b88d50402 0x154449987248107)) (q (w 0x28140948780827b 0x143c1fa822a8253 0x2ac004801a8383 0x1b3449f82e11426) (w 0x384269873b0e62 0x105c00dc00710a6 0x21fc45b88c10016 0x1f5c220888f11aa)))) (q (q (q (w 0x82e0e488d28157 0x223c46a84170156 0x162055c7d70882 0x1cc419583250e6a) (w 0x5445f189bd0e76 0x14ac03483c9047a 0x2ae0d880aa80b3 0x1c450281210139)) (q (w 0x46424c826b00ee 0x3940aa80ff0302 0x6c46940718fae 0x105c038888f0392) (w 0x21fc3eb88c10016 0x22dc46a80ab0362 0x1aac0bd83768037 0x22ac00d8082813b))) (q (q (w 0x20e2b28bf68037 0x342408c835717dd 0x58c222804901fe 0x246c03b40ab8fae) (w 0x12ec3fc80ab05da 0x1f5c00d816301fe 0x84c291401b8362 0x25c02d81ed0b32)) (q (w 0xcf40d480610132 0x1862f3811117de 0x1740f6866b03d1 0x9340c18080812f) (w 0x1fc02e809703da 0x16c58f878080bb 0xcdc260833880ff 0x21a41fa812100fe))))) (q (q (q (q (w 0xbec3da820700ba 0x233445585e705c2 0xb8417d407f90a6 0x1f5c00580790f6a) (w 0x6c030807e8103 0x2c3eb81550c82 0x22ac46688d50102 0x105c220888f0416)) (q (w 0x18646a88ab0fae 0xb8417d82070f69 0x554040811917de 0x1f5c00588d500c2) (w 0x3fc45588cd0036 0x12c63440618fae 0xbd45d389b1041a 0x1cbc36e86cd122a))) (q (q (w 0xaf407084d30e76 0x39c429807f8586 0xb840e488d3000e 0x2304005841711aa) (w 0x6c43f82590a06 0x22ac3eb8441111e 0x1fc073408180c2 0x724469884d000e)) (q (w 0x23541708071111e 0x140c460800b082e 0x1f5c43f82590bce 0x18445580810036) (w 0x59a003c7d701fe 0x2bd411a40619616 0x33641f2830d12ca 0xcd42008405057a)))) (q (q (q (w 0x24fc4b9852d193a 0x1fe07f812880e3 0x3422003c1b1000d 0x1f5c02487f9066e) (w 0x1f22003c0070036 0x158200dc007087e 0x67c00187110e76 0xe17083670342)) (q (w 0x1db466c817117f5 0x1b14364865112e6 0x6840cf80d1019e 0xb841b380030012) (w 0x1f3c2bd841704b2 0x96c05e87d1001a 0x1f543e3800d078e 0x26003800b0036))) (q (q (w 0x1c00484430f99 0x8043e740098fb6 0x243ed87d5001a 0x23dc1fb4009800e) (w 0xcac192869f03ba 0x8fc16289fd038a 0x12616485ee8037 0x41401640818c7e)) (q (w 0xb8405d4097875e 0x2ae2a4854f1192 0x339a04bc5e5012d 0x1f24269800305de) (w 0x6840ef85ab012e 0x1b4c35b872f0ece 0x964170810b06ce 0x1f440028009082e)))))) (q (q (q (q (q (w 0x1f6c1e3857b017a 0x1c00687cf0faa 0x1c2f280810016 0x7aa001c4c50012) (w 0x85c001408181da 0x31c3e640038f8e 0x1c00480030bca 0x1f3c50387da8013)) (q (w 0x243b58097801a 0xe3ea80070006 0x21e443e82011105 0x85c0014009801a) (w 0xc14e80068007 0xb142f980228177 0xb842f688b900ca 0xfb4223800d1176))) (q (q (w 0x3341cd8b548047 0x5c19088d7141a 0x2ccc5a3802d025a 0x8044ff80ff0cda) (w 0xd2c22385e50046 0x4a011c3ed001a 0x1c41b682bd0ac6 0xd5c00b84690cca)) (q (w 0xe40e0816b019a 0x5543d880ff0cda 0x89417081c905f6 0x105c45888bb1112) (w 0x3ec22385e5001a 0x4e11f83c7000a 0x250419083fb0e5d 0x47c2508ca90996)))) (q (q (q (w 0x56c1a58a6908a6 0x3341ab806d011e 0x1ee40ad81c101ae 0x66444980ff00b2) (w 0x179400980ab0402 0xf1c006834b088e 0x47445140138046 0x28f2009c00d0026)) (q (w 0x8e3fc876f154a 0xb84162818917e1 0x3445d83db005b 0x8e0ae802280e3) (w 0x2ae223800d0c6a 0x31e00380a10006 0x12ec0ae80fd074d 0x1c4063805501fe))) (q (q (w 0xc05d8447001a 0x2aa038c00b000e 0x1c400940a18142 0x2c00380030176) (w 0x334087816a8027 0x223407f81c10072 0x19ec3d98ba902c2 0x23d42c2893f0da6)) (q (w 0x233c4d882cb0d8a 0x9641a1819905c2 0xd2c07d84470bca 0x22a445e800d116a) (w 0xb402a407191a2 0x234405d800b0142 0x4c03880070006 0x2ec00380030016))))) (q (q (q (q (w 0xe00380bb0012 0x204a004c0c50ec5 0x1b046a88ba7016a 0x6840da87910d8a) (w 0x17cc12c82e1084a 0x4d44e182c514d6 0x1f3c00283ed087e 0x4e2dc87cd001a)) (q (w 0xb742de83d31815 0x7b40538249009a 0x18cc32185650576 0x105c0e487d910a6) (w 0x1f242dc87cd0a7e 0x2c10b87db0026 0x5a009c003000e 0xfb41d0812d0452))) (q (q (w 0x3fc22385e5001a 0x16fc4f140178cda 0x1284190804d850e 0x66412c8435086e) (w 0x29e0aa81c080e3 0x1b0a055c1091171 0x1edc03881c107c2 0x164295893f02aa)) (q (w 0x224444088c50d8a 0xb840558343185a 0x33405387b880e3 0x224c162864d00b2) (w 0x22ec464888311ae 0x3429f8bbd00e2 0xa74223859d0bca 0x1daa00bc01701fe)))) (q (q (q (w 0xa7400b819d005a 0xc0098017055e 0x1a5a001c00b000e 0x66426140078dba) (w 0x4e193800b84b2 0x1cbc30580510821 0xd8a00bc7870d6e 0xbc2174051948a)) (q (w 0x86a017c3c70996 0x6640264059859e 0x13612c83270a56 0x1345ed82e5002d) (w 0x17cc254825906ba 0x1e3c0fd83f6802f 0x30c3c489870e62 0x2754314407188ee))) (q (q (w 0x5f435586ee814f 0x307c3718945062a 0x214439f40b58832 0x299c1ce839f1952) (w 0x17412381a70162 0x86c048815b00f2 0x1ed424d80e50362 0x1d0c61988b701e2)) (q (w 0x12a4140887f1512 0x234c52b88d505c2 0x13144668003113a 0x544214838080bb) (w 0x9c43e1834e8177 0xc9c62286b70dda 0x24f450940c385c2 0x75c37b40c584b2)))))))) (q (q (q (q (q (q (q (w 0x1a6c3aa8531069a 0x147419080c50346 0x1140bc80c3116e 0xfbc209830b0712) (w 0x91417482210766 0x1640f282091466 0x1ed4129821b00f2 0xb8412c84a90176)) (q (w 0x3c402e859d0376 0x126c3a180f501e6 0x5544698a5701ca 0x131443388c110fe) (w 0xa0446a8003113a 0x284c1198c6880b3 0x1b743668c4505ea 0x5441c0873b0e5e))) (q (q (w 0x14bc03b82450f6a 0xaec16182bd042a 0x17417084a900b2 0x39424d874301ea) (w 0x21fc0aa88d314ae 0x2354001889d1182 0x9a02cc1b10502 0x1d0c409827301ea)) (q (w 0x7643cf80e30d82 0x235412c8059058a 0x189a02cc003113a 0x49c0f4405d80e6) (w 0x52c0a387810122 0xc22039c15b0a8e 0x23dc5e982df0002 0x1da435386c10312)))) (q (q (q (w 0x964162823f0ee6 0x1b3c05a83648003 0x466281130ab6 0xf1c25184a70992) (w 0x6162852d047e 0x2ff42aa80290ca1 0x23bc30c83dd1026 0x1d9c36686c10312)) (q (w 0xa612c823f0ee6 0x23d44b983c5051d 0x1c7436986d503f2 0x964162818900ca) (w 0x15540fc884a80cb 0x27ec013825480f3 0x25cc30c83dd1026 0x303c36986d511ea))) (q (q (w 0x2c62048c2c504b2 0x2d63f384e910be 0x298403b8d0511cd 0x58c05a863b08a2) (w 0x22ac17c848f0896 0x235205ac28100b2 0x2d405dc88f076e 0x2274460886710fe)) (q (w 0x35a427040b58006 0x50401b83710862 0xbe424781630896 0x30403b403781ca) (w 0x112c01b8d0511ce 0x2d414080591156 0x2304433887f0176 0xaa201bc003113a))))) (q (q (q (q (w 0x2a845224059864e 0xf8c282854d07fe 0x14ac02c4077864e 0xde0d8803680b3) (w 0x2d617889851571 0x1ee43d78a890f51 0x2ee3d687b30f62 0x23bc4c689d707d5)) (q (w 0x30e00681388183 0xb2410c82470089 0x31654480ac808b 0x314063c297006d) (w 0x2cc01b82650186 0xb8461940c58006 0x1d0c078822b0176 0x25bc22888bb0952))) (q (q (w 0x343e781c7089a 0x2ee00180b3006e 0x2ea009c5290025 0xc13280c50402) (w 0x327403a40d79106 0x19c2bf86450ca2 0x16407981691526 0x1411f819901ea)) (q (w 0x4c02cc3c7064e 0x14a406b868300eb 0x9940dd800d0176 0x2cc062823f006e) (w 0x4c45c40bb8006 0x22e40dd8059001a 0x2ec44088c5001a 0xdc13280c50166)))) (q (q (q (w 0x2a2406940138006 0x2244439800d060e 0xc01b82650376 0x9940dd8013110e) (w 0x80406940138006 0xa74601887c80b3 0x2f54072872d145e 0x233c446849b0faa)) (q (w 0x3400988b51152 0xc01b82650376 0x13dc03780448027 0x13a40b6819507be) (w 0x17342e8891d10be 0x7fc0248131034a 0x114431a849509e2 0x11649280dd0892))) (q (q (w 0x249402280e5042d 0x16414e404580aa 0x324022888d1456 0x6ec00984c500aa) (w 0xdc006800304ca 0x323c21c89808027 0x2c4c1608964808b 0x1bbc36688f717a6)) (q (w 0x307c37183150dee 0x96419384a70946 0x1e1c060878c8093 0x14024855b19a6) (w 0x1c37b4049878e 0x1b3c1628327062a 0x128c0e68c1f0dc6 0x1e1e382c5094e)))))) (q (q (q (q (q (w 0x1c0a884c90091 0x149c1fc8005052e 0x30c14b8527008a 0xc13280b3006e) (w 0x1e413a40078026 0x1bb436088ef13f6 0x27ea024c2590dee 0x1adc3b38c6102fe)) (q (w 0x1aa434983510afa 0xc5401286e10dce 0x140248a2906aa 0xf1c18c83270fa2) (w 0xb143e7802f08f2 0xfe448f800d017a 0xc0598265000e 0x15601b844d0026))) (q (q (w 0x1b9c012866900d5 0x104514831506aa 0xfe4530816b0092 0x11e40548a91078e) (w 0xbc193852708da 0xdc14b82c50186 0xc059801304ca 0x1d2003c055000e)) (q (w 0x247c3e780258fa2 0xfe401b800d089a 0x1c00180b304ca 0x7343678090805f) (w 0x1425180010093 0xb6c11c4001858a 0xc640148065198a 0x9a4008838d0002)))) (q (q (q (w 0x71c43c8143078e 0xb1400283f9001a 0x99401287c68003 0x1402440258006) (w 0x18644f44049858a 0x132418487910d9a 0x204c4fd817d0092 0x9640cc816907ba)) (q (w 0xb1400283f90946 0x9c4e64049847e 0xf0c47d4027963a 0x9c2e083e90606) (w 0xf7440989fb02fa 0x12412c819902d2 0x141348011071a 0x3940a1823f058a))) (q (q (w 0x9940228001004a 0xfe400180b30026 0x34003834b005e 0x40c01b4001806e) (w 0x2342012c001000f 0x9443e82c5002e 0x4c132800d116a 0xdc00080030166)) (q (w 0xdc14e80968003 0x29e40c740178026 0x1a6442f85eb09f6 0x103c2ed814314c2) (w 0xbe41668449091e 0x25c012c0e502c6 0x4c00b848f0c0a 0x40c013c001006e))))) (q (q (q (q (w 0x943ea402f806e 0x123c0098605005e 0x601380370002 0x9644a282791255) (w 0xc4460f802587c6 0x11dc1b1842f061a 0x30c01b402787c6 0x15742df850c805f)) (q (w 0x1d2407b860d0582 0xb1438a871911ee 0xf1c1b1830d0a4e 0x11dc1f1842f0946) (w 0x114013814c8093 0xa5c0028527078e 0x2cc0098001006e 0x9e017800304ca))) (q (q (w 0xa439d81130395 0x1c41868c1f02ce 0xb1412c865903ba 0x9f406880cf078e) (w 0x5bc4448a9510f2 0x99400280010c0a 0x341a580450006 0x1d2014c013006e)) (q (w 0xdc006834b008a 0xc13280290026 0x10c025801a80ab 0x253406784a300a2) (w 0x12413e842f11b6 0xf1c02a83e308ee 0x1140018265000a 0x4c01b800d0696)))) (q (q (q (w 0xcbc362401b8052 0xf740e589e90e9a 0x9640cc81690c62 0x34406783e3058a) (w 0x6c439847704fa 0x9c1a580450052 0xc00280b304ca 0x40098037001a)) (q (w 0x9e14e80368037 0x1b12003c01b000d 0x9b44f48759013a 0x18c40cc839b004a) (w 0x34416283e304b2 0x21f41a5802584fa 0xdc00688b5152e 0x223409588bd10c6))) (q (q (w 0x181445480031136 0x1c00d80010026 0x6e00688ba800f 0x22c444483b710f1) (w 0x1401b800d0002 0x4c503800304ca 0xa400d80368053 0x1e4410288d88037)) (q (w 0x72c395871d0ee6 0x5a4079894507ba 0xc9c341800b0aae 0xb1412c83e3047e) (w 0x341a584c51106 0xa400d8893000a 0x1c00b800304ca 0x1e01b80130002))))))) (q (q (q (q (q (q (w 0x21f445e8863076d 0x66451a88128017 0x2c446401384b2 0x1c001889b0002) (w 0xefa000c00711a2 0x1e24784e310ba 0x2402005c44902b2 0x126c1078249035e)) (q (w 0x5e01b80010706 0x1a00dc00d10f1 0x6c01b40078892 0x1fa416a803c8053) (w 0x159401b86330936 0xcb4053403d8002 0x2a021c4af0b0a 0x964475400b8c72))) (q (q (w 0x5c3ec82c5008b 0x311407980f50d6e 0x1f6c25482e10e86 0x9940178037053a) (w 0x18cc4e140178006 0x112024c001006e 0x311407980f50d6e 0x12a416282e10e86)) (q (w 0xdc056800304ca 0x53401780170092 0x2ac01e8017806e 0x5c000859d001a) (w 0x99400b8c03006e 0x300c444402f8006 0x5c01b802f001a 0x17ba017c00304ca)))) (q (q (q (w 0x14fc2b284fb0b9e 0x42ce8a2f11ae 0x224c3ed844d006a 0x21c1ae4035806e) (w 0x1af41cd8a3708f2 0x3cc07a80450d6e 0x232400282590646 0x3445d83270a56)) (q (w 0xb140018265006e 0x5e00b802f006a 0x258c132402f818e 0xbfc02240358006) (w 0x3cc36285f112e6 0x1d0c4d8833113c6 0x5c44180bf05c2 0x664001826504b2))) (q (q (w 0x401b8633005e 0x220400b80350052 0x2ac45d4035802e 0x42ce8037001a) (w 0xf41a18882807b 0xbc00b80350c0a 0x2cc0058000802f 0x23f2005c0370006)) (q (w 0x24844ce402f8c72 0xb844d4804d08da 0xd60cc82c504b2 0x224a005c0170015) (w 0x344448639006a 0xa74227800304ca 0x21cc00080370f92 0x2c3e483290ed6))))) (q (q (q (q (w 0x401b80170166 0x5943ed400b8006 0x2c013800304ca 0xc9c2958024802f) (w 0xdc00688bb1192 0x11dc00280010b3a 0xc13281650376 0x1f6a00bc00b002e)) (q (w 0xa743e88005076e 0xc132800b006e 0x23241e68396804b 0xd429583270a7e) (w 0x18e40dd8217089e 0x3cc3288001006e 0xc8c4a287610cb2 0x941f182590aae))) (q (q (w 0x99400580170166 0x13c01e80050006 0xc005802504ca 0xa200bc7c70003) (w 0xf0401640258002 0x5c14e82590026 0x17cc1f18043006e 0xc132800b0376)) (q (w 0x94000887b1106 0x242421e81848003 0x8a001c3ed0d32 0xcdc045400b8902) (w 0x14bc1c280108027 0x8e036816a802f 0x960008ba905a5 0xdf417081990535)))) (q (q (q (w 0x414288dc804f 0xa4142801c8053 0x41e5401d8002 0xd60008950805b) (w 0xde00083cb10fd 0x17342c98c2915a5 0xa140fe815501b6 0x330400080290936)) (q (w 0x14cc27783050032 0xdc6018565116e 0xa60168001006a 0x401484c502e9) (w 0x2bc46a80010796 0x72014c0010796 0x12345928aaf121a 0x3a401483d90896))) (q (q (w 0x416980250002 0x7442e98002803b 0x214c24d80ef05fa 0xe52001c00101be) (w 0x743ec40258002 0x40c380028053 0x401482850052 0xf611188aa8007)) (q (w 0xe001801d0549 0xfb4001843f0545 0x1f5a001c0010052 0x2a243e34045803a) (w 0xbc60180b28093 0x9400687cf0f8e 0x3402487ce805f 0x249410184f08093)))))) (q (q (q (q (q (w 0x1243ea404b8002 0x2cc00e8265005e 0xc01480450096 0x2bba001c01d0fb6) (w 0x1f5a00ec00104ce 0x1ed2014c00112a2 0x464065815100ba 0xaec099812f0ebe)) (q (w 0x78409685d303a2 0x110452682b301d2 0x28a017c00107da 0x13d427b85b50626) (w 0x4542bc81e1005e 0x14c45b81990a56 0x3a42f9887f0202 0xc7415082b305c2))) (q (q (w 0x400183ed0882 0x22dc5028030805f 0x21fc466852d06de 0x17cc206831d005e) (w 0xa405780010006 0xc30284c50c7a 0x2bc000803c805f 0x40fb402f805e)) (q (w 0x28cc205828a8063 0x25745078453024a 0x3c15c403d82b6 0xcec11682270a3a) (w 0x5c3c1805f03b6 0x1160008533060a 0x28cc1858b150a39 0x7bc27e85930356)))) (q (q (q (w 0x23c01e804504fe 0x174277815b10fe 0x429980e90062 0x40c6803e808b) (w 0x26c46408cae807f 0x89c18d85590246 0x1e0c0ed833b0b6a 0x131431e801707a6)) (q (w 0xecc58840178c0a 0x28cc0de830b0a3a 0xbc427e85930356 0x5c15d827f03de) (w 0x18f42998045007a 0xb840018605098a 0x23c277815b10fe 0xc402e803f02d6))) (q (q (w 0x331200bc00101d2 0xf1c62988cb0c0e 0x22dc00b88cd0a5a 0x275c3b687371806) (w 0x1b7436686a711ee 0x1e7443f87b501e2 0x1e7c3cb87990f36 0xb840ec811b0f0a)) (q (w 0x138200bc0030952 0x112c0b1848f06e2 0x41688011079e 0x27c22580e914aa) (w 0x6da018c001002e 0xc431d844b02c6 0xb4400880030c0a 0x27c22580e914aa))))) (q (q (q (q (w 0xa40178001002e 0x23d419940178fae 0x5e00b88d4805f 0xa4c14781931929) (w 0xc3c00286cf1992 0xc620e899901aa 0x5c01fc3cb0f8d 0x2b2400440458002)) (q (w 0x262f288e30942 0x171c5a383211325 0x1d1c149828d01e2 0x243cf87990d9a) (w 0x1f3c17081990a56 0x42f2800d0796 0x12600085148013 0x9404080090005))) (q (q (w 0x1f52004c045002e 0xf2c022c7cf06de 0x5c00480488097 0x5c1fc8bd104ca) (w 0x41ca80168013 0x4601803e809b 0xfc1e587ce807f 0xc5a01fc001001a)) (q (w 0x53c0af87a110c2 0x1f3c3e3852b000e 0xfc05986390796 0x1340008417001a) (w 0x12a003c009002e 0x13400b800d0696 0x400380030be6 0x1e19380b68007)))) (q (q (q (w 0xe00b80030091 0x19c0e1802b06a5 0x1b12004c6ed0d3a 0x17744d884ff026e) (w 0xaec2ac81d104ae 0x131400184250c12 0x5e00085f308ee 0x17241308acb0f25)) (q (w 0x26c4149819b0b8e 0x1b344c689151296 0xb843c887870f1a 0x26c450880468057) (w 0x79c51085c907ce 0xfe000830d0be6 0x1b144d8824f0525 0xef40b58041007e))) (q (q (w 0x1ac40b9818d0ca6 0x2b1c5a98609002e 0x4f41b485870056 0xb8423b81990a56) (w 0x5e00081bf0be6 0x159c0f48d4700fd 0x13bc13d87fb043a 0x14cc18283a50bce)) (q (w 0x4dc23040418002 0x2ae45078797140a 0x147c2bc859300ae 0x6340b5833d1852) (w 0x13bc2f385330082 0x55413d8017116e 0x21fc17080ff055a 0x6fc44788c111aa))))))))) (q (q (q (q (q (q (q (w 0xa426280050006 0x7a2020c0010b3a 0xc142c9827f15ca 0xc2cd82770032) (w 0xe8a00cc0010aca 0x1fdc01987b502c2 0xc2c4d2831f146e 0x16cc24e8ae30d92)) (q (w 0x3644d88b5909fe 0x74412b85dd0cfa 0x21fc2b2827b050a 0x14ac0cc80010006) (w 0x45c058403390fe 0x2542e683d30382 0x7f431080110496 0x78a023c16106fe))) (q (q (w 0x281401e404b82a2 0x11c02e808f093a 0x159404182ad02d6 0x40413f82110316) (w 0x12c3da8033031a 0x6445b81990a56 0x446a82e110fe 0x2f8a00cc0290082)) (q (w 0xce034823d0d42 0x663eb80191139 0x175c260818d0309 0x187402d81d10b9a) (w 0xa141568a750cfa 0x156401ec00104f6 0x257c1184041998a 0x17cc15f82630506)))) (q (q (q (w 0x232a023c55b0aba 0x156c1ad804714e2 0x18454e84ab094a 0xf1c296823f08ee) (w 0x24c353800e808f 0x2814008877300e6 0x15642b8856f198a 0xab401e82b500ba)) (q (w 0x8fc33d87b504f6 0x3fc2628641119a 0x1db4020400f8002 0x11c0df800f0db2) (w 0x131400282e10c82 0x223c29687d71182 0x446683c70006 0x6444e887f11aa))) (q (q (w 0x38c46a400f8052 0x3e0078003111e 0x4627e81f309f5 0x660008003135d) (w 0xa600080030119 0xa401ec3cb0fa9 0xa6000800f037e 0x10600083cb001d)) (q (w 0x11e0008395001d 0x140434f82ef1395 0x3ac18f803f1306 0xdb41b9830d019a) (w 0xab42ac8173002e 0x2b1c5a9860902ae 0xac2c387a1084a 0x66429581150066))))) (q (q (q (q (w 0x99409e82e1008e 0x14fc00281650be6 0x3c00687cf0fa2 0x1f2430281770f8e) (w 0x401480030082 0x7443628c56802f 0xc01d80010022 0x10400b87da8053)) (q (w 0x5e000800f007a 0xae17081990109 0x1f1c01280270fb5 0x3402087cf017a) (w 0x992007c017001e 0x415640178376 0xce0018872804f 0x660018019111d))) (q (q (w 0x63201dc00103a1 0x413f403d8002 0x10600081ee807f 0x6ca023c0011585) (w 0x40e7404b8002 0x13e00081be809b 0x9ea028c0010609 0x111400540018002)) (q (w 0x67428188ab0c6e 0x3c00c81bb04ca 0x16e43eb400b809e 0x2c3e68a2b00a7) (w 0x2e027800f0006 0x1f5444d80a11199 0x13c007800b1152 0x1f5a005c0190376)))) (q (q (q (w 0x22aa02ac035004a 0x8a02cc00f005a 0x8e00081190072 0xec47a82571361) (w 0x13840e2812f0d3a 0x1ed41b5803d047a 0x30540a2806300f6 0x9c17681190046)) (q (w 0x43fc80ff0976 0x140c016844502c6 0xb443f852b0332 0x2b52011c02d11aa) (w 0x100c4ee86f70d4e 0x22403b806306a6 0x205c07880f30232 0x1c2a685050836))) (q (q (w 0x21fc295832706c2 0xf8c0cc802d1182 0x9e000816305c2 0x1dc201802113b9) (w 0x1534282841b0112 0x14ac19380f501e6 0x248c02184671182 0x17cc1f18199089e)) (q (w 0x8613282e1004e 0xba013c02d11a9 0x84013402f8332 0x15402c8023001e) (w 0x1f32010c0190016 0x8e007802100a6 0x2a8403b86551919 0x153440b80f30012)))))) (q (q (q (q (q (w 0xc9c1b08007005e 0x1f6c17087c70a56 0x1f2c1f187d10332 0x1402a80210046) (w 0x2332003c00b0032 0x1e00387d5005a 0x26451800d1155 0x7a2005c007001e)) (q (w 0xc028804d0b26 0x99400e85b9116e 0x13c0dd85650c6e 0x7c401e81f4803b) (w 0x111407f84bb109a 0x22dc2f383a50a66 0xfc3fd40218b72 0x159c2308387027e))) (q (q (w 0xb445b81071a12 0x5aa011c00102c6 0x17440008d0514ca 0x1a41a940278ba6) (w 0x443da830b0dde 0x9c01e890b09fa 0x13bc19083a90676 0x15c04d81d2805f)) (q (w 0x11b4017851d0762 0xf3c2c884bd09c2 0x17342e8846b0046 0x58c01688b70a66) (w 0x12dc2d884e0805f 0x3424011897709e6 0xb445b853309de 0xf4014403982c6)))) (q (q (q (w 0x52c0a480f9025e 0x6440e9846d0442 0x146c61484e10752 0xf3c2c884bd136a) (w 0x14cc27780210072 0xa60b1802d116e 0xec00882bb16e5 0x6e419d8027007a)) (q (w 0x174c00084ef0636 0x26419d8a7a8073 0xa4a01fc4bd0b22 0x4450f86c5008e) (w 0xfc013801f007a 0x12f4270846d0072 0x11ac01183cf0b22 0xa42e685d1005e))) (q (q (w 0xb842f984ef000a 0x21fc299816311aa 0x4601688b7006a 0x17342e8846b0045) (w 0x1e4411e8bb6803f 0xaec10f860b0f6a 0xec08681170ab2 0xfc013803d0ff6)) (q (w 0x23542f985d3003e 0x7e000802d116e 0x7a402082b70275 0xc68489770b26) (w 0x8e299805109de 0x8840a580f112b5 0xc841d4819103a6 0x12f44da803f0a36))))) (q (q (q (q (w 0x4400f80230b22 0x13bc1f181630002 0xd429988d505c2 0x994010802d116e) (w 0x1c00c801d0042 0x343eb400b8016 0x2e003800b0f9e 0x2c45a800d1199)) (q (w 0x3c43b4007800e 0x77c1c781ac8017 0x1d9c3d385a70bf2 0x15ec05283750da6) (w 0x14b411f82e10056 0x1c00580090023 0x944554009800a 0x3c004800b801e))) (q (q (w 0x341ba88a28013 0x242f9800b1156 0x2e92004c00f000e 0xafc15586850172) (w 0x2e4b2835b04be 0x22da00cc0370f8d 0x6200ec7cf0142 0x15400380050022)) (q (w 0x66004804f003a 0x4c0f8884d0095 0x179c27780ff0976 0x170c4d8401d888a) (w 0x23d4170819319de 0x743eb401f922a 0x2400c800d009e 0x22dc01687ce8033)))) (q (q (q (w 0x1c00c85f306ea 0x305400a401d80aa 0x43fc801309c6 0x1f5c0ac84bb088a) (w 0x167400e800d0c76 0x1c00c86050012 0xdd400d887e8003 0xd1c01980170be6)) (q (w 0x2272004c0070002 0x2241ff40138002 0x245400f89531aca 0x3d41b085f307c6) (w 0x5616382bf01e6 0x1a1c0c982f70c8d 0xbd4120815300fa 0x1b4c34e86ed0ece))) (q (q (w 0x8fc296800f000a 0xa2200bc2c7000e 0x12b420c8089146e 0x245400a89530e1a) (w 0x17cc4608005002e 0x1c004836105c2 0x452b864900aa 0x3cc07a8003111e)) (q (w 0x75400540158026 0x23d447b8a210fca 0x2d436986d50b06 0x8fc17085f31196) (w 0x197c12081968017 0x1bb4383876705ea 0x1436987870d3a 0x1c11f852d001e))))))) (q (q (q (w 0x35941538a5a802f 0x245400f80d50062 0x12b400b88f511de 0xafc16380150f0a) (w 0xf8c17083610016 0x295c44788c10c92 0x3c00280030026 0x1c02a852d0002)) (q (w 0x44183400b8012 0x2c00680050c92 0x1c000800900aa 0xb402240018006) (w 0x24006852d0b3a 0x1c02a800b0be6 0xe46a80018002 0x180010091))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h27 h28 h32 h44 h58 h59 h64 h78 h79 h92 h100 h114 h122 h127 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2595842 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4008,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1110 85),(R (R Z2140 u44 44) u58 58),(R u121 Z3150 121)⟩,⟨⟨(R u78 Z287 78),(R Z4112 u100 100),(R u78 Z287 78),(R u78 Z287 78)⟩,(R u92 Z1326 92),Z2358,Z3441⟩,⟨Z547,(R u37 (R u1 Z1678 1) 37),(R (R u114 Z2593 114) u122 122),Z3668⟩,⟨(R Z908 u50 50),(R u101 Z1935 101),Z2814,Z3861⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4027,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1166 85),(R (R Z2195 u44 44) u59 59),(R Z3209 u122 122)⟩,⟨⟨Z376,(R Z4132 u127 127),Z376,Z376⟩,(R (R u92 (R Z1442 u91 91) 92) u96 96),Z2382,Z3510⟩,⟨(R u79 (R u78 Z645 78) 79),Z1765,Z2645,Z3737⟩,⟨(R u27 Z956 27),(R u101 Z1987 101),Z2869,(R Z3895 u12 12)⟩⟩,⟨⟨⟨Z88,Z4046,Z88,Z88⟩,Z1201,Z2253,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨(R u65 Z440 65),(R Z4156 u60 60),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1507,(R u79 Z2426 79),Z3570⟩,⟨(R u79 Z763 79),(R Z1814 u100 100),(R u114 Z2686 114),Z3774⟩,⟨(R Z1011 u28 28),Z2024,(R u57 Z2924 57),(R Z3923 u12 12)⟩⟩,⟨⟨⟨Z139,Z4093,Z139,Z139⟩,(R u57 (R u27 Z1251 27) 57),(R u101 Z2310 101),Z3339⟩,⟨(R u78 Z496 78),(R u32 (R u27 Z1560 27) 32),Z2483,Z3632⟩,⟨(R u78 Z814 78),(R u101 Z1891 101),(R Z2776 u50 50),Z3821⟩,⟨(R u85 Z1064 85),Z2064,(R (R u121 Z2945 121) u122 122),Z3983⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4012 u60 60),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1129,Z2152,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u78 Z293 78),Z4117,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u27 Z1355 27),(R u78 Z2365 78),Z3471⟩,⟨(R u92 Z597 92),(R u101 (R u65 Z1704 65) 101),Z2613,Z3708⟩,⟨(R u114 Z925 114),(R u101 Z1939 101),Z2826,Z3874⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4031 u60 60),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1170 85),Z2201,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z400,Z4137,Z400,Z400⟩,(R u21 Z1456 21),Z2388,Z3517⟩,⟨(R u78 Z700 78),Z1774,Z2654,Z3752⟩,⟨Z972,(R u101 Z1997 101),Z2882,(R Z3906 u100 100)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4079 u100 100),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1215,Z2261,Z3320⟩,⟨⟨(R u65 Z450 65),(R Z4160 u127 127),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1518,Z2439,Z3577⟩,⟨(R u79 Z774 79),Z1828,(R u37 (R u21 Z2710 21) 37),Z3789⟩,⟨(R u92 Z1017 92),Z2029,(R u57 Z2928 57),(R Z3929 u12 12)⟩⟩,⟨⟨⟨Z160,(R Z4098 u60 60),Z160,Z160⟩,(R Z1282 u91 91),(R u101 Z2320 101),Z3359⟩,⟨Z501,(R (R (R Z1601 u91 91) u96 96) u127 127),Z2487,Z3649⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1898 101),(R u114 Z2792 114),Z3827⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u57 Z2076 57),(R u92 Z3085 92),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4016 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1140 21),(R Z2167 u122 122),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u79 Z334 79),Z4122,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2369,Z3495⟩,⟨Z606,Z1727,(R Z2619 u59 59),Z3715⟩,⟨Z936,(R u37 Z1969 37),Z2838,Z3879⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4037,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1189,Z2217,(R Z3237 u59 59)⟩,⟨⟨Z404,Z4148,Z404,Z404⟩,(R u85 Z1487 85),(R Z2404 u15 15),Z3524⟩,⟨(R u78 Z709 78),Z1785,(R (R Z2669 u50 50) u60 60),Z3759⟩,⟨Z989,Z2009,Z2893,Z3911⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4083,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1224,(R Z2270 u100 100),Z3325⟩,⟨⟨Z479,(R Z4164 u127 127),Z479,Z479⟩,(R u78 Z1543 78),(R (R Z2460 u44 44) u64 64),Z3613⟩,⟨(R u32 Z797 32),Z1841,(R u101 (R u85 Z2736 85) 101),Z3795⟩,⟨(R u92 Z1035 92),Z2046,(R u121 Z2937 121),(R Z3934 u12 12)⟩⟩,⟨⟨⟨Z175,(R Z4102 u127 127),Z175,Z175⟩,(R Z1309 u28 28),Z2332,Z3403⟩,⟨Z512,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u114 Z2579 114),Z3654⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1907 37),(R u114 Z2797 114),Z3831⟩,⟨(R u21 Z1081 21),(R u121 Z2100 121),Z3105,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4022 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1156 85),Z2188,Z3199⟩,⟨⟨(R u79 Z344 79),Z4128,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u92 Z1435 92),(R u78 Z2373 78),Z3505⟩,⟨Z613,Z1756,Z2641,Z3721⟩,⟨(R u27 Z945 27),(R u37 Z1974 37),(R Z2856 u127 127),Z3883⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4041,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1195,Z2221,Z3307⟩,⟨⟨(R u1 Z417 1),Z4152,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1496,Z2413,Z3564⟩,⟨(R u78 Z719 78),Z1809,Z2678,Z3763⟩,⟨Z996,Z2019,Z2908,(R Z3917 u127 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4089,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u57 (R u27 Z1239 27) 57),(R u37 Z2287 37),Z3331⟩,⟨Z489,Z1553,Z2471,Z3617⟩,⟨(R u79 (R u78 Z807 78) 79),(R u37 Z1873 37),Z2753,Z3813⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2053,(R u121 Z2941 121),(R Z3938 u12 12)⟩⟩,⟨⟨⟨Z184,(R Z4107 u100 100),Z184,Z184⟩,(R (R Z1314 u28 28) u58 58),Z2343,Z3424⟩,⟨(R u79 Z539 79),Z1659,(R (R u114 Z2588 114) u122 122),Z3661⟩,⟨Z883,(R u37 Z1913 37),Z2806,Z3837⟩,⟨(R u85 Z1104 85),Z2117,(R u57 Z3117 57),Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4009,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1111 85),(R (R Z2141 u44 44) u58 58),(R Z3155 u127 127)⟩,⟨⟨(R u78 Z288 78),(R (R Z4113 u100 100) u127 127),(R u78 Z288 78),(R u78 Z288 78)⟩,(R u92 Z1328 92),(R u78 Z2359 78),Z3447⟩,⟨(R u79 Z551 79),(R u101 (R u65 Z1692 65) 101),Z2594,Z3670⟩,⟨Z921,(R u101 Z1936 101),Z2815,Z3866⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4028,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1167 85),(R Z2196 u59 59),(R Z3210 u122 122)⟩,⟨⟨Z378,Z4134,Z378,Z378⟩,(R (R u92 (R Z1443 u91 91) 92) u96 96),Z2383,Z3512⟩,⟨(R u79 (R u78 Z647 78) 79),Z1770,Z2646,Z3739⟩,⟨Z959,(R u101 Z1988 101),Z2875,Z3900⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4047 u60 60),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u32 Z1202 32),Z2255,Z3317⟩,⟨⟨(R u65 Z443 65),(R Z4157 u60 60),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 Z1511 32),(R Z2429 u127 127),Z3572⟩,⟨(R u79 Z771 79),Z1819,(R u114 Z2688 114),Z3784⟩,⟨(R Z1013 u28 28),Z2025,(R u57 Z2925 57),(R Z3926 u12 12)⟩⟩,⟨⟨⟨Z141,Z4095,Z141,Z141⟩,(R u121 Z1268 121),(R u101 Z2311 101),Z3341⟩,⟨(R u78 Z497 78),(R u32 Z1562 32),Z2484,Z3635⟩,⟨(R u78 Z816 78),(R u101 Z1894 101),(R Z2778 u50 50),Z3823⟩,⟨(R u85 Z1065 85),(R u57 Z2067 57),(R u121 Z3027 121),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4013,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1130 21),Z2154,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z296 u69 69),Z4119,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u27 Z1358 27),Z2366,Z3475⟩,⟨(R u92 Z599 92),Z1712,(R Z2615 u59 59),Z3710⟩,⟨(R u114 Z927 114),(R u101 Z1941 101),Z2829,Z3875⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4032,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1171 85),Z2205,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z401,(R Z4138 u60 60),Z401,Z401⟩,Z1470,Z2390,Z3519⟩,⟨(R u78 Z703 78),Z1775,Z2657,Z3753⟩,⟨Z981,(R u101 Z1998 101),(R Z2884 u64 64),Z3907⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4080 u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1218,Z2262,Z3321⟩,⟨⟨Z455,(R Z4161 u127 127),Z455,Z455⟩,(R u78 Z1532 78),(R (R Z2456 u44 44) u64 64),Z3578⟩,⟨(R u79 Z775 79),Z1831,(R u37 (R u21 Z2716 21) 37),Z3791⟩,⟨(R u92 Z1020 92),Z2030,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3930 u12 12)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4099,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1288,Z2325,Z3372⟩,⟨(R u78 Z502 78),(R u32 Z1608 32),Z2488,Z3651⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R Z1904 u69 69) 101),Z2793,Z3828⟩,⟨Z1076,(R u57 Z2080 57),(R u92 Z3096 92),(R Z3993 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4017,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1142 21),(R Z2168 u122 122),Z3187⟩,⟨⟨(R u79 Z335 79),(R Z4123 u127 127),(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),(R u78 Z2370 78),Z3496⟩,⟨(R u92 Z608 92),(R Z1735 u50 50),Z2630,Z3716⟩,⟨(R u27 Z941 27),(R u37 Z1970 37),Z2839,Z3880⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4038 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u32 Z1190 32),Z2218,Z3301⟩,⟨⟨Z405,Z4149,Z405,Z405⟩,(R u85 Z1488 85),(R Z2406 u15 15),Z3525⟩,⟨(R u78 Z713 78),Z1788,(R u114 Z2674 114),Z3760⟩,⟨Z990,Z2011,Z2903,Z3914⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4084,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1227,(R Z2271 u100 100),Z3326⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R Z4165 u60 60),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,(R u78 Z1545 78),(R (R Z2461 u44 44) u64 64),Z3614⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R Z1842 u44 44),(R u101 (R u85 Z2742 85) 101),Z3799⟩,⟨Z1038,Z2047,(R u121 Z2938 121),(R Z3935 u12 12)⟩⟩,⟨⟨⟨Z178,(R Z4103 u100 100),Z178,Z178⟩,(R (R Z1310 u28 28) u58 58),Z2335,Z3412⟩,⟨(R u27 Z528 27),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R u114 Z2580 114),Z3656⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1908 37),(R u114 Z2798 114),Z3832⟩,⟨(R u21 Z1083 21),(R u121 Z2102 121),(R u57 Z3106 57),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4023,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1157 85),(R (R Z2191 u44 44) u59 59),(R Z3205 u122 122)⟩,⟨⟨(R u79 Z346 79),Z4129,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u92 Z1436 92),(R u78 Z2374 78),Z3506⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u114 Z1757 114),Z2642,Z3722⟩,⟨Z946,Z1983,(R Z2858 u127 127),Z3884⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4043,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u32 Z1197 32),Z2222,(R (R Z3312 u96 96) u127 127)⟩,⟨⟨Z429,(R Z4153 u127 127),Z429,Z429⟩,Z1500,(R u79 Z2415 79),Z3566⟩,⟨(R u78 Z720 78),Z1810,Z2680,Z3764⟩,⟨Z1002,Z2020,Z2910,(R Z3920 u12 12)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4090,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u57 Z1242 57),Z2299,Z3333⟩,⟨(R u78 Z491 78),(R u32 (R u27 Z1554 27) 32),Z2472,Z3618⟩,⟨(R u79 Z808 79),(R u37 (R Z1888 u5 5) 37),Z2767,Z3816⟩,⟨(R u85 Z1060 85),Z2057,(R u121 Z2942 121),(R (R Z3939 u12 12) u127 127)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4108 u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u92 Z1315 92),Z2346,Z3427⟩,⟨Z542,(R u37 (R u1 Z1666 1) 37),(R (R u114 Z2589 114) u122 122),Z3663⟩,⟨Z894,(R u101 Z1932 101),Z2811,Z3840⟩,⟨(R u85 Z1107 85),Z2124,(R u57 Z3118 57),Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4010,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1112 85),(R (R Z2143 u44 44) u58 58),Z3158⟩,⟨⟨(R u78 Z290 78),Z4114,(R u78 Z290 78),(R u78 Z290 78)⟩,(R Z1339 u122 122),Z2361,Z3449⟩,⟨(R u79 Z556 79),(R u101 (R u65 Z1698 65) 101),Z2604,Z3680⟩,⟨(R u114 Z922 114),(R u101 Z1937 101),Z2823,Z3868⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4029,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1168 85),Z2198,Z3225⟩,⟨⟨Z379,Z4135,Z379,Z379⟩,(R (R u92 (R Z1445 u91 91) 92) u96 96),Z2385,Z3514⟩,⟨(R u79 (R u78 Z648 78) 79),Z1771,Z2647,Z3742⟩,⟨Z968,(R u101 Z1995 101),(R Z2880 u64 64),Z3901⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4048,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1205,Z2256,Z3318⟩,⟨⟨(R u65 Z446 65),Z4158,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u32 Z1513 32),Z2435,Z3574⟩,⟨(R u79 Z772 79),Z1822,Z2691,Z3786⟩,⟨(R Z1014 u28 28),Z2027,(R u57 Z2926 57),(R Z3927 u12 12)⟩⟩,⟨⟨⟨Z151,Z4096,Z151,Z151⟩,(R u121 Z1271 121),(R u101 Z2316 101),Z3351⟩,⟨(R u78 Z498 78),(R u27 Z1566 27),Z2485,Z3637⟩,⟨(R u78 Z818 78),(R u101 Z1895 101),(R u114 Z2790 114),Z3825⟩,⟨(R u85 Z1066 85),(R u57 Z2070 57),(R u121 Z3028 121),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4014,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1131 21),(R Z2164 u122 122),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4120,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2367,Z3488⟩,⟨(R u92 Z601 92),Z1723,(R Z2616 u59 59),Z3712⟩,⟨(R u114 Z929 114),Z1958,Z2830,Z3876⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4033 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1182,Z2207,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z402,Z4139,Z402,Z402⟩,(R u85 Z1475 85),Z2394,Z3521⟩,⟨(R u78 Z705 78),Z1782,Z2666,Z3756⟩,⟨(R Z983 u91 91),(R u101 Z1999 101),(R Z2885 u64 64),Z3908⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4081,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1220,Z2265,Z3322⟩,⟨⟨Z459,(R Z4162 u60 60),Z459,Z459⟩,Z1533,(R (R Z2458 u44 44) u64 64),Z3579⟩,⟨(R u79 Z776 79),(R Z1839 u44 44),(R u37 (R u21 Z2719 21) 37),Z3792⟩,⟨(R u92 Z1023 92),Z2031,(R u121 Z2935 121),(R Z3931 u12 12)⟩⟩,⟨⟨⟨Z172,Z4100,Z172,Z172⟩,Z1294,Z2329,Z3384⟩,⟨(R u78 Z503 78),(R u32 Z1609 32),(R Z2511 u50 50),Z3652⟩,⟨(R u21 (R u1 Z847 1) 21),Z1905,Z2794,Z3829⟩,⟨(R u21 Z1077 21),(R u121 Z2093 121),(R u92 Z3097 92),(R Z3994 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4020,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1143 21),(R Z2169 u122 122),Z3194⟩,⟨⟨Z336,Z4124,Z336,Z336⟩,(R (R u27 Z1367 27) u59 59),(R u78 Z2371 78),Z3500⟩,⟨(R u92 Z610 92),(R Z1737 u50 50),Z2636,Z3718⟩,⟨Z943,(R u37 Z1971 37),Z2842,Z3881⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4039,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u32 Z1191 32),Z2219,Z3302⟩,⟨⟨(R u1 Z408 1),Z4150,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1490 85),Z2409,Z3545⟩,⟨(R u78 Z717 78),Z1791,(R u114 Z2675 114),Z3761⟩,⟨Z992,Z2016,Z2906,(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4085,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1230 u96 96),Z2276,Z3327⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R Z4166 u60 60) u127 127),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,(R u78 Z1546 78),Z2464,Z3615⟩,⟨(R u79 (R u78 Z804 78) 79),(R Z1843 u44 44),(R u101 (R u85 Z2745 85) 101),Z3800⟩,⟨(R u21 Z1044 21),Z2051,(R u121 Z2939 121),(R Z3936 u12 12)⟩⟩,⟨⟨⟨Z179,(R Z4104 u100 100),Z179,Z179⟩,(R (R Z1311 u28 28) u58 58),Z2340,Z3415⟩,⟨(R u27 Z532 27),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u114 Z2583 114),Z3658⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1910 37),Z2799,Z3833⟩,⟨(R u21 Z1085 21),(R u121 Z2106 121),(R u57 Z3111 57),Z3998⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4024,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1158 85),(R (R Z2193 u44 44) u59 59),(R Z3206 u122 122)⟩,⟨⟨(R Z349 u69 69),(R Z4130 u60 60),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u92 Z1440 92),(R u78 Z2375 78),Z3508⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u114 Z1758 114),Z2643,Z3724⟩,⟨(R u27 Z953 27),(R u101 Z1985 101),Z2859,Z3885⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4044,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u32 Z1199 32),Z2250,(R (R Z3313 u96 96) u127 127)⟩,⟨⟨(R u65 Z434 65),Z4154,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u32 Z1501 32),(R u79 Z2417 79),Z3568⟩,⟨(R u78 Z721 78),Z1811,Z2682,Z3767⟩,⟨Z1008,Z2022,Z2911,(R Z3921 u12 12)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4091,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u57 Z1245 57),(R u101 Z2304 101),Z3335⟩,⟨(R u78 Z492 78),(R u32 Z1557 32),Z2478,Z3619⟩,⟨(R u79 Z810 79),(R u101 Z1889 101),Z2768,Z3817⟩,⟨(R u85 Z1061 85),(R Z2058 u100 100),(R u121 Z2943 121),Z3981⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u14 14),(R Z4110 u100 100),(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u92 Z1316 92),(R Z2353 u14 14),Z3428⟩,⟨(R u79 Z543 79),(R u37 (R u1 Z1672 1) 37),(R (R u114 Z2591 114) u122 122),Z3665⟩,⟨Z897,(R u101 Z1933 101),Z2812,Z3841⟩,⟨(R u85 Z1108 85),Z2135,(R u121 Z3137 121),Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4011 u60 60),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1128,Z2144,Z3178⟩,⟨⟨(R u78 Z291 78),Z4115,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u27 Z1353 27),(R u78 Z2362 78),Z3470⟩,⟨(R u92 Z594 92),(R u101 (R u65 Z1703 65) 101),Z2607,Z3707⟩,⟨(R u114 Z924 114),(R u101 Z1938 101),Z2824,Z3873⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4030,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1169 85),Z2200,Z3231⟩,⟨⟨Z392,Z4136,Z392,Z392⟩,(R u21 Z1449 21),Z2387,Z3515⟩,⟨(R u79 Z660 79),Z1773,Z2653,Z3746⟩,⟨Z969,(R u101 Z1996 101),(R Z2881 u64 64),Z3904⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4049 u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1214,Z2259,Z3319⟩,⟨⟨(R u65 Z449 65),Z4159,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u32 Z1515 32),Z2437,Z3575⟩,⟨(R u79 Z773 79),Z1825,(R Z2698 u100 100),Z3787⟩,⟨(R Z1015 u28 28),Z2028,(R u57 Z2927 57),(R (R Z3928 u12 12) u100 100)⟩⟩,⟨⟨⟨Z157,(R Z4097 u60 60),Z157,Z157⟩,(R u121 Z1280 121),(R u101 Z2317 101),Z3352⟩,⟨Z500,(R u27 Z1571 27),Z2486,Z3641⟩,⟨Z821,(R u101 Z1896 101),(R u114 Z2791 114),Z3826⟩,⟨(R u85 Z1068 85),(R u57 Z2074 57),(R u121 Z3039 121),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4015 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1133 21),(R Z2166 u122 122),(R Z3183 u58 58)⟩,⟨⟨(R u79 Z331 79),(R Z4121 u60 60),(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),(R u78 Z2368 78),Z3491⟩,⟨(R u92 Z605 92),Z1725,(R Z2618 u59 59),Z3713⟩,⟨Z930,(R u37 Z1960 37),Z2832,Z3878⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4036,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u32 Z1187 32),Z2214,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z403,(R Z4140 u127 127),Z403,Z403⟩,(R u85 Z1481 85),Z2399,Z3522⟩,⟨(R u78 Z707 78),Z1784,(R (R Z2668 u50 50) u60 60),Z3758⟩,⟨(R Z984 u91 91),(R u101 Z2000 101),Z2887,Z3909⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4082,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1221,Z2268,Z3323⟩,⟨⟨Z469,Z4163,Z469,Z469⟩,(R u78 Z1536 78),(R Z2459 u64 64),Z3591⟩,⟨Z777,(R Z1840 u44 44),(R u37 (R u21 Z2720 21) 37),Z3794⟩,⟨(R u92 Z1029 92),Z2045,(R u121 Z2936 121),(R Z3933 u12 12)⟩⟩,⟨⟨⟨Z173,(R Z4101 u127 127),Z173,Z173⟩,Z1305,Z2330,Z3397⟩,⟨(R u78 Z504 78),(R u32 Z1620 32),(R u121 (R u114 Z2516 114) 121),Z3653⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1906 37),(R u114 Z2796 114),Z3830⟩,⟨(R u21 Z1080 21),(R u121 Z2096 121),(R Z3099 u122 122),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4021,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1144 21),Z2170,Z3198⟩,⟨⟨(R u79 Z343 79),Z4126,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u92 Z1434 92),Z2372,Z3501⟩,⟨(R u92 Z611 92),(R u114 Z1755 114),Z2639,Z3719⟩,⟨(R u27 Z944 27),(R u37 Z1972 37),Z2851,Z3882⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4040,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u32 Z1193 32),Z2220,Z3304⟩,⟨⟨(R u1 Z411 1),(R Z4151 u60 60),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1493 85),(R u79 Z2412 79),Z3563⟩,⟨(R u78 Z718 78),Z1808,(R u114 Z2677 114),Z3762⟩,⟨Z993,Z2017,Z2907,Z3916⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4086,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1235,(R u37 Z2278 37),Z3328⟩,⟨⟨(R u78 Z486 78),(R Z4167 u127 127),(R u78 Z486 78),(R u78 Z486 78)⟩,(R Z1548 u96 96),Z2466,Z3616⟩,⟨(R u79 (R u78 Z805 78) 79),(R Z1844 u44 44),(R u101 (R u85 Z2746 85) 101),Z3810⟩,⟨(R u21 Z1046 21),Z2052,(R u121 Z2940 121),(R (R Z3937 u12 12) u60 60)⟩⟩,⟨⟨⟨Z181,(R Z4105 u100 100),Z181,Z181⟩,(R (R Z1312 u28 28) u58 58),Z2341,Z3418⟩,⟨(R (R Z534 u12 12) u15 15),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R u114 Z2586 114),Z3660⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1911 37),Z2803,Z3835⟩,⟨(R u85 Z1103 85),Z2112,(R u57 Z3112 57),Z3999⟩⟩⟩,⟨⟨⟨⟨Z35,Z4025,Z35,Z35⟩,(R u85 Z1159 85),(R (R Z2194 u44 44) u59 59),(R Z3207 u122 122)⟩,⟨⟨Z370,Z4131,Z370,Z370⟩,(R (R u92 (R Z1441 u91 91) 92) u96 96),Z2376,Z3509⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R Z1760 u100 100),Z2644,Z3735⟩,⟨(R u27 Z954 27),(R u101 Z1986 101),Z2863,Z3886⟩⟩,⟨⟨⟨Z87,Z4045,Z87,Z87⟩,(R u32 Z1200 32),Z2252,(R (R Z3314 u96 96) u127 127)⟩,⟨⟨(R u65 Z437 65),Z4155,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u32 Z1504 32),(R u79 Z2421 79),Z3569⟩,⟨(R u78 Z723 78),(R Z1813 u100 100),(R u114 Z2684 114),Z3769⟩,⟨(R Z1010 u28 28),Z2023,(R u57 Z2923 57),(R Z3922 u12 12)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4092,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 (R u27 Z1248 27) 57),(R u101 Z2307 101),Z3337⟩,⟨Z495,(R u32 (R u27 Z1558 27) 32),Z2482,Z3620⟩,⟨(R u79 Z812 79),(R u101 Z1890 101),Z2769,Z3820⟩,⟨(R u85 Z1062 85),(R Z2060 u100 100),(R u121 Z2944 121),Z3982⟩⟩,⟨⟨⟨(R u78 Z284 78),(R (R Z4111 u60 60) u100 100),(R u78 Z284 78),(R u78 Z284 78)⟩,(R u92 Z1325 92),Z2356,Z3430⟩,⟨(R u79 Z545 79),(R u37 (R u1 Z1677 1) 37),(R (R u114 Z2592 114) u122 122),Z3666⟩,⟨(R Z906 u50 50),(R u101 Z1934 101),Z2813,Z3854⟩,⟨(R u85 Z1109 85),(R (R Z2138 u44 44) u58 58),(R u121 Z3138 121),Z4007⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
