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
private def s2596468 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16912769148) (lf 57349) (lf 57349)) (lf 8781505959783715618958) (lf 990910679573217428) (lf 2056315)) (node (node (lf 11611021453) (lf 14227955796) (lf 11611021453) (lf 11611021453)) (lf 16845873339) (lf 139103322218709) (lf 3358995)) (node (lf 14832607373) (lf 47833655336967) (lf 61029942616103) (lf 3293511)) (node (lf 1384489) (lf 7449862223) (lf 69826438291535) (lf 3441009))) (node (node (node (lf 1089541) (lf 11275321384) (lf 1089541) (lf 1089541)) (lf 132503030849681) (lf 9076798002144061571270) (lf 141304224768237)) (node (node (lf 1812111379) (lf 15772418144) (lf 1812111379) (lf 1812111379)) (lf 12685107381) (lf 69825364451415) (lf 3227943)) (node (lf 999903581619568790) (lf 44535120453641) (lf 9076870067985174806694) (lf 3342673)) (node (lf 8560081976655523119240) (lf 53331750412361) (lf 62129856716849) (lf 3441021))) (node (node (node (lf 13221798021) (lf 14227767363) (lf 13221798021) (lf 13221798021)) (lf 837768498751226002) (lf 8255168603) (lf 1720444884026638398)) (node (node (lf 5704687637) (lf 16913358972) (lf 5704687637) (lf 5704687637)) (lf 12819316910) (lf 1585320401457348640) (lf 3211569)) (node (lf 1351843) (lf 745539) (lf 16712016041) (lf 3293533)) (node (lf 4094042157) (lf 132506252353741) (lf 8892402629997261095088) (lf 116557896908816))) (node (node (node (lf 2751537159) (lf 16913031292) (lf 2751537159) (lf 2751537159)) (lf 170428463464486) (lf 53332555767885) (lf 3293443)) (node (lf 18790645768) (lf 1728707) (lf 9445746396616225063072) (lf 3391803)) (node (lf 6641602578041397330052) (lf 14027432133) (lf 13429788191944845393964) (lf 3408231)) (node (lf 7449485359) (lf 14698602707) (lf 2056371) (lf 1335368)))) (node (node (node (node (lf 548883) (lf 11274838056) (lf 548883) (lf 548883)) (lf 3288719377) (lf 1761367) (lf 8523833435)) (node (node (lf 113809185431687) (lf 138552693194836) (lf 113809185431687) (lf 113809185431687)) (lf 12550824091) (lf 16980386013) (lf 3375385)) (node (lf 990895282853200012) (lf 98531217785703672605851654) (lf 13208364209916567371814) (lf 3424585)) (node (lf 10920688686960707141640) (lf 14027448519) (lf 110621361578709332567638062) (lf 3539313))) (node (node (node (lf 2483200005) (lf 116560312827956) (lf 2483200005) (lf 2483200005)) (lf 132503030800529) (lf 9076798002144061472918) (lf 141304224653501)) (node (node (lf 12013707411) (lf 15033417824) (lf 12013707411) (lf 12013707411)) (lf 139100905971885) (lf 12913288357382577635406) (lf 3424553)) (node (lf 1318945) (lf 57729796874249) (lf 57731273269289) (lf 3473749)) (node (lf 10994736881380318609442) (lf 53331750395977) (lf 13577312605488510992432) (lf 3383707))) (node (node (node (lf 4764803079) (lf 15033172035) (lf 4764803079) (lf 4764803079)) (lf 1387141674136125476) (lf 14832853203) (lf 141303956250849)) (node (node (lf 14295408787) (lf 138554572243056) (lf 14295408787) (lf 14295408787)) (lf 1441185969645944864) (lf 123710025179297) (lf 3391797)) (node (lf 1351717) (lf 1794253) (lf 876643) (lf 3293535)) (node (lf 7315365933) (lf 1080987069898670284) (lf 1007699) (lf 131951059927056))) (node (node (node (lf 4899020805) (lf 14362001480) (lf 4899020805) (lf 4899020805)) (lf 170428463464486) (lf 12839366271999406669900) (lf 3375365)) (node (lf 155037179535378) (lf 42336097181701) (lf 15235326117) (lf 3408193)) (node (lf 2751782919) (lf 14832738501) (lf 139104396091597) (lf 3539303)) (node (lf 7449600047) (lf 1744981) (lf 1126035161941164210) (lf 14362632278)))) (node (node (node (node (lf 1335429) (lf 117659019165736) (lf 1335429) (lf 1335429)) (lf 7583703085) (lf 188022327492678) (lf 16846119099)) (node (node (lf 13892706439) (lf 14362173526) (lf 13892706439) (lf 13892706439)) (lf 4094124085) (lf 16980353229) (lf 3490073)) (node (lf 14966595739) (lf 127007486173319) (lf 128108608413863) (lf 3162443)) (node (lf 10920940892388331913224) (lf 14966972615) (lf 132507191861423) (lf 3539315))) (node (node (node (lf 9463472261) (lf 12080472116) (lf 9463472261) (lf 9463472261)) (lf 434227) (lf 136904298930391) (lf 1153060609606910140)) (node (node (lf 14161240211) (lf 16644882534) (lf 14161240211) (lf 14161240211)) (lf 1564735) (lf 15101321431) (lf 3162411)) (node (lf 1319057) (lf 12101532526851584983048) (lf 16175145191) (lf 3408215)) (node (lf 1433763) (lf 62128917192777) (lf 13577312604388730732592) (lf 3506559))) (node (node (node (lf 13355786375) (lf 876611) (lf 13355786375) (lf 13355786375)) (lf 12685058227) (lf 14967070875) (lf 141303889133792)) (node (node (lf 14295670933) (lf 16912466044) (lf 14295670933) (lf 14295670933)) (lf 175925887369248) (lf 141302345474257) (lf 3522869)) (node (lf 10773096719422698307588) (lf 1794243) (lf 1925347) (lf 3408225)) (node (lf 11611185293) (lf 5839167571) (lf 679987) (lf 11274616867))) (node (node (node (lf 4899282953) (lf 1925192) (lf 4899282953) (lf 4899282953)) (lf 2031784) (lf 12839492374438441812044) (lf 3522821)) (node (lf 1794203) (lf 14295867589) (lf 15906414757) (lf 3522881)) (node (lf 6912598055) (lf 14832738445) (lf 139104127393965) (lf 3309933)) (node (lf 11879702671) (lf 1531270608053633044) (lf 17249018103) (lf 15436374118)))) (node (node (node (node (lf 1597575) (lf 15771959336) (lf 1597575) (lf 1597575)) (lf 7583703057) (lf 122610110881991) (lf 1711436586065690716)) (node (node (lf 7674638247921714299016) (lf 138552827412566) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8389107765) (lf 69825498701915) (lf 3178789)) (node (lf 14966546575) (lf 1035945575395639430) (lf 9076870068535266394278) (lf 3293515)) (node (lf 11879653541) (lf 14966972559) (lf 1974385) (lf 3219847))) (node (node (node (lf 11074117765) (lf 138550545711156) (lf 11074117765) (lf 11074117765)) (lf 417811) (lf 136354476007636) (lf 69827243663455)) (node (node (lf 5704425491) (lf 16108052592) (lf 5704425491) (lf 5704425491)) (lf 1040447) (lf 1843297) (lf 3309867)) (node (lf 303139) (lf 630851) (lf 132506789404841) (lf 3539287)) (node (lf 1925307) (lf 101553901350691461298487312) (lf 141303419347121) (lf 98965710602256))) (node (node (node (lf 13356032135) (lf 16107724912) (lf 13356032135) (lf 13356032135)) (lf 12685058197) (lf 1810525) (lf 3219847)) (node (lf 14429642887) (lf 680003) (lf 8302034753247350751392) (lf 3473719)) (node (lf 12148088997) (lf 7315529805) (lf 68727060930605) (lf 3514795)) (node (lf 8707709976289488437388) (lf 5839151123) (lf 2023635) (lf 548899))) (node (node (node (lf 92368171745412) (lf 1032264) (lf 92368171745412) (lf 92368171745412)) (lf 94905178124558541550665754) (lf 139103053766869) (lf 3178761)) (node (lf 14832378011) (lf 1630279) (lf 129757540286628) (lf 3260741)) (node (lf 127005338443943) (lf 6376005711) (lf 62129856897103) (lf 3309935)) (node (lf 16040452263) (lf 117112149942421) (lf 17249018089) (lf 16107462768))))) (node (node (node (node (node (lf 548869) (lf 1032227) (lf 548869) (lf 548869)) (lf 1450033) (lf 972894631594852500) (lf 8523849851)) (node (node (lf 13758505101) (lf 15772319828) (lf 13758505101) (lf 13758505101)) (lf 12819325107) (lf 15101305045) (lf 3227925)) (node (lf 846764701211852940) (lf 56629748359175) (lf 57731273252903) (lf 3342663)) (node (lf 26940786663461) (lf 6375989263) (lf 69826438291503) (lf 3457393))) (node (node (node (lf 1409359877) (lf 12080144436) (lf 1409359877) (lf 1409359877)) (lf 97318390276241) (lf 8191327264458147414166) (lf 141304224768221)) (node (node (lf 10109185075051814354963) (lf 131956428636256) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 139100906021045) (lf 69825364418639) (lf 3309863)) (node (lf 999903581619568782) (lf 57729259986953) (lf 1908841) (lf 3375445)) (node (lf 385069) (lf 62127843434569) (lf 62129722695729) (lf 3506557))) (node (node (node (lf 7231862348606289805445) (lf 14228676692) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1482805) (lf 6376087579) (lf 141304224751857)) (node (node (lf 46732801122309) (lf 1032299) (lf 46732801122309) (lf 46732801122309)) (lf 4228358193) (lf 1585320401457250336) (lf 3309873)) (node (lf 1368227) (lf 12175328519692063703106) (lf 136905372803241) (lf 3342685)) (node (lf 7315267629) (lf 123709085556881) (lf 9445818464106941382832) (lf 117657408552976))) (node (node (node (lf 4899020807) (lf 1032259) (lf 4899020807) (lf 4899020807)) (lf 20804255794) (lf 68725987057749) (lf 3318163)) (node (lf 18790744072) (lf 1859779) (lf 1859683) (lf 3277117)) (node (lf 1368103) (lf 14832771277) (lf 16980517101) (lf 3424615)) (node (lf 3154436111) (lf 14430134419) (lf 1859795) (lf 14227767331)))) (node (node (node (node (lf 9518817198302440767492) (lf 13087604776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7583703087) (lf 52232641470535) (lf 8523833403)) (node (node (lf 11745239183) (lf 14228111444) (lf 11745239183) (lf 11745239183)) (lf 16845856923) (lf 139103053717709) (lf 3408153)) (node (lf 990895282450497676) (lf 98531217821735768159698950) (lf 13208337187768711561254) (lf 3457353)) (node (lf 10920940892388331929636) (lf 14966989007) (lf 110621361574202983892762670) (lf 3359091))) (node (node (node (lf 4630683653) (lf 117659824472116) (lf 4630683653) (lf 4630683653)) (lf 797232803100295312) (lf 9076798001593970114710) (lf 141304224522429)) (node (node (lf 10403111059) (lf 15435915366) (lf 10403111059) (lf 10403111059)) (lf 16980091061) (lf 123710025195735) (lf 3457321)) (node (lf 270353) (lf 12101532530700077023300) (lf 62129453998121) (lf 3490133)) (node (lf 1433773) (lf 62127843418185) (lf 111225344864161882050265136) (lf 3408255))) (node (node (node (lf 4765048839) (lf 15033983072) (lf 4765048839) (lf 4765048839)) (lf 1387141674136125460) (lf 16846135515) (lf 141304157634800)) (node (node (lf 117110136283283) (lf 16107159664) (lf 117110136283283) (lf 117110136283283)) (lf 175926021685296) (lf 141302345490641) (lf 3424565)) (node (lf 29140078370853) (lf 1925325) (lf 1007723) (lf 3318163)) (node (lf 11879686309) (lf 1008921229322190992) (lf 1007667) (lf 16644177936))) (node (node (node (lf 2751602697) (lf 15033172040) (lf 2751602697) (lf 2751602697)) (lf 16711590057) (lf 12839492374438441861204) (lf 3416479)) (node (lf 155037179789339) (lf 46734143692805) (lf 15906709701) (lf 3440961)) (node (lf 6912548903) (lf 15906480325) (lf 139104396091565) (lf 3309929)) (node (lf 91277957943850287122137102) (lf 51132995510293) (lf 16712130791) (lf 15033172003)))) (node (node (node (node (lf 1597573) (lf 123156577386536) (lf 1597573) (lf 1597573)) (lf 3288670225) (lf 188022797295686) (lf 1135045110511911098)) (node (node (lf 44533509398537) (lf 15772336214) (lf 44533509398537) (lf 44533509398537)) (lf 8389107771) (lf 9298167940976811344076) (lf 3522841)) (node (lf 10805764239) (lf 127008023044231) (lf 127008828350631) (lf 3195211)) (node (lf 11342766245) (lf 16040714439) (lf 131407143362735) (lf 3252619))) (node (node (node (lf 10000343173) (lf 15772057652) (lf 10000343173) (lf 10000343173)) (lf 3959857203) (lf 136904298930389) (lf 1153060609606779068)) (node (node (lf 7748434236364146507923) (lf 138553901154406) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 516155) (lf 15101321423) (lf 3195179)) (node (lf 1843361) (lf 12101532530700077023240) (lf 16712016103) (lf 3424599)) (node (lf 1532079) (lf 53331750363153) (lf 141303419363565) (lf 3539327))) (node (node (node (lf 13355835527) (lf 1925187) (lf 13355835527) (lf 13355835527)) (lf 12148170917) (lf 14698569883) (lf 3162371)) (node (lf 117110136283269) (lf 1597507) (lf 141302345474209) (lf 3359031)) (node (lf 10773132750418740527108) (lf 1053962173398220994) (lf 2056427) (lf 3440993)) (node (lf 15906218149) (lf 6107603027) (lf 1666398938913718322) (lf 11275624488))) (node (node (node (lf 79791760605864921497911300) (lf 16107044936) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4228358203) (lf 123709890978005) (lf 3547567)) (node (lf 14698111123) (lf 13758931077) (lf 129757943185604) (lf 3547567)) (node (lf 6912532487) (lf 15906480269) (lf 9298240007368015970476) (lf 3342701)) (node (lf 16040468655) (lf 1531274456545656852) (lf 16712130793) (lf 1335403)))) (node (node (node (node (lf 1335443) (lf 131952670539816) (lf 1335443) (lf 1335443)) (lf 91882494582086001678942224) (lf 122610110881943) (lf 1711436586065690684)) (node (node (lf 7674638256168252850316) (lf 14362329174) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8389107757) (lf 53332690001999) (lf 3227941)) (node (lf 14966841487) (lf 44535120453701) (lf 8781695141208057757862) (lf 3342667)) (node (lf 11342749833) (lf 16040714383) (lf 62129856946257) (lf 3375485))) (node (node (node (lf 13221601413) (lf 12080627764) (lf 13221601413) (lf 13221601413)) (lf 12550840499) (lf 1794139) (lf 1720444884832075870)) (node (node (lf 46732801122323) (lf 2031723) (lf 46732801122323) (lf 46732801122323)) (lf 8523341871) (lf 53332690051105) (lf 3326251)) (node (lf 319523) (lf 745549) (lf 136904835915945) (lf 3391835)) (node (lf 1053944579064430754) (lf 132506252353743) (lf 141303419117745) (lf 9664225296))) (node (node (node (lf 7305658333200028598407) (lf 2031683) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12148056213) (lf 53332555817045) (lf 3227907)) (node (lf 117657878806662) (lf 811075) (lf 9445746397716005191840) (lf 3506487)) (node (lf 11342749829) (lf 6241755205) (lf 62129722466349) (lf 3539297)) (node (lf 1433647) (lf 14430150867) (lf 2023603) (lf 1335363))) (node (node (node (lf 1155085) (lf 117661971955796) (lf 1155085) (lf 1155085)) (lf 12819341499) (lf 14832853205) (lf 3211529)) (node (lf 14832328845) (lf 47834058006599) (lf 129757942939812) (lf 3293509)) (node (lf 127004935774343) (lf 7449747535) (lf 62129856897071) (lf 3342703)) (node (lf 12819226767) (lf 121510599237829) (lf 17249018073) (lf 2031651))))) (node (node (node (node (node (lf 155655) (lf 1335422) (lf 155655) (lf 155655)) (lf 3288719401) (lf 990909030104334484) (lf 8389615707)) (node (node (lf 918828891648401540) (lf 131955623329876) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819325083) (lf 139103322218701) (lf 3277077)) (node (lf 990879889287708812) (lf 56630687948871) (lf 61029808136231) (lf 3375433)) (node (lf 22542605918217) (lf 7449731087) (lf 69826438094895) (lf 3482023))) (node (node (node (lf 2483101701) (lf 13087703092) (lf 2483101701) (lf 2483101701)) (lf 132503030833321) (lf 9076798002144061571222) (lf 139105067180253)) (node (node (lf 10134659219) (lf 16644833376) (lf 10134659219) (lf 10134659219)) (lf 16980091067) (lf 12913153249393756520526) (lf 3375401)) (node (lf 999903581619536014) (lf 44535120437257) (lf 62129454243913) (lf 3391829)) (node (lf 483373) (lf 62128917192783) (lf 62129722499121) (lf 3539325))) (node (node (node (lf 1105927) (lf 14362001475) (lf 1105927) (lf 1105927)) (lf 33538661834773) (lf 104576584825608357357961242) (lf 141304224751841)) (node (node (lf 10182981059645083369476) (lf 1925246) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 4228358177) (lf 1585320401323032608) (lf 3326257)) (node (lf 1466531) (lf 1695949) (lf 893035) (lf 3211615)) (node (lf 4094009381) (lf 132505178579089) (lf 9445818463007429755056) (lf 123154966773776))) (node (node (node (lf 40134925950983) (lf 1597566) (lf 40134925950983) (lf 40134925950983)) (lf 20804157478) (lf 68725987057741) (lf 3326211)) (node (lf 153933775536136) (lf 1613893) (lf 13060772241828601151522) (lf 3350935)) (node (lf 3154452519) (lf 15906513101) (lf 16175177933) (lf 3457383)) (node (lf 7449468967) (lf 14698569875) (lf 1859763) (lf 14228414548)))) (node (node (node (node (lf 1106053) (lf 11274879016) (lf 1106053) (lf 1106053)) (lf 3288703017) (lf 1540282755446358086) (lf 16980599003)) (node (node (lf 13892722831) (lf 123159664394326) (lf 13892722831) (lf 13892722831)) (lf 9224227824150620029082) (lf 14832804045) (lf 3424537)) (node (lf 990895282853150860) (lf 127008023109831) (lf 13208364209916567142438) (lf 3490121)) (node (lf 10920940888539839889416) (lf 16040730831) (lf 132507192058063) (lf 3391859))) (node (node (node (lf 4630814725) (lf 123157382692916) (lf 4630814725) (lf 4630814725)) (lf 1080961229026328744) (lf 123709622509781) (lf 139104127525053)) (node (node (lf 12013723795) (lf 15772467302) (lf 12013723795) (lf 12013723795)) (lf 16980091053) (lf 15101321435) (lf 3506473)) (node (lf 794657) (lf 12101424440460528091144) (lf 1621357445551800360) (lf 3539285)) (node (lf 1417379) (lf 62128917192781) (lf 13577312605488510795824) (lf 3441023))) (node (node (node (lf 9666409167489381498887) (lf 15435874371) (lf 9666409167489381498887) (lf 9666409167489381498887)) (lf 1387137825643986964) (lf 14967070931) (lf 141304157634784)) (node (node (lf 12147925125) (lf 16913465468) (lf 12147925125) (lf 12147925125)) (lf 175926021685280) (lf 123709890961617) (lf 3473717)) (node (lf 29139809902597) (lf 1695939) (lf 1941739) (lf 3342687)) (node (lf 15906250925) (lf 1080978823360118928) (lf 811091) (lf 138548129792016))) (node (node (node (lf 4899086345) (lf 15435874376) (lf 4899086345) (lf 4899086345)) (lf 1474728) (lf 12839492374438441861196) (lf 3449251)) (node (lf 1269907) (lf 11953832472922519257092) (lf 15906709669) (lf 3473729)) (node (lf 56627600613383) (lf 13758931085) (lf 16980484301) (lf 3178861)) (node (lf 11879702695) (lf 1531274456545771588) (lf 16712130775) (lf 15033720928)))) (node (node (node (node (lf 1204359) (lf 126455112319016) (lf 1204359) (lf 1204359)) (lf 7583703081) (lf 1540282755446358086) (lf 2072701)) (node (node (lf 6493974569610265067656) (lf 131955757547606) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 68723570860085) (lf 1826911) (lf 3195163)) (node (lf 10403111055) (lf 963883583311200390) (lf 131407143297191) (lf 3244363)) (node (lf 11879653543) (lf 13893165199) (lf 1080995317913600174) (lf 3449251))) (node (node (node (lf 11074084997) (lf 131953475846196) (lf 11074084997) (lf 11074084997)) (lf 3557187603) (lf 123159866687700) (lf 1139548160517701820)) (node (node (lf 1220629) (lf 15436071014) (lf 1220629) (lf 1220629)) (lf 8523341883) (lf 14967070935) (lf 3244331)) (node (lf 15100813457) (lf 12101532530700077006856) (lf 15638257833) (lf 3473751)) (node (lf 1925295) (lf 62127843385361) (lf 141303419363537) (lf 10939924496))) (node (node (node (lf 11208417415) (lf 1597547) (lf 11208417415) (lf 11208417415)) (lf 12148170901) (lf 16846119067) (lf 3187075)) (node (lf 954862087049461892) (lf 565315) (lf 123709622460577) (lf 3408183)) (node (lf 11611218085) (lf 1679437) (lf 1941613) (lf 3473761)) (node (lf 15906349229) (lf 5704933395) (lf 2056439) (lf 12080021539))) (node (node (node (lf 92918464454791) (lf 2031688) (lf 92918464454791) (lf 92918464454791)) (lf 4094124083) (lf 139103322218715) (lf 3358983)) (node (lf 14698373275) (lf 14295801989) (lf 129757943185572) (lf 3178821)) (node (lf 88859811084653856798556166) (lf 8707854109071898083468) (lf 1957999) (lf 3211631)) (node (lf 12819226791) (lf 119311307530437) (lf 16712130777) (lf 1925283)))) (node (node (node (node (lf 1597587) (lf 16644374568) (lf 1597587) (lf 1597587)) (lf 97318524493969) (lf 119311441649815) (lf 1711436586065559612)) (node (node (lf 7674638256168252850312) (lf 126458870415456) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 68723570810925) (lf 69825498701911) (lf 3309861)) (node (lf 855771900466610318) (lf 57729259987013) (lf 9076843046387410583718) (lf 3359055)) (node (lf 15637815465) (lf 8781650092566125265038) (lf 62129856946225) (lf 3391869))) (node (node (node (lf 11074183301) (lf 589891) (lf 11074183301) (lf 11074183301)) (lf 12148170899) (lf 6376104027) (lf 1720444884832075838)) (node (node (lf 3556941829) (lf 2031851) (lf 3556941829) (lf 3556941829)) (lf 8523341883) (lf 53332689952801) (lf 3457327)) (node (lf 417827) (lf 647235) (lf 16712081641) (lf 3178845)) (node (lf 1417261) (lf 123709085573265) (lf 9445818464107210014928) (lf 13087408144))) (node (node (node (lf 1122313) (lf 2031811) (lf 1122313) (lf 1122313)) (lf 846776247694688404) (lf 68725987057755) (lf 3252619)) (node (lf 2214764553) (lf 1614019) (lf 9445746397716005126304) (lf 3522871)) (node (lf 12148121765) (lf 7315497029) (lf 68726792233005) (lf 3342691)) (node (lf 3288719399) (lf 14698586323) (lf 2056419) (lf 1597603))) (node (node (node (lf 1207006484530069517) (lf 123159530176596) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 12685107379) (lf 16980353243) (lf 3227913)) (node (lf 12684894357) (lf 56630151028807) (lf 1892455) (lf 3342661)) (node (lf 127005338427527) (lf 6375989319) (lf 69826572574799) (lf 3375473)) (node (lf 16040583343) (lf 119311307415701) (lf 16712016089) (lf 2031779))))) (node (node (node (node (node (lf 548871) (lf 98967321215016) (lf 548871) (lf 548871)) (lf 62125695688745) (lf 990910679573102740) (lf 8389615675)) (node (node (lf 9731956871) (lf 16644735060) (lf 9731956871) (lf 9731956871)) (lf 16845889723) (lf 15101305037) (lf 3293461)) (node (lf 990895282853200020) (lf 56630687883271) (lf 13208364209916567371846) (lf 3408201)) (node (lf 26940786663433) (lf 100949364644900102929432590) (lf 110620845065368920025317422) (lf 3506545))) (node (node (node (lf 4630585349) (lf 12080185396) (lf 4630585349) (lf 4630585349)) (lf 132503030833297) (lf 9076770979996205891734) (lf 141304224653533)) (node (node (lf 10403094675) (lf 138553498501216) (lf 10403094675) (lf 10403094675)) (lf 12685058221) (lf 12913288357932669026382) (lf 3408169)) (node (lf 999903581216882830) (lf 57729259970569) (lf 62129454243881) (lf 3424597)) (node (lf 483375) (lf 53331750412305) (lf 13577312605488510992464) (lf 3359103))) (node (node (node (lf 2617319431) (lf 14362894422) (lf 2617319431) (lf 2617319431)) (lf 33538661720085) (lf 14967087323) (lf 141304224686305)) (node (node (lf 12147925139) (lf 16644964464) (lf 12147925139) (lf 12147925139)) (lf 4094042145) (lf 123710025179345) (lf 3375413)) (node (lf 1859747) (lf 1679555) (lf 909419) (lf 3277151)) (node (lf 7315234853) (lf 132506252353681) (lf 1007715) (lf 126453501706256))) (node (node (node (lf 2751537157) (lf 14227767368) (lf 2751537157) (lf 2751537157)) (lf 20804255782) (lf 68725718556749) (lf 3350935)) (node (lf 155035032051730) (lf 46734412161093) (lf 1892579) (lf 3375425)) (node (lf 56628003282983) (lf 14027432077) (lf 16175177901) (lf 3506535)) (node (lf 4228243471) (lf 8043744303020015894674) (lf 1728691) (lf 14362001443)))) (node (node (node (node (lf 1204357) (lf 116559507521576) (lf 1204357) (lf 1204357)) (lf 3288702993) (lf 188022797295698) (lf 16980598971)) (node (node (lf 113811198713999) (lf 126458199326806) (lf 113811198713999) (lf 113811198713999)) (lf 1548349) (lf 16980353237) (lf 3473689)) (node (lf 10805797015) (lf 118211393151111) (lf 13208364209366475784230) (lf 3539273)) (node (lf 10920940892388331929608) (lf 14027448463) (lf 132507192058031) (lf 3506547))) (node (node (node (lf 78582687194285503361908741) (lf 126455917625396) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1466419) (lf 136903762043093) (lf 1153060609606910172)) (node (node (lf 12013756563) (lf 131956831289446) (lf 12013756563) (lf 12013756563)) (lf 1135011022429913260) (lf 123710025162959) (lf 3522857)) (node (lf 6509830161) (lf 99135754491495030974873608) (lf 13282160193960348811304) (lf 3359063)) (node (lf 1925293) (lf 53331750395921) (lf 13577312605488242360368) (lf 3473791))) (node (node (node (lf 11208302727) (lf 15436636262) (lf 11208302727) (lf 11208302727)) (lf 1387141674136010772) (lf 16846151899) (lf 141304157569248)) (node (node (lf 14295408773) (lf 2031742) (lf 14295408773) (lf 14295408773)) (lf 175926021586976) (lf 123709890961569) (lf 3506485)) (node (lf 10773132750418941878306) (lf 1794255) (lf 1958123) (lf 3375457)) (node (lf 12684992677) (lf 1728595) (lf 811059) (lf 9664708624))) (node (node (node (lf 40134926016521) (lf 876616) (lf 40134926016521) (lf 40134926016521)) (lf 2031796) (lf 12839492372788973043788) (lf 3514795)) (node (lf 1532059) (lf 11953868503918561476612) (lf 15637979301) (lf 3506497)) (node (lf 3154436103) (lf 15906611405) (lf 16980484269) (lf 3244397)) (node (lf 12819243183) (lf 1531274456545771540) (lf 16577781975) (lf 15435874339)))) (node (node (node (node (lf 1335431) (lf 11275165736) (lf 1335431) (lf 1335431)) (lf 62125695639569) (lf 119311441748167) (lf 68726792364093)) (node (node (lf 7674566190327676371080) (lf 16644751446) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4094074925) (lf 53332690034775) (lf 3293467)) (node (lf 14966546583) (lf 1035941177349128326) (lf 9076870068535266394310) (lf 3260747)) (node (lf 11342766217) (lf 16040845519) (lf 1076488969238724782) (lf 3187075))) (node (node (node (lf 13221568645) (lf 16644472884) (lf 13221568645) (lf 13221568645)) (lf 483379) (lf 136354006221012) (lf 1153060608667254972)) (node (node (lf 3556941843) (lf 16107044971) (lf 3556941843) (lf 3556941843)) (lf 516143) (lf 14967038159) (lf 3260715)) (node (lf 15100813457) (lf 647245) (lf 136905372803303) (lf 3490135)) (node (lf 1532067) (lf 62128917192721) (lf 141303419347153) (lf 92368640737296))) (node (node (node (lf 13355901063) (lf 16107044931) (lf 13355901063) (lf 13355901063)) (lf 12685058213) (lf 9224371956933029675162) (lf 3195139)) (node (lf 14429642899) (lf 581699) (lf 9445746397716005191888) (lf 3424567)) (node (lf 99517145063557) (lf 6241787981) (lf 68727060930637) (lf 3490145)) (node (lf 15906218125) (lf 6107619411) (lf 2023651) (lf 12080930868))) (node (node (node (lf 92918464454789) (lf 16912449608) (lf 92918464454789) (lf 92918464454789)) (lf 8254890043) (lf 15101305051) (lf 3383707)) (node (lf 10805797013) (lf 954875284410613892) (lf 127558517031076) (lf 3227973)) (node (lf 96218610196615) (lf 1695823) (lf 69826572574823) (lf 3285391)) (node (lf 11745419407) (lf 121510330785989) (lf 141303956185305) (lf 16107044899)))) (node (node (node (node (lf 873787397950718084) (lf 138549740404776) (lf 873787397950718084) (lf 873787397950718084)) (lf 132503030849705) (lf 118211661586583) (lf 1711436585126035516)) (node (node (lf 7674638256168252833928) (lf 15033262176) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11658900734477227950124) (lf 69825498701903) (lf 3211559)) (node (lf 999887088542466190) (lf 40136939708425) (lf 9076870068535266164902) (lf 3260753)) (node (lf 15637749897) (lf 1712209) (lf 62129856913457) (lf 3416479))) (node (node (node (lf 13221666949) (lf 1597512) (lf 13221666949) (lf 13221666949)) (lf 12550824083) (lf 6376087635) (lf 1720444884831944766)) (node (node (lf 5704425477) (lf 16912449643) (lf 5704425477) (lf 5704425477)) (lf 8523341871) (lf 1585320401457348688) (lf 3178801)) (node (lf 811043) (lf 745551) (lf 16175145129) (lf 3277149)) (node (lf 3288703013) (lf 132505178595473) (lf 9445818464107210014896) (lf 9664266256))) (node (node (node (lf 1140924423) (lf 16912449603) (lf 1140924423) (lf 1140924423)) (lf 4228276263) (lf 68725718605909) (lf 3260675)) (node (lf 18790744084) (lf 1630403) (lf 9445746397715736690848) (lf 3359035)) (node (lf 12148056197) (lf 7315628109) (lf 13429734148749316948012) (lf 3359079)) (node (lf 4228259887) (lf 14295916691) (lf 2056403) (lf 589859))) (node (node (node (lf 9731940485) (lf 126458065109076) (lf 9731940485) (lf 9731940485)) (lf 12685107355) (lf 123709890928845) (lf 3293453)) (node (lf 14832377997) (lf 56630687899719) (lf 61029942616135) (lf 3227975)) (node (lf 783718705347707014) (lf 5302181903) (lf 69826572574767) (lf 3408241)) (node (lf 16040452239) (lf 990910679573217476) (lf 1153058410315186392) (lf 16912449571))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1032469c2ff0819 0x18d246ac3050936 0x1d4a46bc28f091e 0x236e34688d98f2a) (w 0x30423180df0982 0x237e301863e91bb 0xfb2470c3d1081d 0x18fa471c6190b92)) (q (w 0x15c1ce48e58b92 0x7bc0f984b3024a 0x19dc397841291cf 0x23ae07188e98d12) (w 0x92a042c36d0109 0x23be11888ed8182 0x1c14478c7a90e5d 0x23d63d486d291e7))) (q (q (w 0x37c13188f78d12 0x23ee06088f98462 0x1d4447ec79f0f39 0xdb41b4810a91ff) (w 0x184033800a9203 0x176c2f285189207 0x241e2bb863c920b 0x1834484c5630c5d)) (q (w 0x243647886889217 0x18fc487c5cb04c5 0x19bc3d686db1223 0x244e39987370cda) (w 0x245625984ad06a5 0x7a48bc5d1081d 0xffc200803f0192 0x18bc2ef84009233)))) (q (q (q (w 0x247611882629237 0xc5a48fc3d107dd 0x248621184250bde 0x1e6c491c7a90f4d) (w 0x108c2ec8428924b 0x10a647e877e8847 0x20e2493c5a70c32 0x2222494c8350ac6)) (q (w 0x18ba495c8850ac6 0x1ea4391492d8baa 0x1ba2498c72f125f 0x1e6438949338f3e) (w 0x24de3d4874e926b 0x24ee26189398f4e 0x174a49ec93107e1 0x1b2a3c5c6770f16))) (q (q (w 0x1e1439a493f8f2a 0x23d436349418eca 0x25163cf87249287 0x24dc39749478ea2) (w 0x1d5a4a4c40d126f 0x2536377894b8eb2 0x24cc364494f8986 0x19ac364824c92a3)) (q (w 0x25563ca872692a7 0x10344abc5c90c75 0x256e15c863e92b3 0x1a524aec7a90dcd) (w 0x23d437346958f32 0x2586167826112bf 0x78e0f381e304c1 0x226a0f3c2310499))))) (q (q (q (q (w 0x1ea43be49638bda 0x18da4b3c75f12cb 0x1d3c26149698ac6 0x1ae43a5871892d7) (w 0x7a4b6c1a90686 0xe144ac496f8196 0x199c35d437f86fe 0xf6c20043858352)) (q (w 0x2566472840c8d77 0x6ea4b8c2ab0c65 0x123c20049738c1e 0x11ec246835292eb) (w 0x25e63cf86c892ef 0x21763fe885d003d 0x25ee24885690c6d 0x1cac4bec7590d9d))) (q (q (w 0x8c41f8824d12ff 0x260e4a384c49303 0x1e9a4c2c0ed003d 0x260c1f9495d92ba) (w 0x261e3ac872a9307 0x1d7a4c4c97f07e1 0x182431f498b8f52 0x263e2b185bc931b)) (q (w 0x16fa4c8c60d08ad 0x11f41a949938ac6 0x265e2e883f0932b 0x1e9a4ccc6b90351) (w 0x12244b8496592ca 0x111c1b483529337 0xf940798456933b 0x26864ae8906933f)))) (q (q (q (w 0x21a2472c8e5081d 0x257c16649a3861a 0x269e17a801e934b 0xd4c22585e9015a) (w 0x50c200840306d2 0xf427b49a990e2 0x26a4052801f007e 0x24861ed81431242)) (q (w 0x246249fc93f0f41 0x24fc30e497792ee 0x25be069896e9353 0xd4c1b7836909e5) (w 0xd4a4d5c871088e 0x2a42f4844f05e2 0x10041ff803f003e 0x219c1ed89211356))) (q (q (w 0x17ac16f8871062a 0x144c28880590286 0x26ae4a8824a9243 0x26b616682b91135) (w 0x100a4d7c55509e9 0x267420049b185ea 0x113c309499d8806 0x26c24d9c1b50366)) (q (w 0xb7c06b801f01a6 0x23d43cd49b587b6 0xae430e8261136f 0xd9427949b98c06) (w 0x12544ad49bb86c2 0x19dc3698266937b 0xb3c4e0c6e7137f 0x9824e2c2b91387)))))) (q (q (q (q (q (w 0x1b9c16649c78572 0xae44d282609393 0x24ce499879c9397 0x1e5437549cd859a) (w 0x188c20049cf8d52 0x18442f449d18bd2 0x275633987a493a7 0x4924ebc5d10495)) (q (w 0x24d43ba49d98252 0x25da4edc5870686 0xb7c18a89dd87b6 0x9b24efc0590286) (w 0x1cdc4ac49e18302 0x1b6c336866f0f5a 0xae424e82610dae 0x278e0a484f492b3))) (q (q (w 0x1eb44f2c7950e65 0x256c4f4c40d13cf 0x12744ac85cb0ba2 0x27ae098812492b3) (w 0x1d4c4f6c7950e11 0x1b744ea861a93df 0x1b5e3ca86d693ab 0x18fc13089f18f5a)) (q (w 0x27d63c9865a93e7 0x13ca4fbc00b0d6a 0x74c2b949f985ca 0x6ea4fdc4f309ee) (w 0x1e5435442a98552 0xaa24ffc78113fb 0x27d438a42a98546 0x49a4fac3430016)))) (q (q (q (w 0x23fc30e4a0181da 0x186a502c4c51407 0x1b4c1324a078f36 0xbd44fd4a098cee) (w 0x283611882489417 0x1032507c79d0c35 0x15542794a11893a 0x1c943cf87069427)) (q (w 0x258615c8960942b 0x115a50bc0f108ad 0x13d250cc0f108fa 0x183c2f44a1b8ada) (w 0x7c0dd8a1d847e 0x13cc27a82f302aa 0x8c41304a1f8ada 0xa9415681ba9443))) (q (q (w 0x265624889949447 0x7c2b8803f06e9 0x3bc05383530376 0x288c086810901e2) (w 0x18344cf4375932a 0x20c03f8353003e 0xdd6098899506ea 0xb024cfc9390c7d)) (q (w 0x2896092811f050a 0x13d2332c6670cc9 0x26bc30c46678326 0x289e0a1817e935f) (w 0x252c25f4a2980b2 0x27e41f64a2b8f62 0x187430f85c90aaa 0x1e6a4fcc7250f3a))))) (q (q (q (q (w 0x1d6439b4a2d91e2 0xbb2518c6db145f 0x1c4437ac6550dea 0x94c1364a338686) (w 0x2ae05580da946b 0x39a51bc1ed02fd 0x180c4de40a18142 0x26f615c8a2081cf)) (q (w 0x6ea51cc60d0bd1 0x183430783530ae2 0x265451186370c66 0x28ee50986188ae3) (w 0x13da51ec4350bfd 0x29061f68a3f85ca 0x1872521c56d06a5 0x23fc2624a458c06))) (q (q (w 0x29263cd861c948f 0x1302525c94d0599 0x17441f649499292 0x293e16f8314949b) (w 0x1c9c33687a10c31 0xf442064a5187de 0x29564e6861c94a7 0x92c52bc9510599)) (q (w 0x19dc3698a2094b3 0xec42624a5b8f36 0x296c096882714bb 0x26bc3ce866b0ea2) (w 0x280c26049af88c6 0x296e21785fe9407 0xb3a52fc1310139 0x6540bf4a61842a)))) (q (q (q (w 0x24cc30d4a6383da 0x4b414c89ca94cb 0x9ac4158a678462 0x29a60b1814302fe) (w 0x19bc35689e30319 0x14ac1d883330e1a 0x204444a857300e2 0x6ac0f681790b86)) (q (w 0x21a41a2838914d2 0xb7c44d8893062a 0x145402c816305f2 0x278e28886150a26) (w 0x104c534ca3104c9 0x29b624e8a6b8462 0x58c537c2f912b1 0x29ce2ac861a94e3))) (q (q (w 0x278a507c66b141d 0x1d643864a7594e2 0x63c19986ad14ef 0x29e610a852b0762) (w 0x29e44658a370b85 0xc5443c838900e2 0xbe416f8a751042 0x145402c81630286)) (q (w 0x29bc4654a758a22 0x29f62ce861a94f7 0x38c0368a5f0f9d 0xe2436986770d12) (w 0xc5443c8265072a 0x256441d812d0462 0x9ac0ca819714ff 0xbe416f89e314ea))))))) (q (q (q (q (q (q (w 0x20a24f1c05902c6 0x29d60b1826b14ce 0x16fc1b289eb0795 0x7dc0fa81ed0b86) (w 0xf2e0a184b902fe 0x2212349c6730d25 0x58c17c8a790796 0x1c428a851100b2)) (q (w 0x222c4338a75101e 0xc3452d8419083a 0x14442f585ff13c6 0x1d441cf84c48797) (w 0x1e7441a866b0b86 0xae42aa8619135e 0x64c0ca84f5025a 0x14440b1883b0c06))) (q (q (w 0x26be23185130a2a 0x18641f989550f41 0x13d427b855505ca 0x18742e483ee93c7) (w 0x19b433787a10e56 0x23bc365c6cb0d9e 0x30423182990e57 0x26be13589af13d7)) (q (w 0x29d632e865b0015 0x93c2e5814913c5 0x118c14c86cb0496 0x19b439383ee9503) (w 0x187412587a10ba2 0x14445404a838d96 0xf2c542c0c10a26 0xfbc4988a10950f)))) (q (q (q (w 0x17441f74a8987a2 0x2a2e3648725049a 0x2ca541c2991505 0x17a400f861308aa) (w 0x6cc129825b02be 0x5fc1368455836a 0x13d4546c6150286 0x2a3e30186190aaa)) (q (w 0x13dc2aa82e511c5 0x20ec0bf845509ea 0x50c392879d151e 0x170a548c4630c2a) (w 0xdac1968573073e 0x7b427a84f705ca 0x5fc54681ab036a 0x1640a182f905be))) (q (q (w 0x19ac38380710c2a 0x10d420b841d1522 0x2a1c25c83e90bfe 0x145428983cb135e) (w 0xb7c2f580590a22 0x2a4e15c8266951b 0x1b545468a959042 0x105c20e8a910cd6)) (q (w 0x17ac16f85ff086a 0xfa428981630972 0x14441e589af150e 0xa3c30e4a8d80b2) (w 0x4b415c8a60952f 0x204254cc80d10e6 0x4b44ac82b914c2 0x2a6e2e5826494c3))))) (q (q (q (q (w 0xfa454ec4b90869 0x1c9c5268260953f 0x19b436a82e5149b 0xae43d0866b09ee) (w 0x105c5478a9108aa 0x209c0bf8a9f083a 0x2a1c54685ff10f2 0xb7c1e58463135e)) (q (w 0x1640b181430bd6 0x115630a85130a22 0x19dc33686d31499 0xbda4d7c79b0f42) (w 0x17040af8a4d86c2 0x26bc30c855509ea 0x1e6a4d7c3e905ca 0x13cc2aa8619137e))) (q (q (w 0x9b430182b9135e 0x29324d7c46302c6 0xf844e94a4d8082 0x50c51b89ae950f) (w 0x26be25c86150c9e 0x1dea51bc0c11505 0x15542e04a83870a 0x131430c839f151b)) (q (w 0x19b43a887a1151f 0x118c39287270cd6 0x1d3c3cd8a8e8e4f 0x26ba548c463151f) (w 0x1454288805905be 0x29024d7c4550a26 0x19dc36982610ba2 0x6543938a910572)))) (q (q (q (w 0x14440b189af0326 0x118c30185130a2a 0x115430a864f025a 0xd7430c47278972) (w 0x2a4410182ce86bb 0x1db42af49af8dce 0x29061a187110caa 0x1aa2548c0b507e5)) (q (w 0x1aba46cc4c511b2 0x19cc36e46af8ce6 0xcb2550c261153f 0x6ea551c4c513de) (w 0x14ac1994aa582f2 0x2aa60388aa78762 0x1b420f3c0c103cd 0x27dc0d446d18ce6))) (q (q (w 0x2aae2aa861893ef 0x17a430981b302fd 0xbdc1f1823d0692 0x13cc27a8041003e) (w 0x2ab602c814305be 0xecc0c4c8d90311 0x1c453c87c90426 0xedc0c448d9825a)) (q (w 0x21cc3df821500d6 0x2ab20c4c12d11b2 0x1040ac82f70696 0x236616f84f309ea) (w 0x1c4556c12d01c5 0x19ac34588791042 0x17a430086190f3a 0x57c00f83e3047a)))))) (q (q (q (q (q (w 0x155402c814305be 0x2a8e1d98aa2955f 0x26409680710f9e 0x15cc2db88791042) (w 0x5fc0d581f703da 0xdac17b80370076 0x9ac55784f705ca 0xbe416f88d90a9a)) (q (w 0x236630a80590286 0x2a0641d80c11501 0x28fa545c0c11515 0x1c9454583f30292) (w 0x4b40724a3f8182 0x172c365824a9517 0x1b2e51b82990182 0x17ac39388d91501))) (q (q (w 0x118c1f485130a22 0xec4195472788aa 0x28de35a81a891b3 0x392540c5cf04c1) (w 0x1c541a14aaf8252 0xa9c15081ba8e2b 0x24ce499861e9563 0x1d543c1c7850f05)) (q (w 0x234432188ca9567 0x50c53185c2956b 0x25c42f0825c956f 0x29e255dc2ab1573) (w 0xf8c50e4a7980e2 0x56c0aa801f0376 0x17a4144810a943b 0xbdc1f0803f0076)))) (q (q (q (w 0x15bc2b681bb06a6 0x13dc31486270c42 0x20840bc8a1d09ea 0x2ad4462887914f2) (w 0x50c2f582f905be 0x144c288805902c6 0x18a61f488d1061a 0x23140a181790ae1)) (q (w 0x158c53c88ca943b 0x2af60b182f909ea 0x2afe364879f0d15 0x2adc2b18a4d09e5) (w 0x208455e8a791196 0x23443148879143a 0x1640b182f905be 0xfa428985150a22))) (q (q (w 0x73c0b04629861a 0xbdc1b4863704ae 0x28d250ec4f30082 0x50c50e4a358326) (w 0x17a250ec19307d2 0x15b41a9860d146a 0x105c16f8a1d0a9a 0x144c28885eb0bfe)) (q (w 0x4c404f4a1d861a 0x21cc10a89c4949b 0x1e404c4abd901a 0x13cc020836106da) (w 0x271410987c91583 0xbe40968abd14f2 0x86456087b6957b 0x7b455e881b138a))))) (q (q (q (q (w 0x18341a9817f03ee 0x17ac16f85e90aa6 0x144c28880590286 0x28d43938629061a) (w 0x28743218193025a 0x1042794abd82c6 0xb7c55e83e3003e 0x144c28880590286)) (q (w 0x17a41f08a42957b 0x28d455e854d0c42 0xc3428985eb05be 0x1b5c4e34a1d943a) (w 0x1e251aca990dd6 0x3041264a43806a 0x18cc2fd84249533 0x13142618459092a))) (q (q (w 0x23ea55ec5e70bc2 0x2b0e0968ac18572 0x1a3c385c7850e15 0x2be0578240958b) (w 0x115c2f482890375 0xd4c31386210ade 0x39250fca1f09ea 0x153450f4ac7958a)) (q (w 0xd4a50fc2df09ea 0x2b044198ac99436 0x287c1f082df025a 0x144c28880590286) (w 0x256a50fc179061a 0x1b4c3d389c70b96 0x1d3c566c6771597 0xd4a567c12d0986)))) (q (q (q (w 0x13d450d854d096a 0x144c16f826b143e 0x17ac2888a1d061a 0x272a50fc7270c52) (w 0x20cc3188231051e 0x4b42b8854d0aa6 0xb7c0bc8a1f04d6 0x18a418681630286)) (q (w 0x8bc4b04a1f8e4e 0x3dc3db825d0432 0x3de09281270262 0x1edc098807f0219) (w 0x271400f8219019a 0x201c15580f701ae 0xb7c0968a791582 0x3de16f899505f2))) (q (q (w 0xb3a4e2c56f0c69 0xf845644ad18dd6 0x2b3c24a80f695a7 0x20640bf81f703ea) (w 0x58c0a182f914f2 0x18a41d8830d00b2 0x3de50f8a1d0e4e 0x2b56038806d0f6d)) (q (w 0x2a9e0388ac7154d 0x2b5e07288db0989 0x8bc2f4860d1591 0x28d64388599146a) (w 0x28d2564c56f09e9 0xb7c56981630bd6 0x21c450e830d0a26 0x14443938629143e)))))))) (q (q (q (q (q (q (q (w 0x1e7c51f40f781ee 0x2af4339875a946b 0x272c4e3828f0dba 0xd4c30685e9045e) (w 0x27642df85690ce7 0x5fc0fb81f503da 0x2adc1cf81630286 0x107420b88710c86)) (q (w 0x21cc32185ff0832 0x144402c85eb05be 0x1b7618685130a2a 0x265605a89951575) (w 0x265407289bf0d11 0x1c4136812d0572 0xb7c2fd89931036 0x6d4186851502c6))) (q (q (w 0x1640a1817f03da 0x287450f80f70dba 0x265628887270c52 0x38a4dfc5cb0c7d) (w 0x1c450ec26711ee 0x206c09682b9147f 0x17ac4ca85ff0c86 0x18a436e851102c6)) (q (w 0x3de50f80f70e4e 0x1b7615c816304cd 0xfb24cac9450d15 0x9ac0bf4a1f88c2) (w 0x1b7636986dc956f 0x2af632a86530015 0x207c569c07101c5 0x4b443b826b15b3)))) (q (q (q (w 0x2b6c47d883895b7 0x19dc34482b9025a 0x1c9c07b86290dba 0x207c038887681ef) (w 0x1a24556462984d6 0x18a4208872f0cee 0x3dc44c83d105f2 0x1c9e47886c68c53)) (q (w 0x1a3c355c7850d55 0x2c37a865295b7 0x1bd648684108ca7 0x4b456ec3d101be) (w 0x1cc256fc0c105f2 0x2b7420884bb146a 0x14440b182f914d6 0x3dc44c83d10a26))) (q (q (w 0x18a631488390182 0x8c451aca690821 0x37a571c3d115c3 0x2b9e1f78ae5932a) (w 0x99417285cb1475 0x1c8c3cd86db07da 0x1cbc39b86770cde 0x14440b183d10822)) (q (w 0x19be17c84630a26 0x28ee09c813d1531 0xae44e388f5135d 0x26be25c889b0c9e) (w 0x4b423185d115cd 0x26be09689ae95d3 0x2ba44d786031135 0x19bc28a851102c6))))) (q (q (q (q (w 0x26be07b862908aa 0xfb255bc143156d 0xd0c50983d305ca 0x284e448884506b2) (w 0xe0c5098a9b0c31 0x1d4c02684c1098a 0x19dc33686750da6 0x2c07186890d1a)) (q (w 0x198c32d87191206 0x6a435a86b90cba 0x1e744fc829b0526 0x1f9c42284630e4a) (w 0x38a026c12d1122 0x1ad432e865b1206 0x26b414d82930352 0x134335868b0dd2))) (q (q (w 0x76c0bc8811025a 0x26bc05c80bf156e 0x1f9c4488a851056 0x58c17c866f108a) (w 0x3dc289851100b2 0x2ac083404d8c52 0x208453c88788157 0x18a607883528707)) (q (w 0x1bac32dc7950d19 0x226a331c0df0cbb 0x19b60968adf1582 0x19be41589591075) (w 0x38a33ac16305f2 0x29bc43c468d80ba 0x2ad453c88208d6b 0xbe41358a6f0d6a)))) (q (q (q (w 0x19b433a861502c6 0x298235ac0f7009a 0x225413582b91382 0x19b433a86b51136) (w 0x1340b182f90c86 0x50c531404d81ee 0x19d61e88a108cdb 0x28f235ac5cb0c75)) (q (w 0x17ac1f480f7009a 0x2252026c5110972 0x268c2e1881114f2 0x3de17c8389061a) (w 0x16fc2b4839f0ce5 0x203c53c88850b86 0x107420b88671116 0xb7c07b8a4f14b6))) (q (q (w 0x145402c816305f2 0x17ac2ff804d0a26 0xe0a339c12d0a22 0xe0e0b182f914e2) (w 0xc541c485c314f6 0x7b40bc86730812 0x1640b182df036a 0x15c2339c5110a2a)) (q (w 0x2afc12646b99106 0x2f403480e48e4b 0x50c339817e9207 0x72c56449a380b2) (w 0x170c1c48314935b 0xb7c53f49af85be 0x6540cb840905f2 0x1640b189a304d6)))))) (q (q (q (q (q (w 0x10d418685709347 0x50c25c82df1106 0x17ac02685ff0ce6 0x297c3e145718a22) (w 0x8c444d89610432 0x20ac09683950712 0x58c2b8842f149e 0x9ac2ff89a300b2)) (q (w 0x14442f58197032a 0x27064d788948ae3 0x27041868a5b0d71 0x50c16f81950ae2) (w 0x17ac026851500b2 0x28a44d186730a22 0x8c413245718ce6 0x1ae649585be8ce7))) (q (q (w 0x11bc1ba83550791 0x195424a84990e7a 0x1d3c3588acf098a 0x19dc0d487c10762) (w 0xa4410c820b1242 0x258418686d3052e 0x5e443d82611396 0x9b44ac82b90462)) (q (w 0x50c25c82f905be 0x1f8c30a805902c6 0x221444588831102 0x15c42fd812d0c86) (w 0x219a1bac04d1052 0x9ac407865594f2 0x22140b182f906ea 0xdd602685710c86)))) (q (q (q (w 0x1a24098868d0139 0x80c10c86770f86 0x8c451089610da6 0x4b41ca83890572) (w 0xb7c18a882b112a 0x1a3624e805902c6 0x248605a84590801 0x1a243a780df098a)) (q (w 0x9040dc83529257 0xda405684791347 0x270620189d10802 0x122c23c89a30bd1) (w 0x7c01f83ff0c46 0xf6c21289c1014a 0x17ac16f830d085e 0x188e28980590286))) (q (q (w 0x1a3624a86430d1a 0x130a4d1c90d01c5 0xec456749c18b42 0xf6c4e8c869112a) (w 0x50c16f848f1232 0x1a34321805902c6 0xdd40b182f912b2 0x25644e849198ae2)) (q (w 0x1a3448c842f05f2 0xdd42b8864302c6 0x246621789de8d1b 0x29ac44d89d1861a) (w 0x277e462816305f2 0x4c451180ab1449 0xe5441087cf02f2 0x21e418a8a7900da))))) (q (q (q (q (w 0x37c07180b5091e 0x99436986770d12 0x8c44ef84950c46 0x58c0a182f905be) (w 0x20ec55a837500b2 0x1854346812d118a 0x11e41a940ab8ae2 0xf6c201840106d2)) (q (w 0x188e16f8315085e 0x100420383df134d 0x50c02c896f091e 0xdd405585fb05be) (w 0x174413240ab8ae2 0x20822b8c41106eb 0x1a3617c881112b2 0x50c16f830d13b9))) (q (q (w 0x17ec346881900b2 0x9ac0b1881f08aa 0x2ac309468d8156 0x16416f8315069e) (w 0x277e17a84f6934f 0x7a1c1c3831191 0x17a41ef89f993be 0x17ac1288257134e)) (q (w 0x6cc0a185130a22 0x269e02c81b505be 0x10424fcc23d13f1 0x1cbc2b84a138ba2) (w 0x10bc4ee4a5f8da6 0x50c16f89a7061a 0x10924d3c1b500b2 0x10bc1ed899d136a)))) (q (q (q (w 0x1644b785eb061a 0x26760da82df0286 0xf2c07b89af0705 0x145428881630bf6) (w 0xb7c18a80ab009a 0x10400f40f780b2 0x101c2f383df04ba 0x16407b896f0802)) (q (w 0x7b413582df0286 0x27e21c1c99d134e 0x3fc04c43cb84a6 0x13c42e08189013a) (w 0x57c00f83df0806 0xf2c12e81491486 0xbe41c1845901ee 0x144c28a851102c6))) (q (q (w 0x1a34135814312de 0xe244d381ed03ee 0x16416f899d062a 0x3fe32e80e281ef) (w 0x3dc0bf418985a2 0x3de02c814304d6 0xe0e30182b914a9 0x161a1e5c2f90ca9)) (q (w 0x1e9c565863d093e 0x19643ba8a8f0cee 0xa6c14981a90d66 0x222c30182b90706) (w 0x58c27e83cb110a 0x22043f185150a22 0x4b4055804d1112 0x41c04186288797))))))) (q (q (q (q (q (q (w 0x84c3e08131021a 0xb3416780b5051e 0x19dc34486e701ca 0xc3443380710dba) (w 0x222c4ac82b910f6 0x1164096816305f2 0x5fc0ed81ed0796 0x220c135880f0286)) (q (w 0x3dc02682df00b2 0x58c533888a81ef 0x2ac44480f71052 0x23044bb404d809a) (w 0x58c0a182df14ce 0xc341ed842f00b2 0x22621e5c04d0156 0x164527465594da))) (q (q (w 0x1a3607681068cb3 0x2ac1e58a670ca9 0x26a1e5c2f902c6 0x172c30e46dd8102) (w 0x19ac364879d0496 0x196648c86588cd7 0x6d42a6866702fd 0x144402c81430cb2)) (q (w 0x80c54646678a26 0x1b9c3cd82d10c36 0x2b842e48a5f0cee 0xe24186889b0c9e) (w 0x58c25c82f90cce 0x13405585150a22 0x199e14c812d0796 0x1e76348897d0495)))) (q (q (q (w 0x2ac46089d10099 0xec42fd892a9233 0xf3c52f867710ee 0x2ad448c889915c2) (w 0x58c17c812d0cce 0xf2e1e5804d0156 0x434083807f1309 0x130a333c3fd07f6)) (q (w 0x38a33bc413126e 0xbd42034919958a 0x58c1e5866e9257 0x19be18680f705f2) (w 0x20e40b1865511a1 0xbe4186866f08aa 0xc52055c0f70156 0x196222ac2df14b6))) (q (q (w 0x115407b83cb1066 0x164288804d0156 0x20c1e4404d8bd6 0x1312055c095013a) (w 0xec433b40f7929a 0x11563d487048797 0x1b4c32ac7a90d49 0x1b4e1ef89748cdf)) (q (w 0x47a4a6c0f1020d 0x295c1244959814e 0x161c09f8a8292df 0x9141bd81e90ba6) (w 0x15140e4859b052a 0x187425f863b11be 0x1d3c3d6878f0c32 0x1ea43ca87590f36))))) (q (q (q (q (w 0x2a2439787330e6e 0x118c30183d10cea 0xa2c14485e8848b 0x91624e82448517) (w 0x1d641d987570989 0xd0c49a87448b37 0xaba254c4a90e5f 0x84c168427f84fe)) (q (w 0x1d5e51884108e67 0x25942d4426984d2 0x25de4a1824a926b 0x222a4bec5eb0bfd) (w 0x10c4219889b15c6 0x267617c897d130b 0x1a9410a852b031d 0x297c2e187a91196))) (q (q (w 0x10c444d83150712 0x20842ff81ed00e2 0x267441d826b02fe 0x21e416f82f90286) (w 0x1340b180591152 0xc562f585110a2a 0x49409083950c51 0x9b21cac2df122a)) (q (w 0x2b8444d45158486 0x1964200830d079e 0x23bc05a888b0906 0x231417c81630496) (w 0x22a432288d10532 0x18a61188315009a 0x1b243cf86d504c9 0x8c40b186290cb3)))) (q (q (q (w 0x22a417c8163130a 0xdac27a4629809a 0x27ea48ac4f70d93 0xb943e7809b0106) (w 0xcc4094812b073e 0x1bac38682d10666 0x1aa435687950eb2 0x8544628071031e)) (q (w 0xbe443c852b1196 0x15542d449859196 0xb941d184f30b16 0x1e0438683310666) (w 0x1aa435687950eb2 0x21e4038852b031e 0x6a435987990eea 0x8544c282930536))) (q (q (w 0x5fc41081db03ee 0x50c0b1866d04d6 0x144c02c82f909fa 0x191446888031186) (w 0x20ec18a86491196 0x144402688a90c52 0xc564ff818e82ff 0x100a288c66305a1)) (q (w 0x4a4166451387b6 0x63c56d80e48b17 0x10d2314c0710a56 0x1c40c746a9861a) (w 0x141a4c2c52b0e1b 0x269e208899d8b9a 0x18ea4d7c08b0139 0x1e543d649b58aee)))))) (q (q (q (q (q (w 0x14cc273851c93a3 0x285419a49dd8bd6 0x27fe257842093f3 0x290e1f084ab0841) (w 0x2956470893107dd 0x295e28689410821 0x43252fc3930b29 0x160c4b64a6183a2)) (q (w 0x17342854a638b02 0x29ae479833094cf 0x16a4536c7950f01 0x1df42d74a6f8ec6) (w 0x29be537850894e3 0xbfc48f89310821 0x1d9c285493187a2 0x1cde39b85cf0eb2))) (q (q (w 0x9a253cc5c70a0d 0x1d8a39bc4110e6e 0x24bc3d349d193a2 0x1d963c287648f4f) (w 0x137a497c4b109bd 0x138253dc3bb095e 0x11dc26d4a7f890e 0x19543af4a838956)) (q (w 0x13be27784028cab 0x16c4384ca6d0e11 0x29b603783b5066a 0x18ca533ca670821) (w 0x3bc1464a858912 0x2a3607781069513 0x18c2547c55509f1 0x15dc43f4a9b8ac6)))) (q (q (q (w 0xf444474ab7910a 0xbfc4394ac190fe 0x14428e4acb912a 0x1996332800a95bf) (w 0x139c29885ef0a39 0x232c10b87ce95c7 0x2bae4ae864095d3 0x15dc2d787090665)) (q (w 0x15dc2d44709876a 0x1bc637986f095db 0xe7201cc0390219 0xbfc52b4aef811a) (w 0x11541984a578aee 0x274432044558ebe 0x1d8e3ca87628ebf 0x145a3cac4810801))) (q (q (w 0xf4452a4af189ce 0x2bce479833294ab 0x28ca57ac6030c79 0xec0424af78aae) (w 0x9060a28240810b 0x165a309c5530c25 0xb7c18b45978a9e 0xf9e17083e6862f)) (q (w 0xc6217bc2dd05ed 0x153c2ca431985be 0x15ce2a685728b2b 0x296a0b0c14102c1) (w 0xa240574a5b8bda 0x297e2a78a5e815f 0x157a2b0c5450ac1 0x4ec0ba455f8a8a))))) (q (q (q (q (w 0xbbe16a82ee82eb 0xc2a176c2d505d9 0xb5c184430b85ae 0x16262a385888613) (w 0x13922c3c5470b0d 0x4e40a844e58a92 0x54e09c815282a3 0xe520a7c139029d)) (q (w 0x128c1bf43958266 0x29b610b8a6c86ff 0x295a57bc54515ed 0x151c5314a578a4a) (w 0x7c60f888e694c7 0x1c22333c2dd0ccd 0x198400547098a4a 0x195e32b800a8cc3))) (q (q (w 0xba005c65f0015 0x19c4017465f8cd2 0x28e34080a2805f 0x6a2334c6b10351) (w 0x1adc0d446718d66 0x7ae35e81ea8353 0x9e2340c6df04f1 0x1c441a142798dc2)) (q (w 0x1ace38983428d63 0xd0a35bc7170685 0x1c6c1a146bd8e32 0xe1e38e83868687) (w 0x1392222c73b0889 0x1e342e944e58eba 0x1b863c885d28dbf 0x28a2e9c78f0ba5)))) (q (q (q (w 0x1ea434040a38f52 0xe1e3d483868d03 0x111213cc79f04f1 0x1e7c36f44458f3e) (w 0x7ae3c281ea8dbf 0xba348c7590d21 0x1e5c334402f8de6 0x1ac63cb86b08cd3)) (q (w 0x19c232bc7990cad 0x1e6435946718f32 0x19f63c9867c8d67 0x1a6a341c7930d05) (w 0x1e4c350469b8f26 0x1bce3c986f68d43 0x1be237bc7930dfd 0x1ddc38f46f98eee))) (q (q (w 0x2e3bb800a8dff 0x1ada0d4c7770351 0x1d2c33f46b78eee 0x1a1e3a586868cff) (w 0x1bea34bc74b0d2d 0x1d2c38046fb8e96 0x1c463a587408e03 0x1982389c74b0e91)) (q (w 0x1d2c35e46618e96 0x1b1637286c48d7b 0x7a1a6c34d003d 0xb7400f42e185c2) (w 0x1b9642a801e85bb 0x7a169c2d3003d 0xb8c00f42df85be 0xd1e1a3801e85c7))))))))) (q (q (q (q (q (q (q (q (w 0x7a1a8c351003d 0x20fc00f47179016 0x1c6e421801e8e33 0x7a38ec861003d) (w 0x216400f471f90ca 0x1d06423801e8e77 0x7a3a4c84f003d 0x209400f474b9096)) (q (w 0x7e3de801e8eb3 0xd4a00ec01d06a5 0x4c1a9475d8fba 0x6600c83528027) (w 0x2ba1a9c7f50eb9 0x1fcc37240af828a 0xb4e3ed82d28dcb 0x1392171c14705c5))) (q (q (w 0x1f4c38b44e5827e 0x1d763f087188e2f 0x1c7238dc7e50e35 0x201438f471d9002) (w 0x1cee3fc873a8e3f 0x1d223a0c7e90e81 0x1fb43a547498fe2 0x1d663eb87588e97)) (q (w 0x29b200fc7b5003d 0xb5457b47778a56 0x199e09886668f0b 0x1e3611a823313ed) (w 0x1e3e127824b029a 0x4c00c801d10b9 0x2a7c1314791917a 0x20ba3cbc7b30f27)))) (q (q (q (w 0x29d23ccc82705fe 0x103c20983d90602 0x20d42bb882e8f3f 0x1ed648988e08f53) (w 0x98a3dec5750c79 0x4b452e47dd845e 0x7bc0fd80948feb 0xf541e989f483f7)) (q (w 0x20961d883349017 0x39441fc99507e5 0x25144cb824a9087 0x7344b9484792f2) (w 0x27da425c6370c66 0x26a0b6c16702da 0x12644c6484f873e 0xe941d6834290ab))) (q (q (w 0x61e0c3826690b3 0xb42430c23713ed 0x151c2d44865842a 0x4e40c548e78a8a) (w 0xf8450c49738276 0x1e224c6c60d096a 0x35c05949978d26 0x31c076823d07c6)) (q (w 0x27de34980e293eb 0x1f7605a87dd04b9 0x286635e87710ac1 0x1302536c49f0685) (w 0x126442a8af79272 0x8e41314af988b6 0x116c24c84c095f7 0x2bfe2e8826295fb))))) (q (q (q (q (w 0x1b8a580c60f0c65 0xb7214fc29f0352 0x2c34246e3810e 0x2c0e0b5850a8017) (w 0x2c1606580d305a5 0x123c583c0d10801 0x2c2e06984009613 0x2c3625b84b50f21)) (q (w 0x1fc04f4b0f884a 0x2c4e2e582609623 0x231400980190e3d 0x21c0408094962b) (w 0x2c661d684c4962f 0x1a220c3c18701c5 0x248c4884b1b9246 0x2c7623184c49223))) (q (q (w 0x15142a5861b117d 0x2c8605a8400963f 0x1872591c54b0c31 0x36442e4b258c0e) (w 0x78431e4b2781ae 0xb541f64b2983be 0x2d40724b2b85b2 0x7745898b28965b)) (q (w 0x7e41544b1383be 0x18f2597c1430a9e 0x7741334b318b0e 0x15145914b3383be) (w 0x2cd60e0861e9647 0x31259bc2931649 0x2fc072400b8016 0x1c40c64b3980ce)))) (q (q (q (w 0x1cfc05c846e9677 0x2cf638a86b714ea 0x18ea59fc3db0809 0xdee24f84c306f6) (w 0xb725a0c2b50599 0xecc19a4b438082 0x2d1e03080e2968b 0x2cd25a4c55f0c31)) (q (w 0x2b6c0c84b358386 0x3442024b4b81ca 0x5045a14b4d87b6 0x2d3e305863c9687) (w 0x2d4604683bf0135 0xefc2c6830d0739 0x161a5a9c4b7011a 0x236c0714b558ef6))) (q (q (w 0x2d061498b4096af 0x2d66102820d1331 0x7400980190e81 0x27bc19a4b5b9126) (w 0x273c0c749ef8986 0xa3c5224b5d859e 0x1a4c5968b3e96bf 0x130c4f7875b05ca)) (q (w 0x197632e80e493df 0x18d2575caeb059d 0x23d44884b2d8c1e 0x2d8632a818e9223) (w 0x2d8e347870b0669 0x2625b2c16b0319 0x6ea089c09f0226 0x183c28e851703f2)))))) (q (q (q (q (q (w 0x18dc319856b0bba 0x2da603f809a96cf 0x29125b5c97b0f21 0x183c31849cd939a) (w 0x2bde57b88de96db 0xb3a5b7c58f0a3d 0x15ac3184b718cba 0xcc25b9c1bb0552)) (q (w 0x2a7c3b44b7585ca 0x299653282cc96ef 0x2de624f84990d79 0x2dee24f84990e29) (w 0x2c56462801d1629 0x2df61ed842f0801 0x19025bfc7b30c81 0x25ea5c0c9230aea))) (q (q (w 0x38a5c1c6430556 0x2e160c78adb95b6 0xf225c3cb570985 0x118c2604b898712) (w 0x2e361d784c49717 0x2e3e07288db0985 0x1b9c5c8c8f504c5 0x156449982d09727)) (q (w 0x28e41a949338536 0x2e5617182df028a 0x289a488c2b91221 0x2e5e28e851703f2) (w 0xb3a568c65b15a1 0x2e6615c89110dce 0x251e260894707dd 0x268630189a1059d)))) (q (q (q (w 0xb825cdc44b0c25 0x24e431d4b9d87c6 0x180c31d4b9f8982 0x2e8e041810c9743) (w 0x2e96110808b0135 0x9725d3c0870129 0x19bc0c64ba9847a 0x2eb62ec84009757)) (q (w 0xc2a5d7c38d0b29 0x1b45a24bb18e06 0x2ece068825c968b 0x21025dac32101c5) (w 0x1a840ba4bb79656 0x18c1854bb9946e 0xbe41964bbb8656 0x2eee5dd8334977b))) (q (q (w 0x2efe15b817104c1 0x19845e0c17304c9 0xcac41e4bc39332 0xb425e2c2d705aa) (w 0x5fc28c420f841e 0xa6430d4bc78a2e 0x2f2e14386129793 0x249a5e6c3b1097d)) (q (w 0x1eaa493c5770c06 0xf9c2f44bcf8dbe 0x2f4e240840697a3 0x2f5651787b10c79) (w 0x2b7a384c2ff0e11 0x1724207404f809e 0x130449b840e95bf 0x2f5e2bc86bc926f))))) (q (q (q (q (w 0xc5a5ecc2e5151d 0x109c5edc4250722 0x141a5eec5ed07c6 0x19025efc57905fa) (w 0x2acc2624be18aee 0x139c0274be38b5e 0x291e523861e97cb 0x2f9e2b3815d09e9)) (q (w 0x10125f4c5631035 0x15d4578440589e2 0x145c026851897d7 0x2fbe27384f497db) (w 0x2fc629984e709e5 0x109a5f9c2f913b9 0x31c38b4bf587b6 0x34c065871697ef))) (q (q (w 0x2fee4e8850897f3 0x13025fec2030b51 0x139c5f6499f933e 0x1c525ffc5eb0a66) (w 0xdfc1c34c018f3e 0x248c478857d05f6 0xe1e4a0850686ff 0x169a4a0c9410a15)) (q (w 0x1b43844c0392ca 0x1aee21686ba8e13 0x269e478898b134d 0x18da602c7050665) (w 0x23c42084c078902 0x295e1e88a569813 0x24da5fbc0cd17ed 0x302e22e849707ae)))) (q (q (q (w 0x155c52e88ff0c3d 0x2cd416848ff88ca 0x2182606c29b166b 0x99c1318afb02e2) (w 0x10f421f83ee90c3 0x303e03687ba887f 0xb5c1cf83c7065a 0x303c0714c1185aa)) (q (w 0x20f2607c129026e 0x139c2f44c119822 0x3056118824a9827 0x100260bc2b910c5) (w 0x37a60cc3ff007e 0x118c595483f907e 0x306e09680de9657 0x9ac07180711011))) (q (q (w 0x10cc5828400983b 0x13741cf832c983f 0x3074404812900e2 0xb5416b826b0bf6) (w 0x302660486e69843 0x308e24e82b91225 0xb5c16c841110c6 0x21345818808984b)) (q (w 0xec442b85370a86 0xb5416b85230656 0x309e3b2870b05b6 0x1e6c1658a7d0c79) (w 0x1b7c3c586e90f56 0xb6c16c82310532 0x2ffa53ec2b90c06 0x30ae3208c298aea))))))) (q (q (q (q (q (q (w 0x10424aac95507d9 0x92a616c2d905ae 0x10444224c2f92fe 0x29c06782d29863) (w 0x30d609a84d89867 0x30de32383c709b9 0xae44e4c78b1391 0x136409488630c06)) (q (w 0xa6411882db05b2 0x30ee0af825c9873 0x30f6108829705a1 0x8c414c878b1491) (w 0xb4a524c2db05b2 0x4c1694c3f81da 0x310e1dd8c41803a 0x492622c4831081))) (q (q (w 0x74c0b04c47871e 0xb6c16b8b029893 0x310e1e08c429897 0x244a3c9c7930e71) (w 0xb6416b8a11093a 0x2e461188b90989b 0x2c1460d88230d12 0xf6c17a8403016a)) (q (w 0xb4c6268845085e 0x2f4a582c8630572 0xb4c2198c3305ea 0x31345828848989b) (w 0x30ee0668c3a960b 0x6140a84c4d8556 0x1a6c06081e71086 0x182c14b8b13146e)))) (q (q (q (w 0x1e2c16682cf1442 0x1bc454f86d11246 0xb641f6872d0e46 0xb5400188510fb2) (w 0x313e11882b905b6 0x218c6268823025a 0xb64300878a98a3 0x17e40d04c5385b6)) (q (w 0x58c0c282031012 0x218c15c89bd059e 0x1741478c530c66 0x1a4c36880e511de) (w 0x1c8c0a486f1153e 0x3041f889810e5a 0x8c416a82d9025a 0x11646268823030b))) (q (q (w 0x2c1442082d318a2 0xd94009498190b6 0x23ba628c4e10966 0xb5416c80c11312) (w 0x262614782ab1046 0x972628cc5109b5 0xfc441180b50072 0x2a7c4a282630462)) (q (w 0x211461687390e62 0xae40998c510862 0x214c244863710c6 0x262432282d505b2) (w 0x2c1442089811092 0xe6169885b01e2 0x2a8a4c0c6451335 0x262616a82d700da))))) (q (q (q (q (w 0xb3c2628203109d 0x1c3c38586f10eaa 0x215c1108b72909f 0x1f6c1cf83b10136) (w 0x9ac4044aa390a6 0x2a8c1968071160b 0x26243dd808d109e 0x20f409682d505ae)) (q (w 0x3e400988630572 0x25c422c849101f6 0x3ee4c0884910a6 0x189c12985f909e9) (w 0x178414480fb0bca 0x4340878424909f 0x13dc009803b096e 0x94c2fd85f90ada))) (q (q (w 0x17944298c25108a 0x3ec4c08849019a 0x18d42ed85e70512 0x2bc2f082ab109e) (w 0xb4c42d80f10072 0x3ee1de84de8073 0xa262128391084d 0x213e2f6842f0849)) (q (w 0x92a4c4c6451509 0x2022542c78b0d8e 0xaac4114aa38a82 0x30b439c86d111de) (w 0x10cc3ca4b73851e 0xe6076803898a3 0x314e20083690805 0x26c61698c331361)))) (q (q (q (w 0x58c0a482030341 0xa64570824905a2 0x30744118ae18462 0x1cd461380711012) (w 0x38c02e86d10de2 0xb6420887390d26 0x211441e812d05ae 0xe442f89b107b6)) (q (w 0x21324d8c84910b6 0x1bc45704c3393ba 0x1a4c071805d0da2 0xb5c16c84110e72) (w 0x1c44048c1d1046 0x1a4c613812d01c6 0x20f420887390e6a 0xb5c4d8842f108a))) (q (q (w 0xe4424885f05b2 0x312a4d8c0ed10b6 0x31565828ae18a52 0xb3262bc12d1839) (w 0x316e14c8c599726 0x208c61f828f1875 0x1e2c30e822f0462 0x217c16d82d90c06)) (q (w 0x218c4c387a30e46 0x217c4248b2b08c6 0x26c601c89b11082 0x256a61dc8531885) (w 0x30ec61c4c3f8c06 0x29f4524885708b2 0x149441e4a498c06 0x180c5e78c3e9873)))))) (q (q (q (q (q (w 0xb6c16c849510c6 0x27442834bcf8462 0xb6c16b8577120e 0x317611886de9887) (w 0x317e3b287af187d 0x20241358bcf1045 0x125462f8c4b18c3 0x208c06e8c1c98c7)) (q (w 0x1c2c1f882310662 0x1cd434989450dbe 0x20f420687390e62 0x10c421988451082) (w 0xb6c16a82d905ae 0x17ac29b85ff0c06 0x192424a8c63109a 0x116460784dc98c7))) (q (q (w 0x1cc43498945176e 0x10cc42284110e72 0x319616c82d70862 0x319e625807108a9) (w 0x31a62f585370bfd 0x192426f80f909ad 0x3e4632883c81f3 0x318e3248c3b18c6)) (q (w 0x8c422c8c211045 0x251436f870b176e 0x1ce439887350d26 0x10cc422883d0822) (w 0xb6c16c82d70862 0x25f2632c85f0c06 0x11644f14c6b8a66 0x277c3ee810d1082)))) (q (q (q (w 0xb4c0af80cd00fe 0x4a409587bb01da 0x2a7c16582cf051e 0x31b615c86030de2) (w 0x494252840901b5 0x4a433880ed0e8a 0xb2c167829b0526 0xd0442887d9067a)) (q (w 0x26c425c803910be 0x27f44c2883c98df 0x7dc0fa8c6f0dd6 0x15fc28c8163144e) (w 0x1ecc4ad863d0aea 0x31ac2fc84e718da 0x9ac2f58809042a 0x29246218823109a))) (q (q (w 0x318c42b8c650572 0x217c30180f11362 0x2112631c85b0072 0x1eb44f284b1082a) (w 0x217c16c82d7187e 0x30c2637c49518cb 0x31bc6314c318862 0x31b2631c0391362)) (q (w 0x854293884d09ce 0x1ecc135880918db 0x148c5e78c3f1046 0x14ac41e4bcf892a) (w 0x30c2638c80918df 0x1052618c2d905ae 0x211220ac2d905ae 0x17b44224c738962))))) (q (q (q (q (w 0x31d661884150bfe 0x31d451787b1187d 0x12545e788570c92 0x8c42e94bcf8a46) (w 0x174e30182db05b2 0x2edc41e84591841 0x30ec07c4c218866 0x31d4636885698eb)) (q (w 0x148c13588091842 0x251439c8693179e 0x208c39a870b0e62 0x215a636ca2f0ba6) (w 0x9ac63a880918de 0x318c6368c31179e 0x26c4078803910be 0x29244114c6f90b6))) (q (q (w 0x2f3c6368c3118de 0x217c42d80f118c6 0x24f201cc9b10072 0x21144208c2d0182) (w 0xb5416c84310866 0x26c6299884c927b 0x218a524c54104d9 0x15c21240398072)) (q (w 0xeec00c4bcf8842 0x3e642980f90782 0x1c144c58c4b1361 0xb5c41e80710662) (w 0x26c6551852305aa 0x236616a82d711b1 0x30c606c830f0845 0x208c625c0c107e1)))) (q (q (q (w 0x318e16a82d904d6 0x313a636c761128a 0x21240c2812d08b2 0x9ac2188823189f) (w 0x313a637c5ed0bfe 0x141a627cc6f0c8a 0x15dc41e852518da 0xb5c637864310ae)) (q (w 0x149442b4c6d85b6 0x31b6636886298df 0x17b41ed842f179d 0x14a422a8ae098eb) (w 0x31b4404883d00e2 0x31d442082d505ae 0x31de14c88ee98db 0x1cb4368826b1046))) (q (q (w 0x1c8c4c58ae11012 0x212441e8c799656 0x1b4463b4c7b8862 0xb6406083f10e5a) (w 0x149c6214c7d85aa 0x20f44c58ae098ff 0x21242318bb70e46 0xae463f885701f2)) (q (w 0xf8463a88410c06 0x202443185ed179e 0x31ec63e882304d6 0x31d44208c6d10be) (w 0x317c570883c81f3 0x208a62fc49510c6 0x317c6304c6d84d6 0x8a40d04c5f81f2)))))))) (q (q (q (q (q (q (q (w 0x58c3dd885700ba 0x236419881491012 0x79c570850b168a 0x1ca4368898b0e16) (w 0x3041f8872d0e46 0x10bc4248841107a 0xb5416c82d70862 0x1d7c28348d985b6)) (q (w 0x215c43185770572 0xb5c46c85ff0c86 0x215a46cc5ed05b6 0x17b42ff86431872) (w 0x20246278862968b 0x10bc420883d0a52 0x208c24a88d9168a 0x2d1615c8c4291b3))) (q (q (w 0x30e641e85291609 0x9ac4048c671079 0xb5416b88d91872 0xe407c8c5f10be) (w 0xe5c2ca40f99362 0x236628e851702fa 0x147461cc17b18e1 0x17b4321885709ce)) (q (w 0x5ec28e4c438626 0x17b429584e71012 0x25ec17b4c5f8626 0x158c0be84f31446) (w 0x317c42b8ae309ce 0xc4c00688530fb6 0x2b8e621883d14b6 0x2772621c17b13b9)))) (q (q (q (w 0x30e642b8c390626 0x21040dd83db0515 0x208c59584f502ba 0x1eac54f8945137a) (w 0x15d42d9863d0f66 0x212415c860317fe 0x214c3ed864910c6 0x307262fc4e70bda)) (q (w 0x18ec1968823097a 0x1a4c491870b0ba6 0x1cb43918729130e 0x21243018b2b00e2) (w 0x15d4420843110c6 0x317c28b8a5b0bfe 0x5ec404883d09ce 0xb5416b816302fa))) (q (q (w 0x2b8c42f83130bda 0x3642154ae39872 0x10c432485fe9873 0x2b8c4ee4c5f8bda) (w 0x317c46c4ae38626 0x147402a84310846 0x30fa630c5ed0626 0x190c42f8b2b0f4e)) (q (w 0xf6c24a85ff1082 0x1e9e2f684270846 0x217c633c56309e9 0x25140c68b2b0292) (w 0xcc438787070d5e 0x1e9c217884100e2 0x58c16a82d710c6 0x13da3d3c5ed0a3a))))) (q (q (q (q (w 0x52442f8a1b05ee 0x1abc4a2818d1656 0x2104387870700e2 0x31c641e842f178a) (w 0xec463888d90845 0x318442487a710ae 0x1540bd8809107a 0x2b8c273851d02c6)) (q (w 0x26c407c884d0626 0x3e62f68039001a 0x30aa3d3c5d31045 0x26c651787b10572) (w 0xb6416b8a11093a 0x30ae479841095c7 0x14ac0388c718662 0xb6416b826b1012))) (q (q (w 0x31f641e8c7b85aa 0x217c42b8a7d1046 0x2b8c42486450c92 0x4cc26d4ae390c6) (w 0x21145718c6a9903 0x24f44244ae381f2 0x3082122c2d7048a 0x1c2c3d880e781ce)) (q (w 0x1cd45178693128a 0x208c61687390e62 0x211421a84fd048a 0x26c433a42459082) (w 0x210442282d7093a 0x4ac1dc832c8ceb 0x1bfc60e8c7b01ba 0xfc41f6846d0e7e)))) (q (q (q (w 0xcf416b893d1046 0xd0419c82d505b2 0x1cc44a287390d26 0x212461687350e16) (w 0x211442082450cea 0xae41314245907a 0x208c1a0c2310673 0x1ce454f869318ae)) (q (w 0x91421988491422 0x211416c82d7107a 0xb5416c8c4a848b 0x91612288628ceb) (w 0x2d1237fc0f915c6 0x217c42b86030a4a 0x24f6322864910c6 0x208c39a876518a9))) (q (q (w 0x30b439889450cea 0x212441e84331082 0x2b8e63d88569363 0x17fa5a2c25709e9) (w 0x2f4c60ec5d909d6 0x625e9cc511236 0x1384228838b0782 0x23c4616445189b6)) (q (w 0x30861f48bb70e46 0xcaa625c06d01c5 0x30846224c5198de 0x3142610c84908b2) (w 0x303c2708451073e 0x1ce439a86930e16 0xb6442982d70822 0x212449e8c2105aa)))))) (q (q (q (q (q (w 0x1146422884d1362 0x20f24d8ca9f138d 0x1bfc07c803908a2 0x218c24e8c3e8073) (w 0x218c42f8a1113ce 0x114616c82d70c86 0x3e44228c250071 0x3e6187842a8073)) (q (w 0x27237fc5df0c65 0x177c5e741f183e2 0xe442d4a118baa 0x303e00c8c3a8073) (w 0x3102610c3df0801 0x158c5b64c258032 0xeec4298c0e96db 0x30964298c24981f))) (q (q (w 0x13da61dc1d70ae5 0x12cc26c4c4189ce 0xb6461783f0988b 0x12b46124c2f85aa) (w 0x18ba62ac4b318a3 0xd841b283ff0bbe 0x30941ee899098af 0x29f442b4c6f98ae)) (q (w 0x1914324886310be 0x31ee2a085fe94fb 0x2ede22c847f176d 0x2edc641c13309c1) (w 0x31cc20a8731128a 0x31944314415892a 0x105624a84150c8a 0x1f6410882151771)))) (q (q (q (w 0x29ca003c00710a2 0x4cc26c4a738536 0x10545dcc487176f 0x2b84426441590b6) (w 0x16ba632c537107a 0x137a639c219076a 0x321620a8c550266 0x2c12643c1d50ae5)) (q (w 0x217c301885718fe 0x208c63e8856960b 0x216c642864914fa 0x30942258bb698fb) (w 0x139c6308b97061a 0x21342f5853304d6 0x29f441182b9160a 0x315463e88450c92))) (q (q (w 0x216c64288630c8a 0x11dc22b4c7f882a 0x30941f08c7f1913 0x21146308b97061a) (w 0x14cc13584e718fa 0x3154582884d0bd6 0x29f443188230572 0x105464286450c92)) (q (w 0x215a20ac85b0072 0xa3c32482cb042a 0x4cc0838c1709b6 0xe416c83f1016a) (w 0x251438786f110b6 0x10541cf832d0e0e 0x2c1603882d705aa 0xf7460f87a710c5))))) (q (q (q (q (w 0xcb453b8b051082 0x11dc42d82d505ae 0x1e9e20a839f00e2 0xcb2582c3e1179d) (w 0x2c14422841111e6 0xb6416b80710f4e 0x20f420a839f05aa 0x58c290884c8f4f)) (q (w 0x1abc4c5818f15c2 0x1bc197870f0e0a 0x20f43dd852b042e 0xef41c6838910ae) (w 0xb5c3d38c25181e 0x1e9e20a839f05aa 0x63c57081631865 0x1c3c38286af1316))) (q (q (w 0x2c1610b806f065e 0x215c41e87bb0a56 0x309460783bd0712 0x305e1cf82d505ae) (w 0x1e9c2ee85e31911 0x216c20a8c170072 0x17542ec8c888f4f 0x216c60b87a70072)) (q (w 0x2c143dd47a7882a 0xef41c48857107a 0x11d4582cc25181e 0x148c1cf82d505ae) (w 0x2c1260bc6450bfe 0x2c161cf82d505ae 0xf844208b731089 0x183422b8c6f0c66)))) (q (q (q (w 0x148c60b8b05069e 0x191420a80390bfe 0x2c1642d87a710be 0x15dc57089670b55) (w 0x20f43dd852b042e 0x309460783bd10ae 0xe431784570aaa 0x259e42d8645073e)) (q (w 0x85c570806f16c1 0x215c41e87bb0a56 0x11d46128c0f077a 0x218c426816b12ce) (w 0x2c142ea85d90bd6 0x105442d87a710be 0x1e9e2f58c12842f 0x85c4b3c38b18a1))) (q (q (w 0x31ec42d4217882a 0x31b2582c2171012 0x202442d8b0514fa 0x29dc5e24217842e) (w 0x149428387678ece 0x29f62bb82db05ae 0x2c162f5884d10c6 0x85c20a839f107a)) (q (w 0x32246074b6190b6 0x105401c8b6110ae 0x259c10b85d90baa 0x2fc44264039882a) (w 0x1c144c58ae1042f 0x1baa037c06f065e 0xb5c037432f93da 0x2c1463d406f85aa))))))) (q (q (q (q (q (w 0x14ac037496790ae 0xe7c42d89671012 0x215c41e836506c2 0xe41e187bb0782) (w 0x24f410b406f882a 0xd841b2883d00de 0xe642d84150072 0x1a4c42f80e710c5)) (q (w 0x1ec439a870b0e72 0x251433a8823145e 0xb5c16c84110e62 0x10cc4208431108a) (w 0x26b2037c85b0072 0x2db431881bb0bba 0x16f42e281f30552 0x1f6c60885630a7a))) (q (q (w 0x1bc571864510a6 0x251438586751046 0x20f420887310e6a 0x10c421988451082) (w 0xb6416b885b0072 0x21343b38ae08073 0x20f41d885230a66 0x1be55180391092)) (q (w 0x4b433b849d10c5 0x212416b883d0762 0x8542d740e78072 0x21345ff8575042f) (w 0x29dc4c5878715c2 0xb5c2958aa90e0a 0xe4424883d0762 0x11640c2885e882b)))) (q (q (q (w 0x4b461789830532 0x9ac41182310182 0x20f41d884151012 0x39c4228a5b1082) (w 0xe442482d500de 0x616614884c80df 0x92220ac7830b59 0x23cc5e247678532)) (q (w 0x20f41d888d30a4a 0x185432748f385b2 0x1be01c806f0b32 0x20f249eca9f16fd) (w 0x1c4e3496794fa 0x2d3c2d785cb0416 0x1e1c61482b90c7a 0x1c1453b8a9f1246))) (q (q (w 0x259c4268bc50e1e 0xe4424883d0762 0xc34311400790c6 0x306c2108bcf016a) (w 0x1a443d98641092a 0x17b413186db153e 0x188e1ed842f0572 0x21024d6c93b0c81)) (q (w 0x208c1188c4f0c46 0x20245ff857504d6 0x213400385230a56 0x218c41e83b112ce) (w 0x2124429806f10be 0x1e07388450072 0x1be1e28083013d 0x208c118833910c5))))) (q (q (q (q (w 0x30b439c8a9f04d6 0x17ac12285fe81cf 0x39c4048ae1109a 0x30b439a8765184e) (w 0x1c42b840908a2 0x39e01c8849107a 0x174c3008a9b10bd 0x1c8c4c3828f0f16)) (q (w 0x8c40608675185e 0x25a2122c2db05b2 0x118c42f84518556 0x273442f45d388b2) (w 0x2ffa311c28f0556 0x1c8c42689230f7a 0x20f4595860318f2 0xbda33ac0391092))) (q (q (w 0x17742f084f3189a 0x217c2b18b831536 0x4b42e986230cea 0x215c12288230572) (w 0x211452d8841000e 0x218c01c884901ce 0x2d6434380c4848b 0x1a4c5a082cf01ca)) (q (w 0xc42887d90de2 0x61431e40038012 0x20f43b487b315c2 0x190c42f86030572) (w 0xe4424824510c6 0x2cc2004c00710ae 0x262c491877515c2 0xa6c10287230ce2)))) (q (q (q (w 0x2d0416682cf1656 0x90c00486f10006 0xae4096860304da 0x914321885f10c6) (w 0x215c42887d9067a 0x60401c8849000e 0x3192001c83d00e2 0x1c4001852308aa)) (q (w 0x1c42b82d505ae 0xa644e44003907a 0xae409686030462 0x9ac42f88631046) (w 0xb6c16c8a5b0c86 0x39c42280391092 0x215c00188090a86 0x3045454009800e))) (q (q (w 0x2104631872d0d26 0x202401c88490012 0xc4048c6d0006 0x58c4e388628073) (w 0x8c40f381490342 0x1eec114826b1046 0x1b4401c805d00da 0x2104631872d153e)) (w 0xc40485430012 0xe0038857107a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2039875),(5,207993875794582045163639586820),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,657604719426961424),(23,130868728892618215167950853),(38,1121523314164293729),(39,9076843046387410083975),(55,8892253978219376681096),(66,108313439240333),(80,155035032051733),(81,15237379927543069704211),(85,594278926303732231058777817224),(87,12081062043),(123,1445708812874547232),(124,74357129229057803783684231),(125,77379554490087314904318097),(127,21542207496),(137,7674638251220450508936),(167,1315079681447624741),(168,1315075283132653572),(169,1315079681447600132),(176,810742502202318980),(182,17614360195764927671581866039235985412),(186,10847144907794660253702),(191,1121523314164293758),(195,11438242367683734872096),(196,32988570320904),(212,14794766160564486242338),(241,170427658133519),(243,169330495365156),(245,128452426897000134244352014),(248,4564057206446336809721012212007047),(253,7047444454062500708488),(263,1441184869127553041),(267,13577312605488242360361),(288,102266662445202),(308,3210102802481974493222),(316,126035017979635242799349786),(319,1135011022027194523),(324,9076770979996205965462),(325,1108009767241474203),(335,307041168527758110209454997538),(340,9335106447525834768546),(361,80273342496835),(366,887298196832829572),(367,896305396087570564),(368,950348591616016516),(369,124804368744580),(374,1459208065542299652),(375,1459212463857246212),(379,116561924366468),(388,12027736546106405347334),(389,12027736550504854511622),(394,13614165527149926465544),(395,126457663250566),(396,126458200121478),(407,2695489),(412,20804788274),(416,20804788277),(417,15053020595190753755202),(419,923326993851793540),(422,932334193106534532),(424,986377388634980484),(425,119860593524899),(430,14020088513049064480837),(442,20804427814),(445,115465402853049207104331808),(447,1022576860013884418400430186569),(449,572025878327296032),(450,15089914065743839068194),(451,12654961887705280823366),(458,8634089648575770771606),(485,34155733495849772466618400),(499,981902380739747986),(514,8744747599968431546516),(522,15680241429891399680048),(529,999917878962077846),(532,3121521),(543,1531276106215890964),(546,126035018123768025208995866),(552,1153060609002799285),(596,311992929939422362203222278210),(626,224307217981506),(631,8597155632980245651604),(648,32988570320916),(649,972895731307806868),(650,1376309),(687,1639371844329504812),(688,1639378441399271468),(696,1540401502702059558),(697,1135039063399170220),(707,13503521126143398363182),(708,13503584177088541343790),(709,175932665479228),(714,131957436039342),(715,131407076245678),(717,15827743314989084311569),(777,138555311210682),(788,34154847844943360432537620),(809,188188649182078803550041849860),(810,2941225),(811,14499438098204019703812),(812,20737048614),(813,3449113),(814,176473763905544),(815,124521868339641412000743429),(816,14942159955973048942596),(817,21542207508),(818,15089733908562725355524),(819,65592084914381524554621062),(820,14352044302795457003554),(821,15385147558008749203476),(822,11879637126),(823,2548009),(824,14499618255385133416482),(825,20804182054),(827,3579091736498750930976),(830,3252489),(831,3318029),(832,124826092160020613624643610),(833,3252501),(838,990895282853150867),(840,3514649),(841,3547417),(842,3219739),(843,3318043),(845,3252517),(848,3252519),(852,8523404687681584226503),(853,3481897),(855,3547433),(856,14352044320389790793794),(857,14499618272979467206722),(858,1720444884026638387),(859,14794766178158820032578),(860,5192893617573409693003521182269524),(861,1013430876867567764),(862,14942340130748496445506),(866,3350833),(868,1044959372122824868),(869,68725651447861),(872,3547445),(873,1139529467275935891),(875,3449143),(878,7674638263316085088398),(879,1878068121400131634),(880,1945622115810689074),(881,7268746828455278141572),(882,80273342496875),(888,3547457),(889,3252549),(890,154487222845510),(891,3252551),(892,3285317),(893,3318085),(895,1153060607593439420),(896,3318087),(900,38387564200843729929895953),(901,3481929),(902,10920940906132697063462),(904,3318109),(905,3318111),(906,14610298737421724516418),(907,756685010740740136),(908,729663412976517192),(909,954843394345042004),(910,1134987379439861884),(911,80273342496894),(914,1265540635704983572),(915,2810165),(917,4612100396326377136148),(919,12950091770787864870978),(921,1441184868859117585),(923,31435871731117794966093862),(925,1080944183911415920),(928,963850593599782998),(932,1035908187637710950),(933,1008886589873487968),(939,170979897262150),(940,810728206269186100),(942,80273342496840),(943,1616862092597116990),(945,3449191),(946,3481959),(947,1387177408264028196),(955,4169450589554852831249),(961,3481969),(962,309519165997544756919897989124),(965,1860053722890649650),(966,2150098842092411620113824656441348),(967,419245489656327939787882393942537349005318),(968,136354073264332),(969,23018848306),(970,9335065929974743187604),(971,25703202866),(972,1035926876180766772),(974,1265544484197122068),(975,983027757818548728225922826244),(979,1126036811544150194),(980,8855473082259450224692),(986,572008835561726014),(1006,11437828101946676330517),(1018,1585329197751697481),(1029,2150145892881844370974053398265860),(1042,99136086640987943144554504),(1055,414377899525931028),(1057,3394583752916426981384),(1059,15384967400829514850324),(1061,633901773306272447823716139170),(1063,9187478466036428849302),(1066,1720444883154198590),(1068,123314603042287727034376258),(1070,136349240836228),(1072,6287809451552621436583725857030148),(1074,1441214007192395808),(1129,12618036868861838114889),(1130,12618036870511105556559),(1131,1139548160517644349),(1132,609139043437913678975786860679),(1133,2892057),(1134,4612122919273994035232),(1135,1720444885033271358),(1136,188022797295701),(1137,114860497212369227316109380),(1138,14094852773211955454014),(1139,1657386792460812336),(1140,154487692648518),(1141,423386198426517512),(1142,1387155418501259314),(1143,169330495422517),(1144,3383639),(1145,4169428084752600719427),(1146,3383607),(1147,2547993),(1148,34088417493012),(1149,46733405364256),(1150,3416445),(1151,37783101264009320020279328),(1152,923346238124015764),(1153,1261048031395184645),(1154,1071984270166614182),(1155,14093884496544566927422),(1156,1153060609606951132),(1157,1153060609002799323),(1158,2810137),(1159,20804755518),(1160,27717001310),(1161,188574767759422),(1162,127558517104804),(1163,188022797295667),(1164,22079078408),(1165,77380587570808037050065044),(1166,20804255797),(1167,1531274456680013844),(1168,972894631594008597),(1169,3383679),(1170,3137917),(1171,314474553079800153585719410768),(1172,1067452076055724084),(1173,990910679572709509),(1174,1153060609405583580),(1175,9445746394417134698656),(1176,3800443658184346378260),(1177,4612194975766037241888),(1178,14130714927699797540912),(1179,3579091739247999860768),(1180,3137889),(1181,1724931989905735712),(1182,1400689310483333182),(1183,3121461),(1184,12654934865557425012774),(1185,2548021),(1186,3416405),(1187,29319919527918515347783700),(1188,29319919527919614859722784),(1189,3514721),(1190,990912327162527892),(1191,1445708813008764960),(1192,2629941),(1193,1878030185027371028),(1194,1896066026362781764),(1195,1720444884026638419),(1196,8191075027140792705166),(1197,210015244730462),(1198,3137857),(1199,2629943),(1200,571984643688284192),(1201,136905774579798),(1202,3137905),(1204,1153060609002799292),(1205,1855536379099480096),(1206,2150158270771006118241827568320546),(1207,2287666510258040504352),(1208,1153060609606779061),(1209,1333122667527872547),(1210,1139529467276443796),(1211,1400652473018236948),(1212,3416373),(1213,1153060609002676412),(1214,1153058409375654104),(1215,2793781),(1216,1139548161390158005),(1217,29319845709414273399390228),(1218,10920981438529343397926),(1219,3514709),(1220,1139548161390158012),(1221,3383655),(1222,16980336855),(1223,9445872508952140120272),(1224,9335052421375286984858),(1225,9445872508952140120240),(1226,2793753),(1227,3023129),(1228,14905446625006743552034),(1229,1153060609606820021),(1230,13208364209916567248966),(1231,38387896215219308503482400),(1232,38388006967746290587664416),(1233,23018602504),(1234,170978219360288),(1235,15237506058024617959494),(1236,1391681012522254396),(1237,1445688469291941908),(1238,38387453493361538668937248),(1239,7674638264415596716168),(1240,238052790648870),(1241,138555311251631),(1242,14093884496544566927454),(1243,3121463),(1244,4686035995257209241638),(1245,127558517137613),(1246,170432825565222),(1247,1720444882952634419),(1248,106389641590200916993515552),(1249,34088081997856),(1250,1139548159443697837),(1251,170432825540646),(1253,571990141380640800),(1254,4686035995257343541280),(1255,2629929),(1256,3137895),(1257,9076816018191502762162),(1258,1400688211777126460),(1259,1387154318989631508),(1260,999903580948381729),(1261,2271904730338006202848682145497134),(1262,136904701427878),(1263,1044959372659425413),(1264,1474601),(1265,574472488588319747308102787092),(1266,3449175),(1267,3137879),(1268,1724930340168548422),(1269,68725986992181),(1270,3449161),(1271,36558131129543863999969552932295409672),(1272,3137847),(1273,4686022485557972975654),(1274,14429888659),(1275,29058400264),(1276,12581147876616525348872),(1277,76171182126846889913057476),(1278,3449129),(1279,74357239914028594649227462),(1280,999903580948422798),(1281,37783433305411993916112928),(1282,37783433305410893599178784),(1283,1855551774141546556),(1284,27716370470),(1285,623994323983129722168370888837),(1286,169328817643556),(1287,1878069772278399036),(1288,1130525566757953671),(1289,188022327394355),(1290,2793801),(1291,1126021967399051474),(1292,307042076882473917298936135724),(1293,1139538264241840292),(1294,34087410860040),(1295,12544222866021097775172),(1296,170428463489062),(1297,1139539361270186146),(1298,999894785526513806),(1299,95668787273862),(1300,109413085282471),(1301,1724931989905834064),(1302,3121495),(1303,3514711),(1304,2810167),(1305,262470492037476336092465086468),(1306,391858252256002086),(1307,14610298719827390726178),(1308,9335160511064878760114),(1309,169330495365155),(1310,77380440041898041254002900),(1311,328796860410282016),(1312,277331515939624790701357154348),(1313,9076811514592278274246),(1314,1711437685778513980),(1315,37782916796576829731733536),(1316,16712016052),(1317,194067963543584),(1318,936845489248239752),(1319,117661570228358),(1320,37783433354950489835978772),(1321,1540282755446382662),(1322,423388948346871828),(1323,38387564200843730735407142),(1324,2287666510258040471572),(1325,1153058409375523029),(1326,12987016787981905764384),(1327,131957435981998),(1328,8117414164280978440340),(1329,2576140873485644109582156943425570),(1330,4612235516959716245536),(1331,108211478896886720403914790),(1332,23018749990),(1333,12654934849062871531528),(1334,1010197459362789713817104908354),(1335,279807698323500495343442067494),(1336,15200626083974682902576),(1337,1711436586065731629),(1338,14647012050793696116740),(1339,3514697),(1340,13208422760010325221446),(1341,77380144799408473029337248),(1343,9445746394416664912032),(1344,170430946590758),(1345,9445746396066469306528),(1346,36875853429412795251048468),(1347,9076816018191838306482),(1348,1126004373065261234),(1350,990895284665188500),(1351,124257968619629),(1352,1531305793096949828),(1353,20804788262),(1354,170435576922150),(1355,1711471770639220828),(1356,1387155418031472676),(1357,1153060609606951100),(1358,119311374647393),(1359,3547447),(1360,238048428572710),(1362,70730683680981960566825122),(1363,34155733401264832295206932),(1364,12101573072442572193833),(1365,1711498158918287452),(1366,18791276552),(1367,153942432579592),(1368,1053946228801650850),(1369,3023201),(1370,1157562001888608368),(1371,8855473099851636269140),(1372,77380587498732848476881044),(1373,9445872497403442266260),(1374,14351864145614343290884),(1375,2531609),(1376,1035945576267300947),(1377,69825498619957),(1378,2695449),(1379,180871810416648),(1380,1139538264241578148),(1381,1080981565830127687),(1382,227057674731558),(1383,572010485298888742),(1384,154485544845344),(1385,153936527171616),(1386,92368641007625),(1387,3579082725447983857672),(1388,10331311680750745100320),(1389,19931594760),(1390,391859901523296276),(1391,188024743510103),(1394,22884384788),(1395,414377900465455124),(1396,1080943083862237225),(1397,4685968442362444513312),(1398,111225861386506744800010288),(1399,8781650092566125265041),(1400,1108016365787996358),(1401,12654934852911363571720),(1402,1720444885033402430),(1403,38388006895683750760792096),(1404,4685909893919564873760),(1405,20804255763),(1406,12987079838376621940768),(1407,20804427838),(1408,1153060607593251003),(1409,13208337187768711561257),(1411,990910679573217461),(1412,1139529467276443829),(1413,8117540287063797440645),(1414,136354408882380),(1415,74962477587087005037723798),(1416,7674638256168252801157),(1417,1720545490481061935),(1418,119860593524862),(1419,6494033124651959386247),(1420,12987016787981905797152),(1421,3137817),(1422,12987070831176964505632),(1423,208924121587772),(1424,990910679573217301),(1425,208915598762076),(1426,1711436584052031547),(1427,136353871487108),(1428,1720444884831576111),(1430,1139540462862303419),(1431,1139542110049312935),(1433,20804149295),(1434,114859759342597480693211168),(1435,208915598639163),(1436,1261054627659644933),(1437,10920940906132227276836),(1438,168797668150216573936684183447023231483908),(1439,990910129817288852),(1440,1441221708136013856),(1441,108312969494662),(1442,1062977070576410805),(1443,153934379614215),(1444,940944446718709459338985570348),(1445,31433842382078812738453512),(1446,990910129817288885),(1447,1720444884026376251),(1448,8892262985418631422092),(1449,1085494518219399313),(1450,15053047628335000698926),(1451,23689691144),(1452,14905446625006944854050),(1453,981902380337037398),(1454,31434358922440823179313160),(1455,1711471770773463132),(1457,10367538587771379154952),(1458,10920940922624901677064),(1459,348491185552477204878943435650418651660450),(1460,7674638256168252850309),(1461,77380587624862777584763068),(1462,1153060609002537147),(1463,74357830281905342680260774),(1464,279249567323684872),(1466,12101951378659562012680),(1467,2941239),(1468,122408425186410819356295234),(1469,119688342092277903713206338),(1470,1121517267924459668),(1472,1860118046267129918),(1474,3837138962656239288328),(1475,436900846270414856),(1476,1080987069898653895),(1477,12987070831177568526368),(1478,12986944727638081798161),(1479,3579091732647238598664),(1480,27716468789),(1481,21542453298),(1482,5132058759699407531524040141357188),(1483,74357498236005667501834374),(1484,69825296990240),(1485,138555311235258),(1486,968389929234120836),(1487,38387896273767753061204000),(1488,1720444885033402462),(1489,8117490733720645304465),(1490,8892267488468502978700),(1491,6493974569610130817159),(1492,846776246755033235),(1493,11474343210751126437896),(1494,1112510068736827540),(1495,131957436063918),(1496,15053002578593220976646),(1497,959370086871089316),(1498,1261052430784192544),(1499,1013431976714764496),(1500,1013431976446263501),(1501,6653437518339196800118881595760708),(1502,12101960372664677203976),(1503,170431214927919),(1504,170431214927879),(1505,421967749342159459622477478531063248732164),(1507,75264709141079201391853694),(1508,1711436586065690677),(1509,138555311210687),(1510,12987016787982040137801),(1511,9076798002144061571207),(1512,619044376919506660841263349906),(1513,633901773859697305627943149716),(1514,1544804499364626494),(1515,1002765588071216758497387053122),(1516,124255820685381),(1517,609136020532996765652402487430),(1518,75264118746180299598749830),(1519,108203030288100962167545929),(1520,14093884491596093440062),(1521,279807698175895011507852148768),(1522,1108013067185234055),(1523,1085495068713197741),(1524,1139541009127833640),(1525,1108013067185733743),(1526,75264709141079201391853665),(1527,129757943226532),(1528,136905037242564),(1529,136904701165639),(1530,9076770979996407218326),(1531,815243901531111464),(1532,7859128219301800099880),(1533,14130701413602044952614),(1534,13577600837514064396392),(1535,136905171460193),(1536,465523892125557326400555437718122615029764),(1537,14130714927699797540944),(1538,15200585535083281694728),(1539,9445872506202488479932),(1540,176477455401030),(1541,563003285842878496),(1542,14020966716625668907040),(1545,1126035162276708530),(1546,169328817643540),(1548,990910679573217413),(1549,18791276564),(1550,9445854492353130815685),(1552,990910679572709523),(1553,188574767784023),(1556,136904700715105),(1557,180875501912134),(1560,999917878962151559),(1562,8302034753247350751377),(1563,76473450434700800018350225),(1564,9076798001593970114695),(1565,1135039063399170189),(1566,1441214006722666528),(1567,210015244755038),(1568,127558852575396),(1569,1121523314097201287),(1570,8302025743848535875744),(1571,8191295734861366821014),(1572,1067452079008948356),(1573,153936527097873),(1577,972894631594926228),(1579,77380587498748243787522253),(1580,34088887402528),(1581,562984041838952480),(1582,1878068121400131637),(1583,1121528813937500375),(1584,75264192600716641195188359),(1587,1139543212446990500),(1588,1153058409979633880),(1589,140754200355032),(1592,31435281412784490321313800),(1593,13577312605488242302993),(1594,1121518367436087431),(1595,169333179981877),(1597,1153058410315055273),(1600,1153045214564942040),(1601,1153045214430691536),(1603,1135039063399170237)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596468,get4 s2596468 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596468 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e2e2838d0b7d 0x1082004c5910b7d 0xc42d4039862e 0xf8425a84248007) (w 0x6161f0842481cf 0x91627b8c4909e5 0xb2a19ec48107fd 0xaac12e44558406)) (q (w 0x188e14c82cc8ba7 0x99233ac0c101bd 0x7438d4687922e 0x1eee44180190026) (w 0x108c21283131739 0x20c08247bd8bde 0x7cc2ca47d9890e 0x163c10f85be90a3))) (q (q (w 0x293a429c6371446 0x259e28c851b0bde 0x27261af843d0685 0xaf615e82bf12d9) (w 0x58253ec4330bfd 0x13cc0e78a8b8082 0x25a431785dd09ea 0x2e7a551c6430ac6)) (q (w 0x2f7a570c4630c06 0x288c5964ae38a4a 0x30c3324b058376 0x2944ac4b2b8176) (w 0x23d448b826292b3 0x123c4424b2d91e2 0x9541204b318182 0x2a7c3964b618152)))) (q (q (q (w 0x1e363c6824a96e7 0x2dfe15c849d11c9 0x854285865512e5 0x14f43f787f705fe) (w 0x4fc09d85230a66 0x4e409e87668cab 0x25ce4de88028ecf 0x1b6c5178b7f1005)) (q (w 0x13ea5c1ca9f0f66 0x84c5b84b9d85ca 0xbfc2854b9f80d6 0x2cea5e2c13f0276) (w 0x2cee3ef81390276 0x1f7a4c7c647131d 0x255c2074bc5978a 0x2f7e2b18bee92af))) (q (q (w 0xbda607c6450ff5 0x13cc2428c1182be 0x25a42b18a7d09ea 0x1fbc3fb85eb09ce) (w 0x1f443ef85290a56 0x1fec607852304d6 0x1fbc5ef87f6981f 0x95c3ef85290a56)) (q (w 0x148c13587d1181e 0x271c4014bdf8ff6 0x6343528c0f91ea 0x2f7c09c813d0276) (w 0x2f7e3fd826b0fa2 0x2f7c60bc0710fbd 0x2f7e3fd826b0fa2 0x2b22534ca69081d))))) (q (q (q (q (w 0x305c0714c1f82ba 0x4b413286db0d22 0x2f7c3f5813d0276 0x6325efc26b0fa2) (w 0x1b643558c17982e 0x4e409e813b04ca 0x1fea612c26b0fa2 0x57c50d4bdf97be)) (q (w 0x17e446c8b96984f 0x241c2bb8bfa985b 0x14225fdc13f0276 0x1aac4c2475f8ebe) (w 0x8544e386d90fbe 0x14cc62f87f71006 0x9ac3e8813d0276 0xae42938bfa985f))) (q (q (w 0x192440187f70c06 0x9ac3e88bdf0ffe 0x4f409d8c0e97f7 0x303c3528c16981f) (w 0x1fbc5fd85ff0a46 0x4e409d8431185e 0x2fee13587d10bda 0x3094607c5290fbd)) (q (w 0x18f260bc26b0fa2 0x30be15c8c2593e2 0x4f409d8603138e 0x15d44018bdf0ffe) (w 0x1fac60b87ef17fe 0xbda5fdcbfb182f 0x26143ef4c3386d6 0x1f4432487f7042a)))) (q (q (q (w 0x99436c86ab04d6 0x1b7a3fbc13d0276 0x4fe09f813d07a2 0x17ac3f78c0f1789) (w 0x180c09f87e314fa 0x9ac3e88bdf0ffe 0x99436c87650daa 0x4f409d8bfb0fce)) (q (w 0x2cea09fc8030fee 0x1b64355813f0a46 0x4ec13587d104ca 0x4ec132413f827a) (w 0x4fc60b47ef827a 0x1fde231891e827f 0x1fea59dc55f0c35 0x159417b413f827e))) (q (q (w 0x2f7e1d984c4978b 0x293a5b7c17916dd 0x303e28c8bfb8726 0x4fc3ea89790ecd) (w 0x4fc4b987d48ecf 0x25ce09d87670daa 0x79c4a1c9430fdd 0x305e09f87d50272)) (q (w 0x2c62624c6471211 0x19543ef4b1988c2 0x4fc51d87d48cab 0x1b1c47a89bc8fbf) (w 0x200c14780b5049e 0x17542ec86330802 0x1914219848114fa 0x4fc3ea81390276)))))) (q (q (q (q (q (w 0x25cc3ff8c170fc6 0x1fbe5c187ee92e7 0x1faa51dc3fb17e1 0x1b523f5c9730fde) (w 0x4f409d89c712a6 0x4e609f87d50272 0x1faa09ec5410fd5 0x4f609e87d10caa)) (q (w 0x138232ac21d135d 0xd5c23747d18716 0x4f609e87fa8fd7 0x4e23f7c53d0bfd) (w 0x1ffc2478b7d016a 0x4ec4de86d50ece 0x4f43f3813f0faa 0x118c39541399006))) (q (q (w 0x4e43ef87e28277 0xe342cb41399286 0x18ba09ec5bf0b8a 0x10417b413f8922) (w 0x13d427984910e57 0x1d9e54d85dd0c6e 0x1f562b483c10b89 0x1e561ed842d0f29)) (q (w 0x2bc07886130bd1 0x4e43fd47df8516 0xb6e16d84e48273 0x213a272c3731875) (w 0x17ac5f647e387b6 0x1fee1b18c568fcf 0x27223ecc1370fb1 0x14e45b747ff8a8a)))) (q (q (q (w 0x213e00a8bdc9007 0x2e7a4a1c5451431 0x84449949538256 0xdfe251837e9267) (w 0x147a429c53910a5 0x2a8a28dc51b0bae 0xe8c1bf451f8a7a 0x175e0968b8686ff)) (q (w 0x25ce1b4836d0211 0x272622d84610685 0x1012228c48908a1 0x18cc31b8ab90bbe) (w 0x101606882ab091e 0x194a4fcc9f907d9 0x25fc12746538272 0x183423e897092ff))) (q (q (w 0x190c2b187669433 0x23d447886868ecf 0xbfc37a80e09547 0x1caa5b7c0710deb) (w 0x2e1e27a8b8386d2 0x2e7e17f83d90821 0x23825eec43709b5 0x982486c0df121a)) (q (w 0x14225f6c27304ea 0x7840ef8a819502 0x30ee17f8506982f 0x31363598745094d) (w 0x1042627c8631186 0x117c1f64c5185fe 0x4e433286530686 0x119c1ae83ec8ca7))))) (q (q (q (q (w 0x1f221aec8fd128a 0x136a62ac3b10766 0x122431a47d18fa2 0xf0424384dc98af) (w 0x7740f285ae98c7 0x31b6216833c98cb 0x169c2d781c31285 0x31e649d89b498df)) (q (w 0x83a63ec29b0c39 0x2e4c165420f8256 0x1ef25c9c2b90462 0x6c00784b101ae) (w 0x321609a811e98ff 0x25b2644c7030611 0x322e09c84a10946 0x32363d286f10595))) (q (q (w 0x4a476c23311d9 0x17fa647c3c3077a 0x298a648c5ed0c86 0x4e43c74a638272) (w 0x5b609c816c8f1f 0x195a55ec1391579 0x4e440546578272 0x199609c86649017)) (q (w 0x198253ac13914e9 0x4e44cc46618272 0xe1609c83849333 0x19a251bc139146d) (w 0x4e433846698272 0x6a609c81a88ce3 0x25b23cfc1390f3d 0x4e45ac496d8272)))) (q (q (q (w 0xa7e09c829e96b3 0x2a59ec1391679 0x4e45e1400b8272 0x218609c88609787) (w 0xaf2600c1391801 0x4e43c642bd8272 0x4e609c8b2a8f1b 0x2cae2be8581115d)) (q (w 0x324e33086a302e9 0x1fac64ac6b70e7d 0x325e33089988fd7 0x19e264cc0c114b1) (w 0x1a7233cc073157a 0x190255ec1510cc2 0xec42d74c9b8946 0x327e2f588b4993b))) (q (q (w 0x7400980190e95 0x19941a14ca19142 0xb441598b589947 0x173c2844ca5859a) (w 0x2882653c98b04ca 0x5c42c182bf184a 0x42c088810c984b 0x75c0ea810c8223)) (q (w 0x2a960a18aa483af 0x11a6358873d08d1 0x32a63de83170845 0x92412580291579) (w 0xc0409c82da9957 0xc4c28e42db85fe 0x1c52656c5ef02f6 0x161a657c49b092e))))))) (q (q (q (q (q (q (w 0xd9426c4cb183c2 0xb9c6514cb386de 0x32de4fe87ac996b 0x149c0b5863d0316) (w 0x13e265cc6030aee 0x154c3184cbb85ee 0x1cac27a4cbd8a9a 0x15341a584f3197f)) (q (w 0x58c28c434b8aa2 0x146402c85169983 0x33162a8854f1987 0xc2638a86f70611) (w 0x241a37bc3131871 0x26144384c398c06 0x332606080e0998f 0xe2665c69301c1))) (q (q (w 0xe62f68c7507b6 0x30ea666c55912d9 0x1ad41254ccf8b9e 0x334617f832a8d6b) (w 0xbda644c6651911 0x2a2c2794cd3807e 0x15340d78a8b89ea 0xf1c2de4cd58aa2)) (q (w 0x153c3f388a10c92 0x2e6266bc5510a9a 0x104a5ccc49d025a 0x22f266cc49d1846) (w 0x6bc116822b19ae 0x6bc1168531036a 0x2bfc2084cd7836a 0x33762188a4e99b7)))) (q (q (q (w 0x17ac29d81950a31 0x335c2a8854f117a 0x31b61ed8c6c99af 0x15442a6819909e9) (w 0xa4414b838499bf 0x25464a882ca99c3 0xf1c450849d159d 0x17c444985bd073e)) (q (w 0x2b3e2a6854f0bda 0xd2e44983db0695 0x17a432488a11732 0x33541298acf0bfe) (w 0x15342a9816b09ea 0x335c45682030aa2 0x6bc116822b1032 0x8d40b64acf836a))) (q (q (w 0x337c5674ce38466 0x4b40388b5c959f 0x21c4294816b0572 0x17ec2de83c71142) (w 0x22b4101854d0a9e 0x8b4115881919ae 0x337c56781b5035e 0xa4c14d896c8457)) (q (w 0x8ae11588bc959f 0x2312533c30714cd 0x4b4167422b8456 0x181422f861899af) (w 0x3396244862e99bf 0x22f42a0853d0459 0x6be11581b5035e 0x432115c0710321))))) (q (q (q (q (w 0x25b2673c12908b2 0x91c1684ce98af6 0x15442a684f4848f 0x14646628a2699d7) (w 0x29744384cc58bd6 0x153c0d785bf1172 0x12244504ced8a9a 0x1bbc4a58ced19df)) (q (w 0x116465e828f059a 0xae42a9854d0c5e 0x33ba65ec8c1118a 0x23043178cbd025a) (w 0x331265ec54d0aa6 0x6d62a881b50a9e 0x23124d2c9a51239 0x4b44d24cc58572))) (q (q (w 0x9ac4198299198a 0x10cc5d64ced997a 0x220c05a8a7d0906 0xa6411888ef0496) (w 0x33b4450826b1066 0x2e443634bad997a 0x33141358833175a 0x1bac4fe8cc69723)) (q (w 0x2eb610a812d059e 0x231465c814919d5 0x20640da8215115a 0x22e465e8cc51722) (w 0x15342a781af0b7e 0x171c4c58c3a835f 0x14942618c790e9e 0x2e4624e85770762)))) (q (q (q (w 0x308c48b87970c81 0x21c265ec49d0572 0x153c3f388ad1722 0x231432188b90aa2) (w 0x6bc32288a1025a 0x6e45b089749723 0x17c42a983db0bd2 0x6bc2fd8b911126)) (q (w 0x5ac5d641b98aa2 0x190c45c826b1032 0x191445087e7115a 0x231415c85510a9e) (w 0x23ec4194893835e 0x4b446282b91126 0x191445081b91106 0x2a7c48e41b9835e))) (q (q (w 0x220e15c8c390f66 0x336448b850513e5 0xae465e849d1846 0x25ae1d8896a9127) (w 0x94c2f488930695 0x180c0d785f10aa6 0x1f9c45681b91182 0x33ac2a888c50a9e)) (q (w 0xae4118896e8697 0x5241a588330532 0x6e4460812d19d6 0x220c456434b918a) (w 0x22b410a8cb893e7 0x9ac0da88190572 0x22e446281b91182 0x6bc1a588a10c92)))))) (q (q (q (q (q (w 0x27ca0dacceb0292 0x20cc66a81930a32 0x192445c8ceb036a 0x17c4462834b1142) (w 0x153c0d781b91182 0x6d629981af8aa2 0x22e20dcc16b14ad 0x6ba1a5c1af0a7a)) (q (w 0x8bc130454f8a82 0x197632e82d08aa3 0x30fc48989170f2d 0x3392419c2b90f2f) (w 0x26d245cc54d0aa6 0x1d8c61d491393d2 0x26d448987ad0b9a 0x642489c2ff0aee))) (q (q (w 0x32724e7c2d1139e 0x22824f9c7f51566 0x21c42bb89f31172 0x206410a8533115a) (w 0x154c31784590a9e 0x6bc2fc85230a9a 0x26120d7c34b118a 0xae40b58c39196e)) (q (w 0x2574165454d842a 0x153443845539872 0x153c40c81b5115a 0x23141a581af1182) (w 0x6d6158891c835f 0x104a1a5c0b71785 0x8dc130454f893a 0x127c2c0863a84c3)))) (q (q (q (w 0x12c421684d89033 0x2286334876c90e3 0x3820b6c16d0a15 0xad45a748ad8172) (w 0x7960f283849173 0x11a2460c57d0b5d 0x1c419a48c586ae 0x28dc0b48a7493e7)) (q (w 0x2d8610a82ca94af 0x2e46302843d0c31 0x1304261845d10b1 0x32de30189b4975b) (w 0x32e614d82110595 0x16bc662c1c30b4d 0x188e0968622998f 0x1ade35b873f08d9))) (q (q (w 0x11842624cd586b6 0x33961c084a899b3 0x15c602480470ae1 0x16c2675c6710d3d) (w 0xdf41954ced86ae 0x33ac0ba4cef86f2 0xaec15a899899d7 0x29e653c890699e3)) (q (w 0xf441ae4cf38aee 0x33de067892a99eb 0x26d467cc5c70a11 0x11945c64cfb8aee) (w 0x299e0b98a66971b 0xb2c51081830491 0x33f63788a9f0da2 0xfca67fc03705ed))))) (q (q (q (q (w 0x7242d84d0185d6 0x3416029811e9a07 0x16ba0d7c1af1179 0x19e245ec38106f2) (w 0x33c464d46798092 0x341e323899a9937 0x2aee32384891575 0x86a059c0c70165)) (q (w 0x12c0c646c58d8a 0x11463238450831b 0x2cee3b686071675 0x22da684c6070c35) (w 0xae431e4d0b8b4e 0x9c18f8a329a1b 0x10fc20880e106fa 0xfbc1f8835b11c2))) (q (q (w 0x152c5e4431f87a2 0x30dc41a4a338a8a 0x180c67a83429a1f 0x328a688c4a10946) (w 0x642689c2eb05f6 0x1e2a68ac0230052 0xd0a3c5c54b0a92 0x21c02d4d178c12)) (q (w 0x182c139863e80b7 0x1be417d82ec8c17 0x11b439e873f0d62 0xd7c2b042ed86b6) (w 0x119c22f87148df3 0x1cfe244886a8e7b 0x344a68cc5cb0c31 0x632689c2e70602)))) (q (q (q (w 0x33b20c6c4110092 0x22f421e86b706be 0x346e0b5850c99db 0x13ca68ec5dd09e5) (w 0x344c6444d1f8a62 0x15bc0b0402b8056 0x348e10a85b09a43 0x20d468fc4e71a3d)) (q (w 0x6ea692c82f1252 0x6bc50541bb835e 0x288e0d78a229417 0x27ea558c1af1561) (w 0x6bc1ca49fb835e 0xaa60d782a8872b 0x212a009c1af0025 0x6bc00c484b835e))) (q (q (w 0x760d7801c8033 0x214a5b3c1af16cd 0x6bc5824853835e 0x323e0d78c8e960b) (w 0x54a0d7c1af1549 0x4c3ac4aa5838e 0x34a615b89989a4f 0x1c72695c2bd1899)) (q (w 0x6a43a34d2d803a 0x7400c87488e8f 0xbe42084d2f8026 0x7400c8d269a63) (w 0x5542b384f49a4f 0x7438b4d338a7e 0x1fc0214d358026 0x34de14c861e8087)))))))) (q (q (q (q (q (q (q (w 0x310269cc5cb0491 0x646964d3b8a6a 0x6fc1654d2d8026 0x266269ec2491956) (w 0x20b269fc291052e 0x34e430e4d418182 0x350e2b184fa9a73 0xc042084d458a7e)) (q (w 0x352606088349a8f 0x38a6a5c1591a75 0x8940dd405f80be 0x3bc0dd4d4d843e) (w 0x43408380811a9f 0x1a640a84d519446 0x354e0e786368d33 0x145a222c6050889))) (q (q (w 0x6469a4d558a6a 0xb414b8abc9a6b 0x355e2bd85ae957b 0x2a365118a8d0375) (w 0x1d626acc56310a5 0x183c0dd4d5b814a 0x32d61758cb49abb 0x357e05c80bf0cc9)) (q (w 0x241a6b0c57f0c79 0x310261dcc3b0b8e 0x71c1244c4182b2 0x14fc2b18d1c9ac7) (w 0xd5c1954d1d9212 0x303e607851c9acb 0x297c28c4d678a76 0x2ace55985ae9ad3)))) (q (q (q (w 0x33ea6b5ca2f11c1 0x1cd451787650f62 0x18ec614882e9adb 0x55456449b5936a) (w 0x35c66a38d5e9adf 0x25146888a2f07e2 0x35ce1e886d50db6 0x1e426bac58f0a31)) (q (w 0x318c1dd8d7788ee 0x1e426bcc4df09b6 0xfc26bdc3bd0786 0x1312572c3d115ca) (w 0x2ed60968411176a 0x10425efc12f17bd 0xf1c27049419282 0x18342598b6a9afb))) (q (q (w 0x35fe259879096d7 0x341c3238b6b17b9 0x2dae09988cd0556 0x341e24e8c2311c1) (w 0x1a446c0ca2f063d 0x360e36a86db128a 0x301258bc075162d 0x13d2602c37f05f6)) (q (w 0x6ea6c2c5630a7e 0x7bc0924d878ade 0x3626378878883df 0x18f46c5c5750a31) (w 0x363e6af83429b1b 0x241a6c8c6d504c5 0x324a6c9cc5113ce 0x351c31e80690afe))))) (q (q (q (q (w 0x1a4c478892301c2 0x1ce26cac72d0e46 0x18c6c74d979996 0xcc4233845f0746) (w 0x36526ccc3ed0656 0x2bec13182670b96 0x36563968a9f0572 0x13dc27a803f1865)) (q (w 0xc1c0b987369867 0x1d2c02286608e6f 0x2c5e1118b169b37 0x2b9a6cec57101c5) (w 0x155c6664d9f88c6 0x20cc6b98266999b 0x13c6b34da18572 0x1e645358c509b47))) (q (q (w 0x726d2c827105e 0x34426d3c477090e 0x1cdc03487310cca 0xf444178da518a2) (w 0x20cc4138d7315f6 0x2a7c57d4d738572 0x314439b8739196a 0x165428b4da987a2)) (q (w 0x17ac6b38a4f02f2 0x36b66c482ce9b57 0x3c452780571a09 0x16d41e087910a36) (w 0x2daa2dac1330776 0x36541f84b6b8912 0x31946494d0587a2 0x351c03189a298cb)))) (q (q (q (w 0x1cdc2da88b09347 0x4cc53a8bdd09b2 0x128c6d0873d02c6 0x2e424a845907a2) (w 0x102421b83eb017e 0x14fc43a88cf07d2 0x192c64045b584d6 0x30ac67747378c2a)) (q (w 0x33be6268c2b85f6 0x10241f484370e6d 0x36be24a8459114a 0x16d613588a50b6a) (w 0xf0427d8cff0341 0x2f7426c85b70b76 0x2b722ddc4370a7e 0x16ec0948ae51a26))) (q (q (w 0x21d456ec40907d2 0x33fe22f845902b2 0x36ba677c3d119dd 0x99c57d816319fe) (w 0x229400185b51b06 0x233a2dac49504d6 0x9ac2da8cff8572 0x36be41988ce8b6b)) (q (w 0x36822dac26b0b6a 0x233c0b185b7173a 0x10dc5ee85bb09b2 0x16ee29f83e90812) (w 0x1d40808ba910b9 0x23404e809b16d2 0x23c46b841018452 0x38c34586891a22)))))) (q (q (q (q (q (w 0x4043e5806d0256 0x22c2080c3d1016a 0x4044f1893109ce 0x11dc24386030f22) (w 0x35e42dd88cf09a2 0x10dc0ac853f0266 0x40624a83e90812 0x1e0c4308c6504cd)) (q (w 0x1cb43948063153e 0x2fc05c83ed13f2 0x218656880e28b77 0x2292568c06d0432) (w 0x16ea39bc4950e6e 0xe7c1728573037a 0x139c26f8c4109ea 0x192c45881330a6a))) (q (q (w 0x6041e886031b26 0x2e76463861502b2 0x31343ee8441152d 0x261c1d58a9f0f46) (w 0x3741f689f90e5a 0x67c0ce809c8fbb 0x15cc153825c833f 0x27e627b84fb0bca)) (q (w 0x2343ee82e5033e 0x56409587cb077a 0xddc05a88c70c2a 0x1f7613588a50266) (w 0x313416785a51721 0x261c1d586f10f46 0x24cc1f685bb0e5a 0x169417289f88b4b)))) (q (q (q (w 0x1f2c1de808d033e 0x60409987dd15a2 0x231c452861502b2 0x2e741bb80b504d6) (w 0x1cdc23b84870f22 0x9ac24a88a507a2 0x14d427389e2833f 0x24c413188b10b96)) (q (w 0x564080819f1b06 0x9ac2048437114a 0x9ac0018cff07d2 0x21d41358daf0b6a) (w 0x1d445da410184d6 0x1c8c4a2869311e2 0x268c65a419f8e5a 0x24dc24d819f07da))) (q (q (w 0x2e443a83d1025a 0x4b42318c0b1b3e 0x9ac00183d10202 0x22c42ba8d548203) (w 0x67e62885a705f2 0x1e0c517839f0656 0x155409984d90e16 0x315c24a86d90db6)) (q (w 0x17842f287b504c6 0x97446785db045e 0xfac55d82ab118e 0x10dc0ac83d1016a) (w 0x169622c83e90812 0x364c35b835b1a09 0x10f41e888cf0946 0x58c2e58add118e))))) (q (q (q (q (w 0x360c57d826704c6 0x125422c88a50302 0x233a2dac159087a 0x23342d285b50f6a) (w 0x67c20845a5914a 0x13643c18a2f073e 0x1b6436d85550266 0x1ed41318c57092a)) (q (w 0x176c11785e10bca 0x1224463825d119e 0xf4405a8abb0556 0xfa4204843702b2) (w 0x139c619825c833f 0xaac458822f0a6a 0xfa46c1893104c6 0x23342d2819f02b2))) (q (q (w 0xb3a0cfccff114a 0x67c43a45a58416 0x16ee68388ce833f 0xc1358101033e) (w 0x351c1808a6a8203 0xd0c17d8c70833f 0x67e1e8819f1abe 0x86a39bcb6301c5)) (q (w 0xb346cc8b330382 0x1c143918a9f059e 0x104459687390dce 0xd0c36182fb1856) (w 0x1b40318d5f0cc2 0x2fc1f5819f01ba 0x117c23383d10172 0x27744788d308d87)))) (q (q (q (w 0xfc46b987230fbb 0x268e41b83d119de 0x18c65a84a31075 0x104439c869301c2) (w 0x58c1e889a31a26 0x268c419883a9347 0x1b0c6c18afb04ce 0x1b0e413845f08ce)) (q (w 0x20ea4d1c2f713f5 0x1b0e36189e38572 0x1e1c2d3817b1b15 0x139c53b88351b56) (w 0x369419a8c37077a 0x102409580dd0f72 0x27e632284dd0a82 0x139c4ee81db1ad1))) (q (q (w 0x172c6c9882f02ea 0x20d4133826302c6 0xbe45f5879894d7 0x1c2c3c1832b0b4e) (w 0x1a8c41a8a6b0db2 0x18c3dc8661186e 0x17d44fc873700da 0x15041e8813309b6)) (q (w 0x2fc05c88370c8a 0xd5c41d86a38302 0x10f461586b706be 0x116441683d1092a) (w 0x40400186c31072 0x20ea4fcc3eb0302 0x4044fc8a6b8f6a 0x172c6c98d0493f3))))))) (q (q (q (q (q (q (w 0x360c54bc3d104c6 0x4ac3dc8c37106a 0x1b0c41c84590252 0x2aee5728495105a) (w 0x2aec56ec2e70d6d 0x20ec21e86c30946 0x60400189f914d6 0x278c08088270202)) (q (w 0x58c3ee46c38202 0xfb46d08d730e46 0x357a3eec83707a2 0x17ac5288d67008a) (w 0x2fc427b85550326 0x36a41a1882f09ce 0x180c3ee82e505ce 0x20dc2a0800307a2))) (q (q (w 0x1ed425084a30d86 0xbda3eec4090202 0x13cc27a836102b6 0x27e62a0862f0bba) (w 0x2bca535c70b0665 0x344c65a841100c6 0xe7c4fc85550d46 0x2e4244813309ba)) (q (w 0x1284251800307a2 0x19141f487b5092a 0x20dc41687dd1072 0x2a5c68746a38202) (w 0x4a40958a9f0f72 0x12541f9883f0e5a 0x36541f7483f8f6a 0xf441728da91a4a)))) (q (q (q (w 0x128425186c30006 0x4043ee81810f6a 0x122441f4a978d46 0x1f7441c86a3152e) (w 0x40441681810006 0x27743cc46a38d86 0x99c208816305f2 0x1cb43918a9f11e2)) (q (w 0x1f760958ad08d87 0x1a8e08086a31075 0x191441fc4891901 0x4043518826952f) (w 0x20ea351c10113c6 0x4043518abb9a0e 0x1a8e2438d768203 0x2b460dd81af1ae9))) (q (q (w 0x98a579c5dd0c1e 0x1cd454f8765199e 0x349a599cc510e72 0x294a5b1c475090a) (w 0x128c17d8c3f13ce 0x294e03180e093cf 0x24725cec5750a35 0x92a5d4c2b91b06)) (q (w 0x1b4469e4917922e 0x261c18f4bb58de2 0x1b3c4788bdd8d22 0x30ae4778beb8d8e) (w 0x3046c14c378182 0x23440608ba89883 0x2afc06f4ba990be 0x333e0e6857298cb))))) (q (q (q (q (w 0x1e9a5dacbb50f65 0x58c1324cef87ce 0x343e2be896c9a0b 0x25b2688c4e50219) (w 0x157a692c46708be 0x171c1c348a19142 0xe1e48982ff11a6 0x4ac03682190cb9)) (q (w 0x35561e084e08cbb 0x30ae06082991855 0x4026b8c1010006 0x359a5d4cd711752) (w 0xc146514d678bd6 0xbe45ce4d71860e 0x4bc10c82ce973b 0xd5c31c85a69ae7))) (q (q (w 0xfb414b86df0df2 0x34f416d87730686 0x351c20881390056 0x23d43c18a2f0dce) (w 0xf4413186d90db6 0x8c45d486150302 0x25e425084a30572 0xae08080bb128a)) (q (w 0xf4401585771665 0x2b741f7402b8572 0xf444a2802b07e2 0x12842518ba90c2a) (w 0xae408082311b22 0x93414b81508057 0xb417640bb8496 0x9341f883ef0822)))) (q (q (q (w 0x1b6c4bc8945145e 0x8c41e882630daa 0xb6e3c185b08273 0x35ca176c79311c1) (w 0x16c61db812f129e 0x191c463885b0055 0x18e65d488a5119e 0x1b7e1f88cd507dd)) (q (w 0x2a6231cc63910e9 0x1e4e060824b157a 0x18e631c849d119d 0x11b42be87111935) (w 0xa5c35a446d99aa 0xd6c66a846d0afa 0x28bc4a287b107e2 0x238452a8beb0e62))) (q (q (w 0x40430a80c107a2 0x22944678647118e 0x11b642d86391752 0xc7a35ac60912b5) (w 0x1eb4349894513ca 0x11b435a87b30f56 0x404060885b119e 0x4b4486431f8c72)) (q (w 0x18e418f80c108db 0xacc694431f8202 0x128415c81388c73 0x288c6a680088273) (w 0x353400342a5854a 0x14fc2b182a516da 0x125421b883e800f 0xa96452840907d2)))))) (q (q (q (q (q (w 0xb1439c86d111dd 0x30448688e105da 0xa9615282ed8462 0x25e41c2829711dd) (w 0x1a2c4e482b3056e 0x126c35ac8fb15ce 0xbb4152812d1836 0xc7c42d8ba907a2)) (q (w 0x21aa152c1010182 0x190c45188490056 0xa945d486451152 0x306a015c10105da) (w 0x218c060812d0d6a 0xc7e1e8849d0936 0x404176802b0202 0x200c5118b668057))) (q (q (w 0x1ade1d586b68d6b 0x4021c3c577070d 0x4e417647118182 0xc38886150202) (w 0xbb408047119752 0xe52388c711093a 0x359c52f81fd00ae 0x15b40c989dd0a32)) (q (w 0xfc41728bf109ee 0x14ec2f583d10812 0x3b45e8480389ce 0xb9457240af815e) (w 0x52416285dd09ee 0x15040f3891d0c66 0x30dc5f58d83051e 0x243606080030912)))) (q (q (q (w 0x22a218fc31f05d9 0x1c44486c31f121a 0xac1528ba90202 0x5046c287f88057) (w 0x58c17c8a348e23 0x13724a7c5190a2e 0x289252ac3910712 0x2af62c983970736)) (q (w 0x238256ecbfb172d 0x58c4ee4ae59b2e 0x32d25d4c2f916cf 0x15d43f34bd185aa) (w 0x2fee306863297d7 0x16f261bc10f0215 0x348427b4c9b8b1a 0x15428e4cb589e6))) (q (q (w 0x33ee3d98cfa99ab 0x1d72690cd690a39 0x34a600e80130032 0x2f7262ecc5d1061) (w 0x1b1c36788f10f16 0x34f629288b097bb 0x17126bbc2290b89 0x163458a45698ad2)) (q (w 0x15ae2b581ba9af3 0x115a4d7c221135d 0x16442de40f581ea 0x26fe4ae89be9b0b) (w 0x14f42738b8717e1 0x362e0068160970f 0x5b25cec1631739 0x5b62e782350466))))) (q (q (q (q (w 0x18b42668c9b16c5 0x18b629e8766846b 0x2d2a3b3c53117dd 0x34fa5a5c06b0256) (w 0x15fc6874b638cc2 0x326e3078d8697df 0x2e5a09fc56d027d 0x3456e4d0f85f2)) (q (w 0x2a9e0968aa69b0f 0x288c3198c9b0c6d 0x5b6175816c9937 0x346cbc2f71969) (w 0x15bc6a98ac89b33 0x1b7c665872c9aa7 0xbac32f4ccb87a2 0x36866c482ca8cbf))) (q (q (w 0xe8c1bf857d14e1 0x32d61728cb494e3 0x326a6d2c20b1a7d 0x15e46744da98912) (w 0x26fe4df8a5899d3 0x2c6058845307cd 0x92a032c065031d 0x114e11882b912a2)) (q (w 0x1c423eac6470fa9 0xb644054711828e 0xe6217803885b3 0xc22405c2d71911) (w 0xb5c689430985ae 0x32262a28ccc92a3 0x33a216bc2d71ae1 0x5c460b4ccd8a8e)))) (q (q (q (w 0x244e2928912982f 0x30121c3c525070d 0x239c6764c058746 0x1ad629c86b491cf) (w 0x2c5a329c2d90ca5 0x1c40704b178262 0x232c10a898499d3 0x145c0b18b2f0c5a)) (q (w 0x1aac20882f913ba 0x33a4344868f11e2 0xfa427385330bd6 0x9b4410887907a2) (w 0x20845b7887899db 0x33b667683d1116a 0x2a6e2b18b451535 0x13741b283bd1a51))) (q (q (w 0x254c3da87bf092a 0xaac50c81330c6e 0x21ac32282b90e7e 0x173c550473f9a0e) (w 0x15dc5f0875f0f66 0x9b439f8cec8ebf 0x95c3b3473f901a 0x254e1f485630c5a)) (q (w 0xbe44a889dd1155 0x2bec208816307e2 0x251447a88f104ce 0x2b9434586890942) (w 0x1c415c8ce916de 0x6345e84aa187a2 0x2a7c35788f115f6 0x6361e887890efa))))))))) (q (q (q (q (q (q (q (q (w 0x23c457d8d4717a1 0xc940c886a511ea 0x15540a4818d1a46 0xf4417284f309ee) (w 0x22ba0c6c2150a56 0x11b2572c52b0a52 0x2a84409846d893a 0x15b41de8d3496df)) (q (w 0x122450c863709ba 0x12543db81350556 0x344e15c87b50fba 0x254c40d8b6f0c8a) (w 0x364c5f449539542 0x260424486010c6e 0x205415c83d10556 0x11b4409864512a6))) (q (q (w 0x9b4676873f1542 0xc7e3c5831e88db 0x1cfe461890d1075 0x20ec1e88231063d) (w 0xc7e4548c1b0d12 0x11b418f86450e7d 0x18dc307856a863f 0x1b822b5ca230c66)) (q (w 0x4e454f854b0a92 0xf4411882ed123a 0x4e668380030572 0x9ac18f8615104e) (w 0x1b407242ed88da 0x87c2e246e18256 0xf1c6bb473f93f2 0x19542638124921b)))) (q (q (q (w 0x1464027805703fa 0x5e40458d6713ba 0x131e09a84e70bd6 0x8d442949539b52) (w 0x8d632287d712fa 0xf4437a832707e1 0x20d411a862c8deb 0x200a11ac6151252)) (q (w 0x1bd441782350b32 0x20c4080882d0d86 0x185409c82b91a0e 0xc7c2a083d107d2) (w 0x11b4135846d05da 0x2be07880ae846b 0x233a176c4ad1afd 0x20dc11a86150272))) (q (q (w 0x177431a4139846a 0x11b61728d1c863f 0x1ed2361c61516d5 0x1bd611a88cf0572) (w 0x8d446788a5093a 0x200c22881389007 0x142a429c235118e 0x1284665450b96ee)) (q (w 0x22ec30a86f500e2 0x29c440184b910b6 0x21d4429852b042a 0xfca4fcc235119e) (w 0xb9437a85b51b2a 0xa9429288b11a96 0x185442989f9103a 0x4e442d88bb07a2))))) (q (q (q (q (w 0x8d443a88cf0572 0x1a2209cc8030972 0x53412642359412 0xa964df82cc829b) (w 0x6ea2dac60912d9 0x173c51a46f58b22 0x4ac43048039282 0xfa4316406b80d6)) (q (w 0x1fd2430c2ab10a7 0x1cdc34983eb0eb6 0x14ac03883b101c6 0x341c41088791196) (w 0xfb21f5c12d10c2 0x29dc4a2878711ce 0x67c1d589f30e0e 0x227429984e7031a))) (q (q (w 0x14ac0dc8c050942 0x214c45187b5042a 0x22a403882ab0572 0xfac435889f1026) (w 0xf4430a826d0006 0x182c14f418d8272 0x335c1668205041a 0x1bbc3d882b9025a)) (q (w 0x4e430a80c11ad6 0x233c24e881d1176 0x35ca0c6c18d114a 0x3de09783b701ee) (w 0x67e58a8593178d 0xe240dcc13309b9 0x164c3da8517092a 0x28721dbc2b91a52)))) (q (q (q (w 0xe240b184dd0252 0x164c28b85190722 0x745ca8b9687d7 0xedc03883eb0032) (w 0x1224322819f0572 0x5ac17f8802833f 0xede43c88b515ca 0x5ac48389f104cd)) (q (w 0xfae15c886d10e6 0x1372305cbab04cd 0x1f1c24a8135077a 0x22bc69787dd0f6a) (w 0x1c4572860b02d6 0x67c1db82b907d6 0x177450c848907a2 0x26042ea86010bbe))) (q (q (w 0x344c40d419f8c8a 0x36a40cf8821101a 0x5240af856d09da 0xaac55c86370282) (w 0x2d4322848908a2 0x636136818d0272 0x9c20cfc1ef1449 0xef43c8418d831a)) (q (w 0xede67c890683df 0x23d4478865b1b39 0x13b637386eb07d7 0xae42c1893d177d) (w 0x214e3218c688c17 0x4e46a080c11575 0x3524494873e90c3 0x36a424483e90c2a)))))) (q (q (q (q (q (w 0x1ee239fc6450fae 0x20bc3ee8c6b098e 0x20ec15c873f0a4a 0x40429188271b52) (w 0x102406088310fae 0x4e44308645031a 0x22920c6c18d04d6 0x82c1c245bb8b76)) (q (w 0x30409c473f8422 0x16ee0c685ba90c3 0x21860c68861106d 0x13643e5836703dd) (w 0x3c443a84370fba 0x4cc4638107021a 0xae43da84950d86 0x10241558489119e))) (q (q (w 0x63409c80b507d2 0xa7a09cc8610b76 0xd8417b418d841a 0xaa458081ba83df) (w 0x6941488caa86cf 0x1b0e37d86388b77 0x21d44338a7d10d5 0x2186632824c8df7)) (q (w 0xb32474c8e901bd 0x191453e493d99e2 0x231c44288a31283 0x21ac32286fa9303) (w 0x147c51d84348df7 0x2e1a4dfc8530ac6 0x158c28f89bf14fa 0x26fe29985eb0c86)))) (q (q (q (w 0x13624fcc2f916e9 0x122c69a4a19877a 0x2acc2614a7188f2 0x1b4e06486d29543) (w 0x170a46dc8db01bd 0xf42034ab38b1e 0x2c0617a89df1577 0x2dae1668da5059d)) (q (w 0x33c0864b6f99e2 0x323c04b4b7580fe 0x356208ac0f1022a 0x29ac3474b87891e) (w 0x29ae370806d076a 0x277a5cac21119e1 0x2aca5d5c4e702b6 0x191c2b58229078e))) (q (q (w 0x1fc09981149567 0xb345ca82d0822b 0x2e540d18d3e972b 0x1a540754b6f96de) (w 0x2a8c5ce895681d7 0x3243ac454f8a9e 0x1a36064868c972b 0x9bc5cec5eb1281)) (q (w 0x254c2ff4be98a6a 0x1f042f5853b0c8a 0x1b45f488870fca 0x254e09c840901c2) (w 0x1a245f4c8f50681 0x27724a9c95318cb 0x8742738cab9ad2 0x8a429d85eb0342))))) (q (q (q (q (w 0x1a343a5817b0342 0x934147814916ea 0x25e4247853b0496 0x306c36a88a50f8a) (w 0x38402e82310682 0x21f2665c0df0252 0x37c0368ccb025a 0x254c632813901c2)) (q (w 0x233c5ce888a92a7 0x22a25cec1390a6a 0xd6c1964c659836 0xea40ba84c50602) (w 0x126c51b896d0d42 0x6fc1684ccb892e 0x1e7a676c297049e 0x5d400085711996))) (q (q (w 0x1e7e0018a370d42 0x13f40968ced1186 0xadc159823104ca 0x1bbc3ad88a9123a) (w 0x25e447a88f10e16 0x1a2434786910d26 0x2e740c08c650d16 0x14ec37d495392a6)) (q (w 0x254c09c88750bd6 0x405d46fb9836 0x28dc34d86a102ea 0xd0411882651186) (w 0x33b448e82b70566 0xd045ce88a9025a 0x1a444bc88f50dde 0x13f437d868b0d12)))) (q (q (q (w 0x248c2a740bb8302 0x18fa2a7c49d11e2 0x48a37dca9f0f66 0xe341c582011a9e) (w 0x20ea4a9c3c90403 0x20b460d86890a9e 0x20a42f5853b1282 0x9b409c80bb106e)) (q (w 0x2e762198c6a8177 0x14ac198800d1969 0x146417c8393149e 0x14cc4df89dd1302) (w 0x114a4c0c5eb09ce 0x2e72632c2970422 0x18046c64b9d8c8a 0xb7265ac5d50bba))) (q (q (w 0xbc41a98019003a 0xc044754ccb85ea 0xf7450b4d1380c6 0x2a691c48f0c1a) (w 0x6426a4cd1502d2 0x1a4435586ef048e 0x2602123c0e30d1e 0x2606409898502c6)) (q (w 0xcca123c215048d 0x17246984d4f97e6 0x34c62cf863d13ba 0xeac2d08b4f12d9) (w 0x227c1088d311a9e 0x366a698c4a30942 0xa3c69f8b750d1a 0x34c26a7c131113e))))))) (q (q (q (q (q (q (w 0x353c5c989a501ba 0x4c46a881db02f2 0x2f405a87dd0f8a 0x123c3f68003016e) (w 0x1ecc47286d90e16 0xd0436d8a2f153e 0x2602698c86b0572 0x85436c86ab0e16)) (q (w 0x102440980710682 0x2ec1378d310272 0x9bc5ce88a310d6 0x23964f888e49303) (w 0x127415c83411846 0x2e1a4c0c9811a63 0x26fe4df8b878c86 0x34c442984330fda))) (q (q (w 0x260613784091302 0x1f0409b84c71aa1 0x14ec4be82b90fba 0x191444287e50812) (w 0x1224136813910ce 0x2ec13780b510fa 0x131e69889810272 0x1a44625c12b1895)) (q (w 0xd0455986db0f82 0x122443387e504da 0x214c29b8a9d10fa 0x4e42048981098e) (w 0x17244da44c784de 0x1d3c49188f1081e 0x260624e83b10986 0x26024f9c52b13e5)))) (q (q (q (w 0x2e744168827025a 0x26fa4c0c1391052 0x260441a87d70812 0x4e4263882904de) (w 0x26060318c92898f 0x91a4dfc4c7119d 0x91e09680710a56 0x269404182b112a5)) (q (w 0x19540bc8d3f012a 0x22c0d581db043a 0x19843e781311aa2 0x201402e806300da) (w 0x22a409688631186 0xadc61e879e92a7 0x1d6c48e82650566 0x23d4478870b0dde))) (q (q (w 0x1a2434786910d26 0x230c27e895301c6 0x4b40c088cb0462 0x123c5ce88791152) (w 0x208412388788f3f 0x2dc05e88cb0f3e 0x2d44df8b9d1152 0x9b205dc4c70176)) (q (w 0x131c40280bb170e 0x131c09c888b137e 0x131e263883b0177 0x35423cfc3d9081d) (w 0x8643db49538262 0x21c04b49bf842a 0x2a761c28b54812f 0x1002559c64518d5))))) (q (q (q (q (w 0xf741ff4b5587ba 0x37c55f8c14970f 0x1e763ce80de973b 0x1a244bc88f1122d) (w 0x21d248bc0df0d16 0xcca61ec7cb00da 0x183466549199232 0x1c6a7c9091a3a)) (q (w 0xfec4858cca9aa3 0x158c5ff8bf10b1a 0x1734285490b90a6 0x1472285ca3504ca) (w 0x1b43e74d059a0a 0x200c2e8850a9ab3 0x353400481ba8a17 0x158c2ee860f1ade))) (q (q (w 0xc641ce40098a7e 0x12043888d508633 0x353611b8c969007 0x142a6b4c16b0a15) (w 0x24726b5c16b05fe 0x1c94674497792ee 0x147c2ee8b448e4b 0x14f42b1890912d2)) (q (w 0xcf62ef833c8a3f 0x24245a2c5d51281 0x2f4a6b8c4810a7a 0xcf25e9c4330902) (w 0x1204603863309d6 0x13ae1a982e0867b 0x1204319833d1689 0x149c436433d8866)))) (q (q (q (w 0x2052572cae510e6 0x2b9440d880d0a4a 0x23c417c8cda968b 0x58c344851b11ea) (w 0x35aa6b9ca1d01c6 0x8141674d778a52 0x8840dd4d7f8576 0x363604681228443)) (q (w 0xe1e48985c9070d 0xb4416682110c71 0x325664a846e9227 0x7a631d81e90b0d) (w 0x29d22c3c3a90685 0x151c6854d93808e 0x9c1774d0b8a8a 0x34126cac3330656))) (q (q (w 0x34fc4894d0585f2 0x2dc3324d9b8d7a 0x102c2834d9d817a 0x160c31e440b8b9a) (w 0x36ae24a83869b4b 0x19826d7c13509b9 0x104a5e0c6391782 0x16644014db1860e)) (q (w 0x248c61d48038c8e 0x16ea61dc5771316 0x1a419845bb8466 0x31343a2865705d2) (w 0xf5c2a38381094e 0x104400189a70826 0x2e7c17f898b14ce 0xdac31a4a6791e2)))))) (q (q (q (q (q (w 0x36d6278825c9b67 0x2a9a6dbc1f30341 0x19a435f4247848e 0x2ddc13146bf8436) (w 0x2b7a205c5d10816 0x224e24e88931846 0x21ba553c2b91041 0x2b7e45b8d0b0762)) (q (w 0x2dde45b83b11a15 0x145a578c58d15e1 0x332c1ff4c238a66 0x275e4eb83ee9a17) (w 0x295a485c6431215 0x19244644a5782ca 0x16745e44db9914e 0x1b4449187a50c7a))) (q (q (w 0x8c412584530d8e 0x12cc50c44538c06 0x12cc62384d89433 0xf3405386e2988f) (w 0x136409081250802 0x311c66584ad07ba 0x3272053c2f505e2 0x4bc26146e38a56)) (q (w 0x62c6718248988f 0x146451485168317 0x1a444c38d809453 0x36066c485ac99c7) (w 0xb026ddc4751901 0x51c2f442c183fa 0x4e44154dbd828a 0x1b44334dbf9052)))) (q (q (q (w 0x15b45ad4dc18f82 0x2d6c09c87ba9b87 0xe2400c83169b8b 0xd4c16e8c6c9b8f) (w 0x323c3dd8019003a 0x12bc07d47bb8786 0x31b62558dba81f7 0x19026e4c4b1107d)) (q (w 0xfca6e5c49f0afa 0x1a4c05f80e5004e 0x9e3a889450eb6 0x37a668c52519a1) (w 0x142a011c0e30046 0x273a6e6c173060e 0x273e096820d0536 0x373e14d82931915))) (q (q (w 0x196c57d80230cc9 0x374637386eb11ea 0x1d3c07180930985 0x38a049cb2d0d12) (w 0x2bec13380231b26 0x2e343ad8a9f0d26 0xe14049849b0686 0xa6c1498209146e)) (q (w 0x24e60582cd059e 0x38c5c680471945 0x2bec133849b0046 0x23d4596865b1296) (w 0x24c37386eb0dde 0x2cdc51b40939816 0x194431b4209981a 0x13dc01b81a0971b))))) (q (q (q (q (w 0x139c6114d9382b6 0x11fc1ff4c238bd6 0x14e45794dd39996 0x1aee06886ba95e7) (w 0x375616f82e10841 0x1c6a6ebc64918d5 0x376622c8463169a 0x15861c287730ac1)) (q (w 0x13da6edc49d070d 0x2fac5d04ddd8a66 0x181c3028c8897d7 0xf2e17f83ca9bbf) (w 0x2e82399c12b0e65 0x25da5d0c575092a 0x51c28e49778462 0x14f41224de18286))) (q (q (w 0x378e10a8716848b 0x32ae2f585331955 0x2ee26f2c5630ecd 0x5c6074de78786) (w 0x1362607c1470286 0xd6c6b24de98906 0x11a61af84689acb 0x13d2397c72f0949)) (q (w 0x13e26f5c1470282 0x158c27c4ded8ada 0xfba6f7c1470282 0xe2418b4df187aa) (w 0x51c0a089149be7 0x85c4fb8788922b 0x240c5e14df580e2 0x30e410885cb053e)))) (q (q (q (w 0xb3457d8907169e 0x1b6434787af19ae 0x4b43f987db0dda 0x15043fe4df78572) (w 0x15540a3814109ea 0x1f4c6fb87830b4e 0x4b41d885771bea 0x36b464e4df58a4a)) (q (w 0x36b41058df49b5b 0x149409682b90aee 0x13d448a85729beb 0x2aa419782ce9bef) (w 0x36b2197c12d042a 0x12744024de39bc6 0x1d246fa88049bf3 0x37d600b801b0022))) (q (q (w 0x14ec17c832f0e2d 0x4400d85190a42 0xcbe0a38143002e 0x6c291853b1bc5) (w 0x378e09680170022 0x15d46f18a5f1bc1 0x1d042f68df5065e 0x4400d85991bf2)) (q (w 0x37863fe81b1002e 0xcbc2ba86411009 0x2f84402432f8bd6 0x1d3c491832f0e92) (w 0x4400d8de10986 0x1ff409683b1002e 0x378615c8804865f 0x6b46fb432f865e)))))))) (q (q (q (q (q (q (q (w 0x1f5a6f1c1470282 0xd3c3094bb39766 0x6dc2f680391b7a 0x155c4714df587b6) (w 0x174c3eb4df785ce 0x5040a280b50182 0x98c4af8cd68ba7 0xcbe19787e092bf)) (q (w 0x184a393c7270821 0x36f40db8df50956 0x136a6dec5ed07b6 0x16646554df586c6) (w 0x50e0d881470286 0x43427280831975 0x197422c801f026e 0x35414c80c10d96))) (q (q (w 0x6b42cc8759055e 0x1fb40db81470282 0x1d743f28801065e 0x6de00d80170022) (w 0xbdc1b68361013d 0x13941b2809e855f 0x4dc15784f90ae6 0x27f40b5870c9977)) (q (w 0x50c3a487330dd6 0x7c3ae82150a46 0x8b403c87171976 0x1fb40d88de30a82) (w 0x6b40a08147065e 0x5c008801b0b32 0x2d40b586289bf3 0x4ac6fc828f04ba)))) (q (q (q (w 0x5140db8cbb003e 0x50c3a481470282 0x8b419787ed0eba 0x85403c81ad0362) (w 0x16646f185410e2e 0x6de00b80110036 0x51414782991765 0x120c26d41458282)) (q (w 0x7c24a81350bf2 0x20143f48709070e 0x8540db84331b7a 0x378c3ae85410e2e) (w 0x1d2419787ed0b32 0x5c008801b0286 0x2f4c12c833c836f 0x36ac26d4bb38c8a))) (q (q (w 0x296c07e88050fd2 0x1d245e9833d0a82 0x5c008801b0286 0x6dc24084330c8a) (w 0x2ecc136832f0fda 0x1f8419787ed036e 0x16a44b289068fc3 0x20142aa85770572)) (q (w 0x1d244c486370c02 0x1c5c10a85230286 0x10c42f685ff0a82 0x1f843f281390e82) (w 0x5c008801b0c8a 0x6dc19787ed0912 0x13e41b283529313 0x4dc15787d109c2))))) (q (q (q (q (w 0x51e0a381410022 0x52c0b389790f1d 0x2d2c314804b0d16 0x7c0958a6b0dc2) (w 0x12244c4828f028e 0x1c5c1168079042a 0x16643ac85410eba 0x1fcc3ed81b1035a)) (q (w 0x31b42e981430e92 0x10c42f685ff0a46 0x1f843f281390e82 0x191400b801b0022) (w 0x7e0db832f0fda 0x241c2aa85771269 0x12243008637100a 0x148c3a4899b0556))) (q (q (w 0x19146f085ed0bfe 0x1f9409c87410862 0x1c5c10a81430fc2 0x1fb40db801f04d6) (w 0x5c008801b065e 0x50e23984da803f 0x51e10c812b05a1 0x21720d6c4830d75)) (q (w 0x5c00d8011003e 0x6c652a8a4e803f 0x3820dbc0710eb9 0x10c4210422d808e) (w 0x14843a442af8bda 0xabc42e432f82c6 0x7c17082df0962 0xd4c0968ca086a7)))) (q (q (q (w 0x7c1a3834d06a2 0x148622f861c86a7 0x174e489829b0c71 0x308a314c23118b5) (w 0x15d419746bb8aea 0xb8c5758acd17c2 0x1b9c491801f05be 0x38a197c2b9059e)) (q (w 0xb3c375865b036e 0x1c7c15c8353042a 0x38c0118980836f 0x196c4838d6104ce) (w 0x172c11c88f51246 0xb3c4af86e70dd6 0x18c6a6478f8572 0x38c0118afb04c6))) (q (q (w 0x1d623edc65b0dae 0x10bc38d88fb04d6 0xd4c00f84951baa 0x1c5c38f82b90bda) (w 0x14ec28b47e1836e 0x19045f085750e92 0x1fce00f82df05c6 0x1fcc3d687db1a51)) (q (w 0x1f8419782110416 0x17b415c81b70e2e 0xd341a882d30dca 0x1c7c1a9801f068e) (w 0x119c6fb41b790ba 0x2e405f8660865f 0x1f8624183fe86a7 0x165238cc01f0e31)))))) (q (q (q (q (q (w 0x1fce28e851703f2 0x33ea49ac42f0805 0x260636c8a9f0eca 0x1fca4c4c0711991) (w 0x15cc27c499b8a66 0x29ae6a5871694ab 0x25b2566c533172d 0x2d2e232845d0936)) (q (w 0x14942958a6b0e91 0x29ae38c801f05ba 0xb7c5d9c2e31599 0x316e2f5801f04d6) (w 0x1d241358d6b0e2d 0x6dc5ad8a6b18b6 0xd441a683470e32 0x58452a4a6b803e))) (q (q (w 0x13e40e78a6094ab 0x14cc4fd41cf83ae 0xfc40b6824a89f3 0x5245478d3682db) (w 0x30c0e7818b08b2 0xb44094816d016a 0x23f43b28299042a 0x1bc435786d1128a)) (q (w 0x6f439c87310e6a 0x1c5c52a82ff18a2 0x148c29985410e92 0x1b94171859913f6) (w 0x1d641e882dd05a6 0x4e438e871914d6 0xd1c1a681b716b6 0x1f82061c01f06a2)))) (q (q (q (w 0xb8416e816d8866 0x30e061871b003e 0x376c3a485eb1335 0xb7c17185990e3e) (w 0x30c65081b716b6 0x7c1a88347069a 0x2f3a061c85d0e32 0x1724208418b8956)) (q (w 0x2d6431c82ce836f 0x1bbc65282930536 0x208403880e30d22 0x36ca0dec26b10f2) (w 0x195a0e7c5dd06d2 0x24740054719816e 0x23ba005c00315f6 0x34e2393c3d10e4e))) (q (q (w 0x2c523f0c97911fa 0x2d2a4cdc3bd0786 0x131426181df0566 0x246a52ac2d1059a) (w 0x246e2008407183a 0x642530c1591075 0xbec4754a6b95b6 0x119426248eb8936)) (q (w 0x1af456dc3a9151f 0x1a4c605875b11d6 0x101446880e3037a 0x21e443188c30bf6) (w 0x10bc44d84331152 0x4b4410887900e2 0x2bc20dec4331152 0x31d438f4b4b861a))))) (q (q (q (q (w 0x112c66589f5096e 0x57c20184e90bd2 0x226c4b18b7d07b6 0x1f3c0988d8c983b) (w 0x131426083b3092a 0x332c34980ef0eb6 0x112c07186131796 0xfdc43c85e900e2)) (q (w 0x13a622c882109d2 0xbe46b4852910f1 0x6445a8091073a 0x16dc2d985650fce) (w 0x24dc279871f092a 0xf3c2f183df07ba 0x208422c84e90806 0x22d46bc8bfe8123))) (q (q (w 0x38c34488f118a2 0xf74178887900e2 0x2442008407079e 0x193c60e882102be) (w 0x94c12d84b90bf2 0x22d46b588788123 0x17fc2918c6909d3 0x148c63584e89797)) (q (w 0x307441080910bfe 0x4f2048c25304b6 0x4f60d581cb03a6 0x327c0e5cd7710f1) (w 0x96c60e88210122 0x854371409184a6 0x31ac3c18575156a 0x38c45a868f17fe)))) (q (q (q (w 0x185441080711aee 0x96c60e809110f2 0x222c41d81bd04a6 0x24609688cf14c2) (w 0x3c4665899b1889 0x120c0688407020e 0x13a6094812b0f9e 0x232a371c07114d5)) (q (w 0x226c5e586e3042a 0x148c0a484ef07b6 0x96c2fc85f310f2 0x327a277c4e91042) (w 0x13622f9c9631aee 0x45c0e880851336 0x43420380a701e2 0xac40998483020e))) (q (q (w 0x64435586ed059e 0x192446582150a56 0x1c412d85f314fa 0x22a427484ef10f2) (w 0x208412b81bd0122 0x524402883b14c2 0x19ca042c88b119e 0x8c4392409182d6)) (q (w 0x6f60208aba822f 0x74604f838f0129 0x13a65068abf01c5 0x13be29e856509e5) (w 0x2f02371c29912dd 0x303406f8023016e 0x1ba436a868b0f4a 0x1b8c50687e10da2))))))) (q (q (q (q (q (w 0x230c4ba88d10532 0x1164118814910c6 0x2182392c5d90802 0x8c42fa8725016a) (w 0x21822fac149193e 0xb6a392c1490462 0x84465786ed0ab6 0xb6e1d883cb1226)) (q (w 0x156e4d386c71419 0x258e24d83a10ced 0x2344031829909d1 0x16fc3ba85630cae) (w 0x232c43185750b12 0x5cc11a80e28b13 0x3544468423580c6 0x1dd6402845908ca))) (q (q (w 0x1d6c530c6d11419 0x19dc6578775098a 0x34fc2ad84e90652 0xbfc4b188c30b12) (w 0x8c411a8a750cc2 0x143a194c8cb10c6 0x257c2e6876503c2 0x2efc15b82690db2)) (q (w 0xb6c31c426982e2 0x34fc19489a50a4a 0x8d43308a7504d2 0x8c443188c305fe) (w 0x1b1c6498a0885b7 0x13a450682b700c6 0x131c46882990dc6 0x66444d82db116a)))) (q (q (q (w 0x29f452d88a910f2 0x1c9405b80bd0a82 0x52443185f50462 0x1f3a16dc1810486) (w 0x1384256899b0256 0x22a4219812909b6 0x4b44548483025a 0x149453342db85b6)) (q (w 0x15c1e183948653 0x27746558d670caa 0x22a419488b509ce 0x46c194c4091196) (w 0x21c404e84d91136 0x22a421988790906 0x21c0da81228237 0x3c420080c90e3e))) (q (q (w 0x46c265899b07ba 0x1c2c0c9819b0332 0x283436386cd11ea 0x19140de88d10532) (w 0x1f3c21984830c92 0x4a4096812b1152 0x62c44d41b58292 0x29c052871f0652)) (q (w 0x266c1ee83ff0802 0x1924219880509a2 0x21e408d88a9026a 0x1f3c45481350c92) (w 0xac438586e9028e 0x25bc36386cd12f2 0x6642f88231141a 0x6d40a481930336))))) (q (q (q (q (w 0x234414c86491196 0x56c16d88a90c8a 0x46e1ed8934814f 0x6f606b80d90e3d) (w 0x1cc5e485c918a1 0x19ec10781c3156a 0x198432b8bc11226 0xca605b85711926)) (q (w 0x37c071802305a2 0x1a4437487a504ca 0x25e436888f511e2 0xadc50686c70d9e) (w 0x230c0de889b134a 0xca21cac23110c6 0x99406f80e30046 0x1b1c47888f50462))) (q (q (w 0x1b443d286cf0d22 0x1ba416682d103be 0x218c4618a0d12f2 0x332c24683fe8653) (w 0x1f8c25b84b5162a 0xca444d842f07b6 0x6d40c08149072a 0x21428a815b05b6)) (q (w 0x332a194c8cf1116 0x26341ff8395896e 0x10bc1ed81bd0fc6 0x2f45b141bd891e) (w 0x8d44308269016e 0x22d443c823105fe 0x23440de889b098e 0x29c0ad83290532)))) (w 0x218c46182db036a 0x145412188cf0292 0x42c88b010a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67),(3,9445872508950059229346),(4,77380587638373575728373922),(5,11437359662154890919940),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,1335409),(17,18790744069),(19,1589821251701178373),(21,761166618121920597),(23,130868728892618215167950853),(28,9187514498681872752846),(33,7231862348606625349765),(38,1121523314164293729),(39,9076843046387410083975),(45,7305658333200229924999),(47,153933775511559),(50,89464347903039054343880711),(53,34088082022417),(55,8892253978219376681096),(66,11073994836),(72,170431214952489),(73,309517049934625056153189744657),(75,7674566190327542120583),(80,155035032051733),(81,15237379927543069704211),(85,594278926303732231058777817224),(87,75566940541929766276989083),(88,117661972979867),(89,7748447760357436604563),(93,1139537711398051893),(97,80273342496881),(115,1108005919353659542),(117,216060075130907),(122,9224371956933029675195),(123,508960090381336593),(124,74357129229057803783684231),(125,77379554463065167384281233),(127,21542207496),(128,6235476935654773530676),(136,1004423675800354956),(137,7674638251220450508936),(138,8301732974134400450693),(139,328791912607940628),(141,1121514519011033236),(156,16979255381),(157,4612122914324513988628),(158,9445818460808271995045),(159,140754468946125),(161,77379554490088964776173728),(162,117108928127037),(163,175929444237329),(166,11363433067675876753413),(167,1315079681447624741),(168,1315075283132653572),(169,1315079681447600132),(176,810742502202318980),(182,1121520016569286852),(186,10847144907794660253702),(191,1121523314164293758),(194,9076798003793396162710),(195,11438242367683734872096),(196,32988570320904),(197,74357239927539943622721671),(198,307041168527758110209656340521),(207,999896434793955470),(212,1806001728584532012),(214,123709488275637),(215,1040433780048076967),(216,77379554481079015601078406),(219,188024743452742),(220,1153045214564942032),(221,102266259734690),(229,69276145475625),(231,1139535514053419196),(232,7637744768020833730696),(235,1067474069577007252),(241,170427658133519),(242,15089936610131060293671),(243,169330495365156),(244,7748786679091591283086777245089855),(245,128452426897000134244352014),(247,116562259910788),(248,4564057206446336809721012212007047),(253,7047444454062500708488),(256,4239536171769933726358021562695822),(260,980563370873363782899528482848),(263,175925887344657),(267,13577312605488242360361),(272,8892168410377017901201),(277,10920940906132697063460),(278,153934245298183),(282,463910897149280263),(288,102266662445202),(290,75264524619575474135564420),(291,4169401049959086071849),(304,170428463538214),(308,3800466176181476409391),(316,126035017979635242799349786),(319,1135011022027194523),(324,9076770979996205965462),(325,1108009767241474203),(335,37480611392548597437677612),(338,38386863039906499495460884),(340,1139514621721690274),(343,9187491980683735875782),(350,314468809833471633322033012780),(352,16040583354),(361,80273342496835),(363,262474421489161483201370275844),(364,32039670540121858879045636),(366,887298196832829572),(367,896305396087570564),(368,950348591616016516),(369,124804368744580),(374,136354543165644),(375,1459212463857246212),(379,116561924366468),(388,262474119257666047147497807878),(389,12027736550504854511622),(394,13614165527149926465544),(395,126457663250566),(396,589328980125787105439928926342),(399,1139540463332327612),(407,114860497212371975625351241),(412,20804788274),(414,9445872513349314060476),(416,20804788277),(417,15053020595190753755202),(419,923326993851793540),(421,421967749342159459622588177011004198264836),(422,932334193106534532),(424,986377388634980484),(425,1824004582758588422),(430,15385147574503101579341),(435,77380587498728999716487330),(442,20804427814),(445,115465402853049207104331808),(447,15237582624165011775561),(449,572025878327296032),(450,1842030525603495980),(451,4685981958111276752969),(458,1004422578101199045),(475,7748766872050630666602952947908646),(485,34155954870293305093595168),(499,981902380739747986),(501,1896242498112847879),(514,140754468642997),(517,33249297426092628151787582),(522,15680241429891399680048),(529,999917878962077846),(532,3121521),(543,1531276106215890964),(546,126035128804232467466305562),(552,139104395993269),(553,38388006967723750465118228),(554,175933739221052),(564,269902968640626434002379194434),(566,9445872508950931644485),(596,311992929939422362203222278210),(611,139103724535895),(626,138554573168781),(628,270245117116547080),(629,65894242622850078675615876),(630,176477454991367),(631,1121528813534683332),(636,76171514195261264693395652),(645,468430991934406694),(648,32988570320916),(649,972895731307806868),(650,1376309),(653,1071984270166769830),(655,9445872513350387859624),(656,14020088513048997437500),(678,4686036006804967202857),(679,15238055566999756218455),(680,170436315299878),(681,38388006967746290587762736),(687,1639371844329504812),(688,37480722275684918933962796),(692,77380587593332631719747760),(693,9445872508950931685538),(696,1540401502701559815),(697,1135039063399170220),(707,1010191112170163810792387452994),(709,175932665479228),(714,131957436039342),(715,131407076245678),(717,15827743314989084311569),(722,1441214007326662688),(728,508960090515554321),(730,2576170584952838601561957374214188),(733,93089723346285693870686214),(745,122113314260296803700695072),(747,53332622835720),(761,1121532105357598761),(773,572013783833526319),(777,138555311210682),(785,1441220606745362485),(788,68723637919776),(790,1139547611097366716),(796,222108462866476),(809,462804790350056340991316879557594156417028),(810,7674633757517434462344),(812,20737048614),(813,3449113),(814,508946894093975569),(815,1020088284738206932730942390277),(816,1823994134176776196),(817,21542207508),(818,1842008532686258180),(819,65592084914381524554621062),(820,1751958533056086060),(821,15385147558008749203476),(822,11879637126),(823,2548009),(824,1769972931565568044),(825,20804182054),(826,153937332576288),(827,3579091736498750930976),(828,178284826525543290864759021572),(830,3252489),(831,3318029),(832,124826092160020613624643610),(833,3252501),(835,1540401503171960870),(838,990909028627644563),(840,3514649),(841,3547417),(842,3219739),(843,3318043),(844,1747420847360221188),(845,3252517),(848,3252519),(849,136354543149262),(852,8523404687681584226503),(853,3481897),(855,3547433),(856,14352044320389790793794),(857,14499618272979467206722),(858,5192923330552536308345291024965794),(859,20605326109423714648438051064443904066),(860,5192893617573409693003521182269524),(861,136904701427823),(862,14942340130748496445506),(863,277330607474187983474303238160),(865,178677753569324),(866,123616797346970017514979344),(868,1044959372122824868),(869,68725651447861),(872,3547445),(873,139102718173331),(875,3449143),(878,7674638263316085088398),(879,56494705102122083274512523221138948116),(880,153936526999569),(882,80273342496875),(888,3547457),(889,3252549),(890,8892407117650882560162),(891,9076838537839242788999),(892,1639378441399410732),(893,1400689311288639550),(895,1153060607593439420),(896,3318087),(900,38387564200843729929895953),(901,3481929),(902,10920940906132697063462),(904,139099563647088),(905,3318111),(906,14610298737421724516418),(907,756685010740740136),(908,14499438108649581494276),(909,954843394345042004),(910,1134987379439861884),(911,80273342496894),(915,391859901523525685),(917,116561924366501),(919,262472306053458114634320543810),(921,175925887311889),(923,3837283095438514454536),(925,1080944183911415920),(926,119688268305299409180672066),(927,1842034377115516977),(928,963850593599782998),(931,1580821747216007212),(932,1035908187637710950),(933,1008886589873487968),(939,170979897262150),(940,810728206269186100),(942,80273342496840),(943,38387564205356127059689510),(945,3449191),(946,3481959),(947,132506990731428),(955,4169450589554852831249),(961,3481969),(962,309519165997544756919897989124),(965,227056332455986),(966,51177427936563469212387987540404125700),(967,314470925711887852458119331872),(968,136354073264332),(969,6247192628587798602510839897538566),(970,1139534415213011092),(971,572025878461734974),(972,1035926876180766772),(974,270245118056071188),(975,188022797295635),(979,1126036811544150194),(980,8855473082259450224692),(986,572008835561726014),(989,626465669999504546960073957460),(990,69823657410009289765077124),(1000,9445746396616225054880),(1002,9335137996365679403184),(1004,1013422626436186257),(1005,1042377552306031885563141128224),(1006,62127306424337),(1007,9298267022916855431323),(1008,15385147558008749203492),(1009,1121518367436087446),(1011,9187550532977523703905),(1013,2515281262251981731508037960171586),(1015,1153058410315260120),(1017,74357793388417197140459718),(1018,1585329197751697481),(1019,12544348973408069525524),(1021,9445872495206566863053),(1023,15053034108739421585474),(1025,1139543211977121961),(1029,30830486416546749686530052),(1036,14093884496543895789647),(1042,99136086640987943144554504),(1049,69827377741911),(1055,1153060607929073880),(1057,3394583752916426981384),(1059,15384967400829514850324),(1061,77380587498732848208527522),(1063,9187514495383337353363),(1064,131957436039345),(1065,1139547611097522392),(1066,1720444883154198590),(1068,123314603042287727034376258),(1070,136349240836228),(1072,238718270457511956),(1074,1441214007192395808),(1089,572025879736934453),(1097,69825901371479),(1104,33853944816841031409844268),(1110,153937332297736),(1116,210015244632123),(1118,13577312602189103489072),(1120,111225861386504544165945392),(1122,262472305979671137240172052546),(1129,12618036868861838114889),(1130,12618036870511105556559),(1131,1139548160517644349),(1132,609139043437913678975786860679),(1133,23689691156),(1134,4612122919273994035232),(1135,1720444885033271358),(1136,188022797295701),(1137,114860497212369227316109380),(1138,12618973635726742839358),(1139,7464233777429549249599166499799088),(1140,423386198426517524),(1141,3579060206902842753032),(1142,1387155418501308469),(1143,169330495422517),(1144,3383639),(1145,4169428084752600719427),(1146,3383607),(1147,2547993),(1148,34088417493012),(1149,46733405364256),(1150,3416445),(1151,37783101264009320020279328),(1152,923346238124015764),(1153,1261048031395184645),(1154,1071984270166614182),(1155,14093884496544566927422),(1156,1153060609606951132),(1157,9335174030110903410785),(1158,77380144848956865694212241),(1159,20804755518),(1160,27717001310),(1161,14906410425567597264928),(1162,15570935971),(1163,3468379732013882802196),(1164,3837283095438648672264),(1165,77380587629354832205881492),(1166,20804255797),(1167,1531274456680013844),(1168,972894631594008597),(1169,3383679),(1170,3137917),(1171,314474553079800153585719410768),(1172,1067452076055724084),(1173,990910679572709509),(1174,1153060609405583580),(1175,9445746394417134698656),(1176,3800443658184346378260),(1177,563012082002665504),(1179,3579091739247999860768),(1180,3137889),(1181,1724931989905735712),(1182,122113314269300151577575456),(1183,3121461),(1184,9335174032859749687509),(1185,37480722203628425615786028),(1186,3416405),(1187,29319919527918515347783700),(1188,29319919527919614859722784),(1189,3514721),(1190,990912327162527892),(1191,609138438975003871652071751730),(1192,262470492369558262365773406226),(1193,9335043388883439091857),(1194,1896066026362781764),(1195,14094852773213029253207),(1196,999887088206897294),(1197,210015244730462),(1198,3137857),(1200,571984643688284192),(1201,3579060206902843064352),(1202,3137905),(1203,71939646596776409689276550),(1204,1153060609002799292),(1205,15200626076827186176032),(1206,262470492037476332793191841836),(1207,2287666510258040504352),(1208,1153060609606779061),(1209,923346238124064922),(1210,1139529467276443796),(1211,34088887427092),(1212,3416373),(1213,1153060609002676412),(1214,1153058409375654104),(1215,1535760461839237140),(1216,93998668456996079970009126),(1217,29319845709414273399390228),(1218,10920981438529343397926),(1219,3514709),(1220,1261054629807300649),(1221,3383655),(1222,16980336855),(1223,9335137999664684212432),(1224,9335052421375286984858),(1225,9445872508952140120240),(1226,2793753),(1227,3023129),(1228,1819512527466643500),(1229,1013429776952729726),(1230,13208364209916567248966),(1231,38387896215219308503482400),(1232,38388006967746290587664416),(1233,76171182117836391183908996),(1235,15237506058024617959494),(1236,1391681012522254396),(1237,1445688469291941908),(1238,38387453493361538668937248),(1239,8892267488468502978696),(1240,238052790648870),(1241,138555311251631),(1242,7748497017140850126479068299509812),(1243,3121463),(1244,4686035995257209241638),(1245,127558517137613),(1246,170432825565222),(1247,92368641335345),(1248,106389641590200916993515552),(1249,34088081997856),(1250,1139548159443697837),(1251,170432825540646),(1252,123314344747336099095494722),(1253,571990141380640800),(1254,4686035995257343541280),(1255,37782769222598398914625544),(1256,3137895),(1257,9076816018191502762162),(1258,1400688211777126460),(1259,102770058275970783923052564),(1260,999903580948381729),(1261,2271904730338006202848682145497134),(1262,136904701427878),(1263,1044959372659425413),(1264,1474601),(1265,12080111668),(1266,3449175),(1267,4686035992510108131401),(1268,1724930340168548422),(1269,68725986992181),(1270,3449161),(1271,36558131129543863999969552932295409672),(1272,3137847),(1273,12101573063096723341353),(1274,14429888659),(1275,29058400264),(1276,12101960436988187844616),(1277,9298240004618700030148),(1278,3449129),(1279,74357239914028594649227462),(1280,999903580948422798),(1281,37783433305411993916112928),(1282,37783433305410893599178784),(1283,1855551774141546556),(1285,76171182117836391251017861),(1286,169328817643556),(1287,1878069772278399036),(1288,1130525566757953671),(1289,188022327394355),(1290,2793801),(1291,1126021967399051474),(1292,8302025743848468381841),(1293,1139538264241840292),(1294,34087410860040),(1295,12544222866021097775172),(1296,170428463489062),(1297,139100905914530),(1298,999894785526513806),(1299,95668787273862),(1300,74357719601440902301991080),(1301,1724931989905834064),(1302,3121495),(1303,3514711),(1304,2810167),(1305,208915598762037),(1306,391858252256002086),(1307,1783483730447679532),(1308,9335160511064878760114),(1309,9187541525227841986773),(1310,77380440041898041254002900),(1311,328796860410282016),(1312,277331515939624790701357154348),(1313,9076811514592278274246),(1314,1711437685778513980),(1315,37782916796576829731733536),(1316,16712016052),(1317,194067963543584),(1318,936845489248239752),(1319,117661570228358),(1320,37783433354950489835978772),(1321,153936526999559),(1322,479170744280076426255796122605866929455136),(1323,262463237744544753136515039236),(1324,2287666510258040471572),(1325,1153058409375523029),(1326,12987016787981905764384),(1327,131957435981998),(1328,238048294379556),(1329,314470321470415540720478142508),(1330,4612235516959716245536),(1332,423386199231971366),(1333,3837138962656105070600),(1334,1010197459362789713817104908354),(1335,279807698323500495343442067494),(1336,9335047913926496157736),(1337,1711436586065731629),(1338,1787965337157812228),(1339,3514697),(1340,7748766872050630666602952947974206),(1341,77380144799408473029337248),(1342,9445854497302006997205),(1343,9445746394416664912032),(1344,108210298332288151586324518),(1345,9445746396066469306528),(1346,36875853429412795251048468),(1347,9076816018191838306482),(1348,1126004373065261234),(1349,8707908162161353261224),(1350,76472675441738631538278548),(1351,12987070831176628936736),(1352,1531305793096949828),(1353,20804788262),(1354,170435576922150),(1355,1139547610023706840),(1356,1387155418031472676),(1357,77380587633869977779191989),(1358,277332120402588641210264829996),(1359,3547447),(1360,279807698175895012607363776544),(1361,227055460081702),(1362,1315111018065862660),(1363,11274805288),(1364,12101573072442572193833),(1365,1711498158918287452),(1366,18791276552),(1367,153942432579592),(1368,103915996954786),(1369,1139547610426384600),(1370,1157562001888608368),(1371,8855473099851636269140),(1372,77380587498732848476881044),(1374,1076487318427402390),(1375,2531609),(1376,1035945576267300947),(1377,69825498619957),(1378,2695449),(1379,180871810416648),(1380,1139538264241578148),(1381,1080981565830127687),(1382,75264709109550703250309254),(1383,309517049676330112222436499502),(1384,4990069519723467428909853051265186),(1385,153936527171616),(1386,92368641007625),(1387,3579082725447983857672),(1388,10331311680750745100320),(1389,12987070831176427577376),(1390,609138741206458775317888958598),(1391,1657456611449176161),(1392,38388006954232195318456352),(1393,13208377720165357969481),(1394,131956831232041),(1395,414377900465455124),(1396,1080943083862237225),(1397,4685968442362444513312),(1398,111225861386506744800010288),(1399,8781650092566125265041),(1400,9076883579334148350150),(1401,626473529050466815860102471842),(1402,1720444885033402430),(1403,38388006895683750760792096),(1404,4685909893919564873760),(1405,20804255763),(1406,12987079838376621940768),(1407,20804427838),(1408,8560307184677793996933),(1409,13208337187768711561257),(1410,9335115471767049961634),(1411,990910679573217461),(1412,1139529467276443829),(1413,8117540287063797440645),(1414,136354408882380),(1415,74962477587087005037723798),(1416,7674638256168252801157),(1417,1720545490481061935),(1418,119860593524862),(1419,95119098388615),(1420,12987016787981436035104),(1421,3137817),(1422,12987070831176964505632),(1423,208924121587772),(1424,990910679573217301),(1425,208915598762076),(1426,1711436584052031547),(1427,136353871487108),(1428,1720444884831576111),(1429,1080990362929848399),(1430,227055460081726),(1431,1139542110049312935),(1432,9335133486711153532949),(1433,33249297426088229769650238),(1434,114859759342597480693211168),(1435,208915598639163),(1436,1261054627659644933),(1437,960756323050508946464439754796),(1438,20605184100368234123130393486312914948),(1439,990910129817288852),(1440,1441221708136013856),(1441,108312969494662),(1442,131956831748201),(1443,153934379614215),(1444,940944446718709459338985570348),(1445,9076883579334148415695),(1446,990910129817288885),(1447,1720444884026376251),(1448,8892262985418631422092),(1449,1085494518219399313),(1450,990912329042010260),(1451,23689691144),(1452,1819512527466668073),(1453,981902380337037398),(1454,31434358922440823179313160),(1455,1711471770773463132),(1456,1441214007326769193),(1458,10920940922624901677064),(1459,136904701427751),(1460,7674638256168252850309),(1461,122113314206249756928679968),(1462,1153060609002537147),(1463,122113314269304002955354144),(1464,279249567323684872),(1465,2793783),(1466,8117526762517664243845),(1467,13577884560991651110985),(1468,122408425186410819356295234),(1469,119688342092277903713206338),(1470,1121517267924459668),(1471,1720563082667499607),(1472,1860118046267129918),(1473,121510263562405),(1474,3837138962656239288328),(1475,990912329042010308),(1476,1080987069898653895),(1477,12987070831177568526368),(1478,76473708756679523212951740),(1479,3579091732647238598664),(1480,1711436585126060123),(1481,69823015329840),(1482,7859123705255805616180),(1483,74357498236005667501834374),(1484,69825498636336),(1485,138555311235258),(1486,32988905865236),(1487,1540287703248609299),(1488,1720506464261365885),(1489,8117490733720645304465),(1490,8892267488468502978700),(1491,6493974569610130817159),(1492,136904700387367),(1493,1044962121438535813),(1494,8276094665860639745236720700375072),(1495,131957436063918),(1496,15053002578593220976646),(1497,616568497025313243742816223364),(1498,7768326305024339494601952006914054),(1499,1013431976714764496),(1500,1013431976446263501),(1501,6653437518339196800118881595760708),(1502,12101960372664677203976),(1503,170431214927919),(1505,51509735027119074660946957828498800644),(1506,1085497816552874116),(1507,75264709141079201391853694),(1508,1711436586065690677),(1510,12987016787982040137801),(1511,9076798002144061571207),(1512,262470492295739760873408970758),(1513,9445872513349314060436),(1514,1544804499364626494),(1515,1002765588071216758497387053122),(1516,124255820685381),(1517,609136020532996765652402487430),(1518,93392729681549981940858900),(1519,1585320401322975249),(1520,14093884491596093440062),(1521,279807698175895011507852148768),(1522,1108013067185234055),(1523,1085495068713197741),(1524,27717001269),(1525,7748497032860723172618638864425054),(1526,170428396429350),(1527,2576145827664243249198766473297964),(1528,136905037242564),(1529,136904701165639),(1530,9076770979996407218326),(1531,815243901531111464),(1532,7859128219301800099880),(1533,1153060607593504956),(1534,13577600837514064396392),(1535,136905171460193),(1536,56826646987983072070380302455825514500),(1537,14130714927699797540944),(1538,38387564205347329960124424),(1539,9445872506202488479932),(1540,176477455401030),(1541,563003285842878496),(1542,14020966716625668907040),(1543,1108013067185864867),(1544,954875284410507429),(1545,1126035162276708530),(1546,169328817643540),(1547,13209264929842041069615),(1548,990910679573217413),(1549,18791276564),(1551,1139538264241643693),(1552,990910679572709523),(1553,136905171460294),(1554,572024229797994543),(1555,9335097460669155811461),(1556,136904700715105),(1557,4612163447822349778997),(1558,5213195836635836802242191876997288),(1559,170982581944430),(1560,999917878962151559),(1561,1044959372592316565),(1562,8302034753247350751377),(1563,8117414157682969051276),(1564,14093884498193834369086),(1565,1022576860013929463193266626622),(1566,16644177929),(1567,210015244755038),(1568,11474352243242302980149),(1569,1121523314097201287),(1571,1585320401457250321),(1572,1139548160853287132),(1573,18791079953),(1574,311992929976338370547801489474),(1575,4649011904371877331020),(1576,1540287703248683081),(1577,972894631594926228),(1578,1080943081916342345),(1579,1139548160517742780),(1580,34088887402528),(1582,15385395272484083482706),(1583,1121528813937500375),(1584,75264192600716641195188359),(1585,9445818456959444689056),(1586,572019278640160788),(1587,1139543212446990500),(1588,1153058409979633880),(1589,140754200355032),(1590,9445872500154771898583),(1591,61147003104704681136571173945312116802),(1592,31435281412784490321313800),(1593,13577312605488242302993),(1594,1121518367436087431),(1595,169333179981877),(1596,314473646385412920766806753312),(1597,1153058410315055273),(1598,1711436586065559597),(1599,1040455223477985427),(1600,1153045214564942040),(1601,1153045214430691536),(1602,8302034716959037333646),(1603,1135039063399170237),(1604,309519165997544756919495245870),(1605,2576128491667288936085707345477676),(1606,209461126332464),(1607,1013429776952729733),(1608,9335174030110970544343),(1609,252559716987521837668862312452),(1610,307041169708493863709275947074),(1611,262463237744553761983627837444),(1612,3136225748696426758176),(1613,1153060607593136290),(1614,111225344864159682557190192),(1615,136905774579814),(1616,1008926177124515936),(1617,262470492037476332790507159556),(1618,14906410421716219404320),(1619,15238406781248694181926),(1620,549710667369995814319500083332),(1621,9187559539626686660774),(1622,8560329705974398263431),(1623,119687567288493311217205314),(1624,13503521126143398363185),(1625,8744770122914773704864),(1626,115461677083684206663426110),(1627,14093884498193834369118),(1628,1441220607819104301),(1630,69826371133527),(1631,8707908162163501007045),(1632,9076870068535266394151),(1633,9076870068535266394247),(1634,111225344864159681416142893),(1635,13577312605488242360365),(1637,119861063303365),(1638,279808000370424893023302664236),(1639,1135039063399170225),(1640,99136086636478846428848196),(1641,116561924366485),(1642,74357498236005667501695111),(1643,175928370511920),(1644,12986944723789992796192),(1645,1540401502702059582),(1646,9187491977934352736390),(1647,1711436585126027349),(1648,1842030525804879918),(1649,15827783844637757161492),(1650,311994441502547770308997775426),(1651,846758103202111521),(1652,153936527171604),(1653,262474118076930293647676858374),(1654,11807303344999421444116),(1655,619045283798338812550239895698),(1656,1819524075560099884),(1657,945894393560867997995703517246),(1658,15385147574503235821645),(1659,120960776315013),(1660,13208422760010325221414),(1662,15975159623998274682921),(1663,2031679),(1664,12544200348022356475909),(1665,111225344837124888237309997),(1666,93700827863180148449271858),(1667,69825498636373),(1668,1711436585125773371),(1669,8117549295912521187534),(1670,210015244730478),(1671,74357498236005665488289863),(1672,76171182140351089174904980),(1673,423386198627844103),(1674,10920940892388331790341),(1675,123315119627687931564097602),(1676,1711436585126035507),(1677,13208364209916567142441),(1678,9445872508950931865769),(1679,132506990731460),(1680,74357793388417197140197542),(1681,139103120875733),(1682,2535563671855448907461402672087084),(1683,981897982156111924),(1684,119860593524808),(1685,2150173131189928839054456693186604),(1686,1135026966690889852),(1687,1035947774888738918),(1688,69825498636341),(1689,132506319167657),(1690,981897982156013608),(1691,1711436585126035509),(1693,127006747730084),(1694,1117019159009239113),(1695,1819512527668027438),(1696,1008905279020638229),(1697,1139543212446744740),(1698,1139543210030604452),(1699,1540278906820042759),(1700,49183545422634542865810058299454955538),(1703,77380587593326034985533609),(1705,9445872504003532390573),(1706,77380144799410672119685280),(1707,111225344837137533896097839),(1708,79173293514761),(1709,6641507992001781465140),(1710,1139548706112372898),(1711,1842018981268070406),(1712,14093884496544566591535),(1713,11363685274753373192237),(1714,12101532537847171063878),(1715,75264155684703894810968198),(1716,468430991934406697),(1718,103670075013913113367658534),(1719,1139538264241578153),(1720,9445872513350387900629),(1721,71939646596699983966371848),(1722,74357830281905344559308966),(1723,56630687899689),(1724,8892407130847169839230),(1725,1117016417277452433),(1726,77380144799410672119316625),(1727,1441221702901375008),(1728,11843318662559812943920),(1729,11474352243242302980116),(1730,77380144848956864553672879),(1731,609138741206458775317888958597),(1732,3023169),(1733,810742502202318983),(1735,262470492295739762522475110406),(1736,27917795378),(1737,8560307160485383684229),(1738,812186592599899358982828531782),(1739,626467785914823264191076696196),(1740,626467785914823264191076696199),(1741,53171412006152339592386521243465400352),(1742,1842008535035191302),(1743,4612122914325990211604),(1744,202864056565808),(1745,5050929127934815293999836757803145),(1746,14093884496543895502895),(1747,123709890871443),(1748,1153060607928680610),(1750,279807698175895001061283725344),(1751,9445746397716005126289),(1752,1540287703718486023),(1754,8744644003431160627348),(1755,72241877799447149084442760),(1756,9482761497890326970464),(1757,9445872500154973249752),(1759,1139528367697461300),(1760,116557896908809),(1761,9335119974269850337366),(1762,9335034403677772824780),(1763,1035947775090065607),(1764,1153060607929024727),(1765,14093884491595690663998),(1766,57181517570055),(1767,2576175536713622981926657091674158),(1768,15090882344062843879430),(1769,68010121106633660036661453),(1770,609133602681357510002217107588),(1771,1121528813870391512),(1772,4361203391989789400602839052197981),(1773,4685981958111478079561),(1774,1121523315976470692),(1775,37783470270965980770877486),(1778,139104396042404),(1779,1013431976446238865),(1780,8302034751048126169248),(1781,15839592611),(1782,1139534964297597092),(1783,139104395755683),(1784,1531274456545263635),(1785,126457864577158),(1786,77379554490087315038904480)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2596468 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x332a053c0d11115 0x1ef421384470722 0x10820dac5ef07b6 0x6f62f78517072e) (w 0x38a16dc07116c9 0x33545cb432980c6 0x123423d80128997 0x17bc18689fe8a1f)) (q (w 0x162604c87ce8ab7 0xc222f8c47f1aa9 0x17c10d430986fa 0x266433886610d82) (w 0x17e16882cd03be 0x416082827f0219 0x61213fc3a30d6d 0x192426b45f58956))) (q (q (w 0x139c6ee46578776 0x1ade25a8cca8cf7 0x1002371c47b0801 0x93a392c3df0196) (w 0x2f1a3bac1c1037e 0x335a431c4e7193e 0x2de44cc4871840a 0x14fc2e249359afe)) (q (w 0xae42a9495f8aca 0xf0c1de8d268aa7 0x27fe2928826934b 0x2826108820b053d) (w 0x149c6b689810d0d 0x5ac3af468782d6 0x20ba4c0c5270572 0x20ec41c84c71126)))) (q (q (q (w 0x2aee2a18c9094cf 0x35c16f848f1831 0x12545e787e30842 0x20e43eb812d135a) (w 0xf6c21785ed1076 0x209c1d88a671056 0x20d427e883b0f52 0x299c415842f1576)) (q (w 0x2aee41d82b91072 0x26645a787db0f59 0x14946d682110416 0x15dc4d6846116f2) (w 0x278c41888230762 0x2aec414883b104e 0x25b417383ec96c7 0x248c4838b4f0b92))) (q (q (w 0x82c3a8874f128a 0x14945f184c50422 0x15dc4d6849f15f2 0x208c5b18b658762) (w 0x2aec414883b1062 0x18b25b1c9e3104e 0x2f0641c87d71446 0x1f5c24880071a4d)) (q (w 0x2f2e147862c978f 0x34742e283611a4d 0x87c5e38929000e 0x2aec3eb898d1782) (w 0x2d8c41a86430a86 0x299c4158839025a 0x165e5a885969253 0x20ba1e2c3c50ad1))))) (q (q (q (q (w 0x2fb4504456993ba 0x1bc454f8cd7059a 0x82c0118c929413 0x282466b8afb0652) (w 0x208c3788a9f0d26 0x4b40c088271062 0x20ec49482b9106a 0x36406b8dd48653)) (q (w 0xa7c62c4a098f7a 0xae45a7863d0b96 0x1e3c108820b1852 0x20c441183290f66) (w 0x20bc096883b0302 0xca641388351252 0x1e3e5a983c51a4d 0x11642368bbd0d69))) (q (q (w 0x1f5c03683b3098a 0x1e3a236c75b0e1e 0x27dc23646b58452 0x263435a87b900da) (w 0xca4321882f1072 0x24a4417853b025a 0x20ac2f688271072 0x1d8c540432994ce)) (q (w 0xca4136446d953e 0xeec1e08d268653 0x1ee410c87088d6b 0x12546dd84d7134a) (w 0x12046b88835070e 0x20ec4158dbf0866 0x20b441c8645104e 0x29242ff478f8652)))) (q (q (q (w 0x1e3c2f684311253 0x20e4194882d0c8a 0x20ac2188c6a8f1f 0x19143c7882f098e) (w 0xca641c8329105a 0x20ba3c7c5ed1251 0x248c4da492998d6 0x180c23184bf0e9e)) (q (w 0xa2a4dac3b10652 0x8dc52b49f78162 0x1ade25b86b69493 0x18f43d9846d0f59) (w 0x26d64da882888db 0x6c2533c49d0f2d 0x139c611851900b2 0x19b20d8c5eb0a66))) (q (q (w 0x2a0628b851900b2 0x247a55dc3011abd 0x349a48fcce9132a 0x113c2f44b519ba6) (w 0x2a605280a9084a 0x112c0da80ad0bd1 0xf6c05484010806 0x2d2a054c4e70bde)) (q (w 0x159468f40ad8bde 0x1312225cccb036b 0x12ac5a8444f91b6 0x100460c8d5a9697) (w 0x2d4423985f50316 0x10b42f783db0ab6 0x2d8e06b875896a3 0x2ef6034806314e9)))))) (q (q (q (q (q (w 0x2f062f7815b1411 0x209c10c87091251 0x1ad44d288350f72 0x11dc41b84cd09a2) (w 0x1ad43c7882a8d6b 0x20ec26684d1106e 0x4b404944d1905a 0x1ad62ba8d0c8127)) (q (w 0x10825e3c9e1100d 0x2f8e2f6842f07b6 0xb3a46ac8d512d9 0xae468687db03c2) (w 0x1d4c30188311046 0x1d3c491875b0de2 0x31f460ec329098a 0x180c262875111fa))) (q (q (w 0xe7c22c88271076 0x311641b832909a2 0x98c53185d106b9 0x316e30182b91a1a) (w 0x1346268812d1889 0xd241a784b90791 0x12ac01c4c458b32 0xdfc15e4c9f869e)) (q (w 0xcac382883b1876 0x327c5c3882b05ca 0x20c441188370866 0x156427e843b073e) (w 0x20b441385250aae 0xaf641484d1188a 0x20ac2558be3106d 0x20b415e82f90f32)))) (q (q (q (w 0xaf627e8829188a 0x1e1c2d385771075 0x20ac3cc832b14ee 0x13f41cf8827193e) (w 0x13442198b8705ca 0x3114416437f93fe 0x20a415e883706fe 0x262c4918a78857b)) (q (w 0xca441b437f8aee 0xa3c5ba42bd857a 0x2dd62e48d0c94f3 0x30ee25a84b71a4d) (w 0x173421082f90a0d 0x243c6864c45879e 0xbac01483f0921f 0xb9c50f415382a6))) (q (q (w 0x2b629880ac943f 0xcc20f4c1e90c7d 0xe8425f430b8616 0x1dc588463f893e) (w 0x139c29a8cac9623 0x137c26884da993f 0x2fc16c83ec89a3 0x2d2e2578b4a85b3)) (q (w 0x18543c78b510c9d 0x27fc2834b518652 0x2a7c3b182630b9e 0xae468687b30f5a) (w 0x180c1ed82af05f2 0x18543c7864f106a 0x2d4441787a90652 0x18541ed864f1696))))) (q (q (q (q (w 0x2e52283c78f0652 0x29416f49ff819e 0x2965f18c750fc6 0x13043a7892312b5) (w 0x2d2e09683290c06 0x2d2c24a8c7513fd 0x1e3c2838649105a 0x35c16f450788b2)) (q (w 0x1f5c5f18c750fc6 0x314c20182f51876 0x292201c3db0a0e 0x30645be83ff0d6e) (w 0x100e1ed87d70806 0x20da283c0d916c5 0x11ec50b44038806 0x285e043809a8f1f))) (q (q (w 0x100e201842f106d 0x20ea5a5c2f5167d 0x2945be4b518806 0x2961ed842f1832) (w 0x165207cc0d901f1 0xae41674b6383fa 0x139c29a8d6e972b 0xec1b682f69877)) (q (w 0x6842d98cce995b 0x2f438c4cbb8a32 0x11c419d846a8e33 0xf961f289d288d7) (w 0x972238c25b1865 0x7560ae84f503aa 0x50400f8de50ff1 0x33260968ae093a7)))) (q (q (q (w 0xb72667c9d31001 0x1cea66ac4f713be 0x33540af80c38186 0x1fe600f87f88e77) (w 0x37b251cc3e11471 0x33560af801305e6 0x321207fc0ff10c9 0x1f22642c0f1095a)) (q (w 0x30a399c81b0e66 0x2042063c0c7019a 0x228a67dc80f0272 0x13ca68ec813042e) (w 0x4e444b4d399996 0xdb45f84d4b910e 0x6cc309436d86e6 0x35846e7437394be))) (q (q (w 0x1bc467a87b10596 0x180c39c8731145e 0xf4c22f84449a9b 0x11cc23f8d34888b) (w 0x77c1ac896c9aa3 0x2cdc16882cd0c3e 0x2e0c6f24d55981a 0x218a5c1c5631a3e)) (q (w 0xf1c6d748638a66 0x31411682669ab7 0xfca116c68314ea 0x70c30d42d985b2) (w 0xfc2341c29b0596 0x1d5c133497f92fe 0x7c388475787a2 0x1c466f787f8803f))))))) (q (q (q (q (q (q (w 0x218a5d5c5351755 0x3444ff486389fa 0x2f4e3228bd293ff 0x2bc219ec6450679) (w 0xf840c54af18a62 0x1e3e1ee878e8317 0x22003c01f000d 0xef43dd4009803e)) (q (w 0x15862a28560803f 0x6f23ddc5d515e5 0x17bc50441bd861a 0x2a762a38a9c9413) (w 0x258a579c4e71955 0x14a416d496385f6 0x1ae109806a85b7 0x8021abc3570fd5))) (q (q (w 0xb543c94201871e 0x8265918208871f 0x31723c9cb231aa9 0x20e23f5c54b0a92) (w 0x75c0824c5d8182 0x12b40dc41d789ca 0x7b451441b988ee 0x2cea0f6c5c10a32)) (q (w 0x151c3588a631b9e 0xa6c10746b18b06 0xe761dd839c841f 0x7a259dc0130185) (w 0x345c3bd83430942 0x181421e861c83d3 0x345e3248d7c9957 0x118c30186831691)))) (q (q (q (w 0x1eac47e87b30de2 0x2dec5de80e29693 0x33661d48cd896f7 0x1a40318b3d1835) (w 0x116c231812d01c6 0x357c06f4b3d88c2 0x35ae07180631aab 0x35b623183d1126d)) (q (w 0x9ce13a827304c5 0x227413acd7710d5 0x34c08d867b111a 0x2bc26b7c15f05ea) (w 0x139c27780190622 0xf0c6944af18bd6 0x191c6034d71877a 0x30860648c20980f))) (q (q (w 0x57c0ac81ef03d9 0x347c3b384e70bde 0x14f462f41ed8a62 0x103c1be8d2a83df) (w 0x23d44788411123a 0x1044184840e9a3f 0x98c15c88788613 0x34ae1358826881f)) (q (w 0x10426bec5030055 0x2f56281850117aa 0x103c1188d2b10e9 0x19c05f80e0881f) (w 0x97c3418a569a57 0x97e11c82370b96 0x24be2588df5125d 0x12242708a83003d))))) (q (q (q (q (w 0x15842d3401f826e 0x36ae21f872e9b1b 0x36be1de84af09b1 0x1f4426d84ad1a5d) (w 0x22c432284330912 0x36ce447813910fe 0x2f4c6dec0fd0679 0x10cc32287fb1b66)) (q (w 0x223c09c887f1162 0x36cc6de84e09b67 0x22c421984890c8a 0x2f4c447813910fe) (w 0x223c09c887f1162 0x284418b82ae9b67 0xd9431785df0962 0xd1421886450912))) (q (q (w 0x10c42448c82855f 0x20fa508cdb30c8a 0x28441578d2f095e 0x36cc218864518da) (w 0x97c13342af9162 0x97e00182b904c6 0x364c27a8bc509ed 0x50e2568142907f)) (q (w 0x2392508c4b10149 0xae436d8a2f092a 0x1f32472c8390682 0x5240f34c6d826a) (w 0xae42058b329907 0x2a7c3d7890e8817 0x243e15c87690eca 0x20046d9c4830149)))) (q (q (q (w 0xb1c4734dbd8962 0x1ecc47783ef17c2 0x2a7c4bc89450f06 0x23ec62286d50db2) (w 0xae4118890f04c6 0x17b442f85250aee 0x239e41c8c5d10ee 0x34b45408371013d)) (q (w 0xc3426c86550b2a 0x10942118c8f0bc6 0x282403b81350bea 0xfc69d43719002) (w 0x1fc0a4828f0206 0x25e40f388ef022a 0x1dc1b882630daa 0x239c459853b1412))) (q (q (w 0x16646de8889026a 0x17b411884b91002 0x9ac41c84b10862 0xfe40f88d10572) (w 0x2dc208ac54318bd 0x1b4095821918ba 0xfc6de87cd1112 0x21dc15c81151192)) (q (w 0xfe40f826b11a2 0x45609582191729 0x34b41ee8b2101bd 0x10cc26c83c3077a) (w 0x19d44448483026e 0xdc640f826b1072 0x2c5c45981af1969 0xb94308871d19a2)))))) (q (q (q (q (q (w 0xf745c3878f1832 0xf0c1de88771a5a 0x136461085f9073e 0x1c2c219848309b6) (w 0x4a454f87b30db2 0x1b9c08a87cd06e2 0xd0436d869111ea 0x226413588e51072)) (q (w 0xdc640f82b9007e 0xdc44448c5d1b05 0x20e442f88bf0682 0x207c01f889904d6) (w 0x120c640437191a2 0x222421988d111ca 0x36e401f889904d6 0xdc640f83710972))) (q (q (w 0x338c36d834111a1 0xfc44c837118ba 0x22fc40f826b1072 0x115404d403f90be) (w 0x121c0888119051e 0x1f341e180830fb2 0x2d4094812b1a5a 0x33a407184ad0966)) (q (w 0x1c459686e70d12 0xfc24a88d10572 0x351c69586648223 0x23c432d834315f6) (w 0x1b9c37584a111ea 0x222416583d10f6a 0x10cc2958215180a 0x22fc26e8bb91b72)))) (q (q (q (w 0xd5408884b910be 0x46601f80710572 0xdc61e1806b0f99 0x46601f82b90232) (w 0xda422ac36f17e1 0x12b601f8d771166 0x466256811911a1 0xae4164821318d9)) (q (w 0x38c34886ef11a2 0xfc03881190252 0x17445f984108233 0x58c47a88f104c6) (w 0x1c40718a1d0d12 0x25a109cd771166 0x20c08680c717ca 0x13643e686490bee))) (q (q (w 0x84c094812b09ba 0x17ac08882b906e2 0x12b401f8d771166 0x25e4688119051e) (w 0x4d4088839f1bd1 0x46615c87dd0f9a 0x2bec1338d4919d1 0x1c3c54f86930d5e)) (q (w 0x13e2109c071066a 0x46410982e509ce 0x375c464852b042a 0x35dc12180971166) (w 0x60442f888904da 0x343a08cc2b9007e 0xb9417b8c71001a 0x14ac273853313f6))))) (q (q (q (q (w 0xca404b8dd71192 0x1c41e883e90302 0xfc6bb88b30bd6 0x25c620891c812f) (w 0x46415c885f117e 0x21c0be8a24812f 0x1f345cb84cb13ba 0x1044094812b05f2)) (q (w 0x17ac3488a2f01c6 0x146208cc53309ce 0x172c0b182138d6a 0x1b6c3d8826304ce) (w 0xae427385330232 0x1c41e888b30bd6 0x25c21988891aee 0x2344088803f0302))) (q (q (w 0x4462f184f4812f 0x226208cc4cb1579 0x232443b809703de 0x19ec0af826c8593) (w 0x19bc13343719412 0x277226ec985095b 0x5ac459837113f2 0x14ac25884dd02c6)) (q (w 0x200453b82c9042a 0xae421880710302 0x21dc04b889911a2 0x9cc52b42c9807e) (w 0x7142588a090042 0x14ac4c2822b0596 0x22fc6eb88c9042a 0x1bbc218880110be)))) (q (q (q (w 0xb2436d8afb0d5a 0x25c44c88d10572 0x99a010c03f10ee 0x84459809782d6) (w 0x234415c82c90db6 0x149c5764021807e 0x178c2ec8acc807f 0xb2601088cc838b)) (q (w 0x2e5c1a2800d1345 0x2e5a1b8c4e70fe6 0x341c46844f9949e 0x1a1a164c2c9114e) (w 0x55408245f7893a 0x75c5f884f5195a 0xf545e8466f89ce 0x1a1e1f983ef07a6))) (q (q (w 0x9fa35ac48f1699 0x2164547427f87a6 0x2eb424d84970686 0x23f452086188f1f) (w 0x349c18b8a428f6b 0xad46468d088f9b 0x4b458e47d98526 0x15ec0b385089073)) (q (w 0x118c5a888288a13 0x239624e883290b3 0x19e650e86790ead 0x29d43c7804716ad) (w 0x3162473ca37070a 0x3022512c293046e 0x5c40b78cd71016 0x2fc33c88e70416)))))))) (q (q (q (q (q (q (q (w 0x2b9c499849b0172 0x24c23183d11ada 0x1e3a049c12d144a 0x5bc33cc94b1ba2) (w 0x82c66b89c30dde 0x19e4377416f825a 0x8c049822c8cf3 0x2a7c34987db15f6)) (q (w 0xe143c7875b0ea6 0x28944f08cb9146e 0x208c194816f025a 0xfac33c40939062) (w 0x4b404986e70dd6 0x24e19488231062 0x11c02487570189 0x400280e301be))) (q (q (w 0x98c0258a128003 0x1a2447a88f104ce 0x82c0d486850002 0x28942768cb9059e) (w 0x5d427e87988003 0x82c2088a370d42 0x98c65c82cf0ba2 0x23d447886ef04ce)) (q (w 0x289441886890d22 0xbfc0ba40058652 0x28dc33e86a100e6 0x194a023c2190416) (w 0x172c0808cf50646 0x2bec131800b06fa 0x1ba447a8b2d128a 0x208c02382cf0dce)))) (q (q (q (w 0x37c0718a25100e 0x20c400080050046 0x2e194829b13c2 0x11e47a88f119b5) (w 0x5d45cf8a3115f5 0x19f43508a7500e6 0xb3c10c820b146e 0x208c00580470dce)) (q (w 0x1401180e3144a 0xa6c4f088310002 0xf744d2400b8652 0x10cc241840109b2) (w 0xd4c3cf8829092a 0x2664517813714ea 0x82c36d87b9146e 0x2c4e182670432))) (q (q (w 0x8c51288230536 0x400280df016a 0x2784049882d1062 0x32ac1a140058652) (w 0x11c47e855706fa 0x1ba46e88a65165a 0x316416685cb0dce 0x208c4188001000a)) (q (w 0x30e467540018652 0x23d449182671ac2 0x1542b440058c06 0x269464282bd00ae) (w 0xfa4219848309b2 0x310c3cc400b810e 0x3534208804985f2 0x1254005882907a2))))) (q (q (q (q (w 0x201c41188311066 0x24c416832913c2 0x409587b90252 0x20cc6a684108097) (w 0x29e43ac405587a2 0x1ce21984831842 0xc8c1a18abb01c1 0x20a40808055065e)) (q (w 0x20cc25184a100e6 0x208c418804b104e 0x20b419489e1100e 0x4ac3dc81290126) (w 0x1a243cd8001058e 0xf446a340558e46 0x209c47880051052 0x20ec025805500e6))) (q (q (w 0x20c4149829b058e 0x24c416832913c2 0x409587b90252 0xc0467a8d8e800b) (w 0x99c3ab86d51b06 0x20bc2738d6702c6 0x102441188270a4a 0x201c41886030202)) (q (w 0x20cc25084a313c2 0x11c50340558652 0x15402580490b46 0x201c08080050c06) (w 0x20ec194883113c2 0x27fc5aa89a4800b 0x120c219800b09b2 0x2c24a88328017)))) (q (q (q (w 0x1ee400288291076 0x20b400081290256 0x19ea000c3290126 0x58c0a489dd13f2) (w 0x27b44fe818f0456 0xbe43f9400580e2 0x64f180008017 0x20cc24a813309a1)) (q (w 0x192419484331076 0x3432024c001106a 0x1d5c54f84ff0f66 0xae41e88bd504ce) (w 0xc046af8ce28097 0x7a435e876b0a5e 0x1b6c54f8cf50f66 0x99a02ac6030daa))) (q (q (w 0x208c17c805516ce 0x128425182b90302 0x180c025882f1066 0x15641881010652) (w 0x7a4686823703c9 0x33d43d8868304c6 0x28bc373879b153e 0x11c3ab87390e62)) (q (w 0x128c02580550822 0x208c30188330572 0x4041e883290002 0x20ec41880491052) (w 0x12611382208003 0x62000c001178d 0x4cc53f405588ee 0x40f7882a80e7)))))) (q (q (q (q (q (w 0x1e841e789548127 0x116408186190fbe 0x32b41798555190e 0x19ec27a866f05ca) (w 0x4cc504815b1866 0x10c42a085ed0c2a 0x1f401740c589ce 0xd4c5de815305d6)) (q (w 0x311434d8a750cfe 0x28dc4cc8afb065e 0x2a7c4a288fd0ec6 0x1eb4095817102e6) (w 0xa4c14d87b30f56 0x154c61c89a108da 0x31441787a90a4a 0x208c41887d70962))) (q (q (w 0x180c04988350bda 0x100c41488270652 0x20ac2188bc713c6 0x1f32017c83b0002) (w 0x26941e183bd0316 0x4061a9899880fb 0x136422c8b3707de 0x23f43b18c4500fa)) (q (w 0x1eac3d68173128a 0x1ea42928c3908da 0x1f5c25880c5105e 0x180c2f688231062) (w 0x100c41488270652 0x10c45e389e31076 0x84410580011056 0xbc10c87b9026e)))) (q (q (q (w 0x267a000c093106a 0x248c62d402f892a 0x1d6c3a8874f153e 0x8a40988b1080fb) (w 0x30741cf83b30f72 0x20a423189cd0536 0xca441d84030572 0x4416812d104e)) (q (w 0x614231802e8127 0x100c15c85071052 0x4b42f683290c06 0x24c41d8001105a) (w 0x118c5b28928805f 0x193c20182b91052 0x4b401788351076 0xca430a88231062))) (q (q (w 0xbe4138001105a 0x18542cc864f18f5 0x1bba049c0010652 0x8a416787b90b36) (w 0x4416812d0406 0xa2461b8104818b 0x6842f180330062 0x99a018c15b107e)) (q (w 0xc43d28163153e 0x18542aa85670c32 0x42c08782888063 0x32b466985e3021a) (w 0x124c01884fb09ea 0x56c01786151a4e 0x180c09689cd051e 0x24c41a8543018a))))) (q (q (q (q (w 0xca441484630bda 0xae4000882d0806 0xbcc27d4031904e 0x150c0ad80310aca) (w 0xc62f68093106a 0x198410485d30b49 0x38c05c8063177a 0x1bc434988fd1836)) (q (w 0xce52e875b0ea2 0xca2018c0311075 0x24e000882d10b2 0x9e52e80270065) (w 0x209c04988231062 0x20a4000882d025a 0x2942019c32916a2 0xd541a18a411abe))) (q (q (w 0xb8418780450032 0x108c14d849f079e 0x2be43de8425109e 0xae42838383133e) (w 0x20a4019883b0c06 0x208c41887d716a2 0xc404985ed0652 0x4416812d005e)) (q (w 0x248c61f883a805f 0xbc24a84c10e9e 0x20b40498329025a 0x2844a3402f8002) (w 0x298c34b83d3088a 0x1d44149829b19e2 0x1304501899f15c2 0xbc13640318c06)))) (q (q (q (w 0xca4472883a805f 0x20ac019c001105a 0x1af2017c02f0143 0x1d4c2e987f508ca) (w 0x2d02062c12d0dd6 0x143c041058de2 0xec45ff8575042e 0x2faa087c52b042a)) (q (w 0x20d43a785371246 0x20b409689b51716 0x54e19488290002 0x2d2447e8c7d19e1) (w 0x5be3b886030f56 0x252c57d8cd916f5 0x1ecc3d88a9f0d26 0x208c41882b91a1a))) (q (q (w 0x20b41948603025a 0x2ffc2ba818f8002 0x4416883b02a6 0x2842178829104e) (w 0x4b401340a1805e 0x28627380a0804f 0x54e24b83d71291 0x289403e8cd914c5)) (q (w 0xa6c0c782b915f2 0x180c15c8383133e 0x4b441388231076 0x2844178001105a) (w 0x20ac21788290126 0x6194802f0066 0x1e8c30c8c7d1481 0xc416c8499130e))))))) (q (q (q (q (q (q (w 0xc0c09683a90636 0x2662017c60305fa 0x1a1c1a98cf11b4a 0xa4c14d89451246) (w 0x20e450287510e9e 0xba019c603025a 0xbf418180330762 0xd0c2af8cde805f)) (q (w 0x128435840338ee6 0x160430188df0d06 0x7740f0850c80fb 0x12fc1ac86188127) (w 0xadc33440a188ca 0x6a60348334831f 0x1d320f2c4831869 0x441b41e99abe))) (q (q (w 0x886308828c8003 0x8b623a848516b5 0xa36273853117cd 0x25320f8c3bd03e1) (w 0x167452042bd88f6 0x18f41658bc90702 0x248c37487a511be 0xb1e36389790da2)) (q (w 0xb860968a4b0fe9 0x222218dc2391491 0x30a191c8990592 0x4ea064c0cf0192) (w 0x298c54e413b8182 0x24dc2e4899e8653 0x305c0f543eb893a 0xafc0f1858302e2)))) (q (q (q (w 0x5c458981ea8807 0x78e15f81e30b06 0x4720f5ca9f15fd 0x21fa090c1210732) (w 0x5466e43998182 0x13d41788572888b 0xbc629984e70cf6 0x2ebc2ca839b0db9)) (q (w 0x95c08644938356 0xdbc1b5867b04b6 0x28e21b7c4e50ae6 0x2e0c48444bf8482) (w 0x147a268cc3b0f76 0x2a042e144ff9706 0x2a2a26ac4d50a0f 0x15cc17b84f502be))) (q (q (w 0x5f4527834513f6 0x28a428c85170356 0x3604168450d89ce 0x14c650a83f28a5f) (w 0x23b22a9c0ef1201 0xf9400e45698522 0x282c17a845487cb 0x115629984e71602)) (q (w 0x219a2cdc5731515 0x203c44287c10eee 0xbce17980128b47 0x15542d2c5cb1791) (w 0x1b443d184f50496 0x25fc39689870292 0xa6406083d107e2 0x131c322888c8ba7))))) (q (q (q (q (w 0x19f601088a68cf3 0x223233fc7770f89 0x11243d346858272 0x198c66b44498c22) (w 0x1a5e3018a648cc7 0x18da350c3c309c1 0x178c26546b18912 0xc34257855b0846)) (q (w 0x1d6614d83848dbb 0x27ca2d2c5a50495 0x2d44f6840705ca 0x51c32e83b50dd6) (w 0x1e661e18d348ee7 0x2dc5de89630e29 0x1ea6332878e8f43 0x21a23dcc48f16f9))) (q (q (w 0x30623ddc877098e 0xc3428d450f8a1e 0x13c38f47bd8b1a 0x4e44f582c8809f) (w 0x174c18e87268f9b 0x21e4015829909ce 0x14ec09c82c91186 0xc242b880e08057)) (q (w 0x117c47a88f10d22 0x1b2c36386cf08ce 0xa641e880c111de 0x2184c1390592) (w 0xae135889b0056 0x13d44fb89011821 0x16cc0dd8ab109e6 0x139c2f58be70b1e)))) (q (q (q (w 0x4cc1b78bf08ae3 0x297c63881ab05ca 0x193c1b8852b05f2 0x17ac05a85711196) (w 0xf4409c83e9100a 0x25f4431887900e2 0x226c01588210a66 0x341411c895086df)) (q (w 0x251447883f10822 0x360c345868908be 0x139c1b78ce9123e 0x230c00185eb10f2) (w 0x208409c82c907a2 0x8e6299889b0056 0x31c40a482e50cf5 0x21e4038852b0322))) (q (q (w 0xac41088cb042a 0xf4420887390d5e 0x35e4431436f9136 0x24022e9c2e5036a) (w 0x6ec55881b513ee 0x139c5f3858f1af2 0x174c1f684590362 0x1f3c09483c70372)) (q (w 0x312c32480e3016a 0x21e421a807119d2 0x14cc1f488050bd6 0x1ce43498731128a) (w 0x208444d83d10822 0xdbe11c836f0056 0x1f5e233845f189d 0x1a741158aa51721)))))) (q (q (q (q (q (w 0xd4c18e8b5912a2 0xfb459b80bf0172 0x23f435587d7123e 0xc345868f128a) (w 0x4e416483d11186 0xdc218ec30105f6 0xfa42f583ed0ba6 0xac44d813907a2)) (q (w 0xb1452b82668fb7 0x1e8c59b8cab18fa 0x1f6c3968987153e 0x1d34253843b0c0a) (w 0x33a405c8d5f0fae 0xc18e8d2b01c6 0x90c09c82c91186 0x208403882f90a66))) (q (q (w 0x21e418082fb0056 0xdbc21a84b91136 0x254211cc23907d2 0x1cf41f687db0876) (w 0x34ac67480b914ea 0x1ce43988693128a 0xbec180823911c2 0x14cc1b782f910f2)) (q (w 0xb241e888c30006 0xac410889b0272 0x119c22f8d1e8473 0x45c48f86890296) (w 0xb241e880031312 0x1f3443c80c10272 0x8e4000889b1186 0x92a015c02b1042)))) (q (q (q (w 0xb2208bc2310532 0x268a0a5c1390fee 0xfca11cc2f7048a 0x1a4c4a280e519ce) (w 0xbe4198870f0e0e 0xdac11c800d172e 0x13d461982e5195a 0x79c14781490cf6)) (q (w 0x17ac060807111de 0x604121887907d2 0x8e629984e70c2a 0xa2c42181290205) (w 0x22a41f081bb08c6 0x7bc2c78d790ace 0x232c1728cad06d6 0x14ac33d84f51866))) (q (q (w 0x79c11c828f0292 0x17ac060807111de 0x21e401583e9100a 0x40e431853309ce) (w 0xac0f789eb1151 0x1f3c1da85aa8473 0x58401a809915d2 0x15541b583650cf6)) (q (w 0x7fc2cd8a8b06da 0x297c29581ab03e6 0x1e0c11c88cb06e2 0x218c2ba81030d9a) (w 0x17ac30a84e70a66 0x604121887907d2 0x40e00784be806b 0x2a2c2b68d97162a))))) (q (q (q (q (w 0x139c0d581b30b26 0x2e5c1a28d988473 0x9162738a5f0b2a 0x91417dc64309fd) (w 0x17ac29988630472 0xd4468802b07d2 0x25f201ac2430302 0x12c45e042398c8a)) (q (w 0x139c09b866f1866 0x1b2c32e84590f9e 0x30411c80210532 0xac1f488050862) (w 0x208429d824310f2 0x306a18ec599006a 0x16b43c4836f8d26 0x1b842c444bf8762))) (q (q (w 0xd8452f869103fe 0x79c17b89dd0d9e 0x56c0cc81930336 0x2fc427a8cad0292) (w 0x14ec43c83e909ce 0xd8601a88210182 0xc744548bff0b32 0x155461484be8b13)) (q (w 0xc7445480c10b12 0x1a4460d431d90f2 0x5fc6c982f6897f 0x5243f9867b1436) (w 0x1b3c6cd81e706ee 0x118422d84bf0dde 0x14ec1f480030bd6 0x80c2cc80351042)))) (q (q (q (w 0x2344096831d0416 0x230c06084e713d6 0x1b44641867a82ff 0x1fd44c1875b05ca) (w 0x30443c83b102fe 0x12c4659417f825a 0x4dc24983610ae6 0x22a4218823910c6)) (q (w 0xac10c87cf02fe 0x166401a88210a76 0x13420bfc31d0406 0x20144f588d1156a) (w 0x20840bf88cb07d2 0x7bc4544035806a 0xac0bf88cb006a 0x2fc4656809a806b))) (q (q (w 0xe7c2aa87cf026e 0x16bc2d48c7303fe 0x15d4428878114be 0x218c00283710dba) (w 0x8541f485eb0a66 0x232c13588210a56 0xd400084311bae 0x10c455988790056)) (q (w 0x43c465409b8056 0x2d42a9417f9152 0x174c23181b51086 0x8ec54388d1162a) (w 0x163c55881bb0c5a 0x4b40bf8be7015a 0x1c41f488050bd6 0x218c29984e710f2))))))))) (q (q (q (q (q (q (q (q (w 0x22a401a80010056 0x9ac000402b8136 0xac41080350137 0x8f4065825c8057) (w 0x32e0bf8878806b 0x29e4f0802b014d 0x9ac00082991739 0x236c261417f825a)) (q (w 0xec444d80a5092a 0x5fc4688ab50176 0x9ac4be8001025a 0xff405388210a76) (w 0xac4458805016a 0x622053c8a910f2 0x5fe10182291ab2 0x1e82027c037009d))) (q (q (w 0x62428888cb11fe 0x230c001820302fe 0x5fe0968c0b0532 0xb4405b81bf00bd) (w 0x31460a82490046 0x1b5c4bc86910dce 0xc36a86db11ea 0x31641598c0b12c6)) (q (w 0x8e09682310532 0x1d6c4b683a914a9 0x1a4434981bf0dde 0x174071818909d2) (w 0x8c13281630342 0x316415b82b302fe 0x8c446882991816 0x258c1358001098e)))) (q (q (q (w 0xc410853b025a 0x2df444d80851186 0x22a4015888b014e 0x60c132402390f2) (w 0x1a24274818911ea 0x4b446880e30532 0x411884c700e2 0x222c0538b7d1136)) (q (w 0x8c43c88a90056 0x32941aa86bc80bf 0x1f9c605828f1af2 0x178c1ee8ab504ba) (w 0xc2008c690bce 0x1a4437788eb1186 0x4b443c807101c6 0x222c5be889b010a))) (q (q (w 0x31629b85990056 0x304a0bfc58d1995 0xa340dd823b0c22 0x17ac3f3858f02fe) (w 0x3141fa8537100a 0x32c273802b1116 0x22a4053802300be 0x138461684d88047)) (q (w 0xbe43e781291336 0xa3c63887730312 0x178c1ee825d00e2 0x100444d85e7079e) (w 0x14ac04285eb16fa 0x9ac410821510f2 0x222c2198dd71196 0x8c17280d10056))))) (q (q (q (q (w 0x278402fc02b1116 0x1a7c65580ea814f 0x5d41ec879f0146 0xacc03480631926) (w 0x25dc0708265056e 0x1a443d28a111136 0x1b3c36888f511e2 0x234414c824b0d8e)) (q (w 0x29c410853b1282 0xc2f584fd016a 0x21e4015888b100a 0x17c00082310046) (w 0x195425985948147 0x29e4cd813509b2 0x1b410c812b0311 0x13c4a780a70f9e))) (q (q (w 0x232c43c85eb0a76 0xf3c5be889b0462 0x10041ee83df0bc6 0x234402f80010532) (w 0x10cc6eb80a317a6 0x9b4015888b0046 0x120c327402380be 0x13d4313802b1116)) (q (w 0xac04284e70a66 0x16cc27a404f8046 0xac04284e710c6 0x8c1fd8c690a6e) (w 0x31ac027802b1116 0xac445802307f6 0xf6c21783fe8047 0x214011867a809f)))) (q (q (q (w 0x1bbc59a40238056 0xa6c345869111fa 0x17e1598a248057 0x1e6c0b189230425) (w 0x28e3018a451372 0x2fba053c2b908a5 0x27c41a040c5852e 0x108424a80cb8c82)) (q (w 0x248c68640eb8572 0x183c11f87a682eb 0x1ecc5ba83ec82ff 0x6ec6db85188307) (w 0x25140c14189835e 0x60e4de86d5153e 0x17ac28384cd0361 0x6fe635853309ce))) (q (q (w 0x8a109c68510f9 0xc7616582498572 0x68e4ed81a31481 0xc131831b04cd) (w 0xd862ca8a288637 0x8c467e43d98356 0xd7c1c081a287fb 0x68e61f863d087a)) (q (w 0x2f22210c9bf0595 0x1ecc5228b1f0346 0xc30183fd0f4a 0x193c63541a38532) (w 0xc3425b8be287fb 0x17ac2c98244887b 0xf7437142458a66 0x68e15c81a28927)))))) (q (q (q (q (q (w 0x19ea25fc5b30c9d 0x18540d144c78d92 0x97e695825e8347 0x1b9c3cd8689153e) (w 0xae420880470e72 0x4c27544cd87a2 0xfae15c83ea89d3 0x1464275c5b31bd5)) (q (w 0xb7c026853718d2 0x17ac3a582e30186 0x141c069892a8a0f 0x71458540d38e4a) (w 0x34c5d980d304d6 0x34e392826b0bd6 0x1a2456988e510ed 0x188425f41c58a9e))) (q (q (w 0x95412d87a709ea 0x956273897d0802 0x12fe2c68ccb15e1 0x141e2f383f91b69) (w 0x101e203825b0cf5 0x193c15185070c69 0x101c1fc81d50376 0x177c2f383dd097e)) (q (w 0x308c4ee817d04aa 0x5c299897d09ce 0x332c203417d81a6 0x34c0be831107ba) (w 0x14cc12a85188547 0x5f402c82a309ce 0xbc2069c5eb01a6 0xf740d5840104b6)))) (q (q (q (w 0xc4402c8ccb15e6 0x1fe439284e70e76 0x14cc11c84071bae 0x23641c68bb680b3) (w 0x1cec02c87f31846 0x1c942f584e70a66 0x1660698dd70ff2 0x1ecc37884210e65)) (q (w 0x2069cd0d0572 0x6cc5cd405980b2 0x2b7411e8a290f4e 0x14cc27385eb0186) (w 0x330c188811882fb 0xfdc665855b02fa 0x139c299845513f6 0x375c13585eb09a6))) (q (q (w 0x466240847f08e6 0x31aa0bec0191675 0x94c22441198232 0x37ac3b38d390376) (w 0x139c29b858f0b66 0x2e6c3d34255851a 0x1d2c0d9823d07be 0x32842c68cc31452)) (q (w 0x14dc2f588131ade 0x163412a42a389ce 0x9ac63482a317fe 0x4b41f542558232) (w 0x123412a83fc8547 0x16408c848f08f6 0x11dc0be40598002 0x5f208cc4871b4e))))) (q (q (q (q (w 0x4dc350417d803a 0x2a0c07d817c84ab 0x30d207dc13704aa 0x361c4d142558786) (w 0x379c188c4e70a1a 0x20cc3ee84950f6e 0x20342f58023154e 0x203c40882c91036)) (q (w 0x118c01343eb99f6 0xb241f58813004f 0x203c40d881119f6 0xfae0018817101a) (w 0xfde4348d0710cd 0x22121fcc10f1129 0xfdc1fc8139021e 0xfac1fe82130046))) (q (q (w 0x413580590a66 0x12546f387c08427 0xae4419806b0622 0x9ac1f585eb10f6) (w 0x8c02c82390646 0xfde29980010426 0x142ba87ad1a19 0xc8c30185eb0a1a)) (q (w 0xfac1fec2150a56 0x8c02c823904d6 0x101e29980010426 0x1334210c2f906e1) (w 0x17ac20388b70893 0x4011826b07d6 0x14cc10982390646 0x22521fbc3f700b2)))) (q (q (q (w 0x1641f583f707fa 0x84c011823904d6 0x219a1fbc5330002 0xfdc43788690892) (w 0x84c11c83230046 0x9ac02c85eb07d6 0x108a109c0010a66 0xbcc33d43eb8996)) (q (w 0x315419642f382be 0x4b4071868f0e16 0x204c33f88a287ef 0x28a21fbcad507ee) (w 0xf8c3d389b306e6 0xbcc0618ca9047a 0x9ac36e87f90bea 0xff62738c610bd6))) (q (q (w 0xdcc30981b31451 0x268c11e83490f4e 0x17ac1b884e70186 0xd241ec8572880f) (w 0x101c0af82f309ea 0x1b7463083fd083e 0x17ac273864f06e2 0x14cc02c897d04d6)) (q (w 0x26b21fec2130002 0x2c6465144078afa 0x2bec20fcb39168e 0x23d432d894b093e) (w 0x1b9c37586ef15d6 0x2ffc57c8cd70aea 0x21ac15c812d042a 0x21bc406887310ce))))))) (q (q (q (q (q (q (w 0x83449a44498006 0x1bbc45c864119ae 0xc34486911246 0x2b4c22ac12d0572) (w 0x22e40c64473825a 0x248c66b82cd1afe 0x33643ad874f0de2 0x15d445b888508e6)) (q (w 0x18545ff812d021e 0x1644be86450892 0x8c15c800104d6 0x1aea0c6c53307fa) (w 0xeac6508217061a 0x30a23fc52b06aa 0x308c661830d19aa 0x1cba269c4e70bd6))) (q (q (w 0x18f432083a30c12 0x11fc26985751a3a 0x1e043d689f5131a 0x228c2958215000a) (w 0x1024001818d113e 0x25f432284490426 0xae4000826b00b2 0x63629983fd0046)) (q (w 0x32b401b809907ed 0x21440ff855505ca 0x297c27a867b1712 0x57c61382f9061a) (w 0x26b424a8a0907d6 0xec45ff812d0aea 0xae40c6881b1026 0x139c10987f90bd6)))) (q (q (q (w 0xff432280230892 0x9ac02c853312fa 0x57c504418d8002 0x2ffc2d987670282) (w 0x1f12109c49518d2 0x32b401b811300d6 0x19ec0c285b70b72 0x28240af82f309ea)) (q (w 0x1fb424a80ad09ce 0x375c10982b91026 0x8c13585eb0a6e 0x23f412f411398d2) (w 0x1eac3788a9f0d26 0x227c4098c3f0f66 0x214c6eb867d10fa 0x616089802304d6))) (q (q (w 0x1ecc54f8693030d 0xae4096864115d6 0x203c664881e830f 0x6145ff8575030e) (w 0x8c13588530226 0x1d9c12d85708227 0x303c6348bff0b66 0x408985370bd6)) (q (w 0x15c20c2c18d00b2 0x133417c8c2308e2 0x223443e889f1026 0x44c6078323030a) (w 0x214c634802309ce 0x1640c685371bae 0x16600085eb04d6 0x27941338ba90821))))) (q (q (q (q (w 0x34343d987ad153e 0x7ac3d941138572 0x44e15c8d0d0226 0x4cc083848700a9) (w 0x163c56e81bb13ee 0xa342f58c0f0b1a 0x16421a847104d6 0x15600084e70a66)) (q (w 0x139c2f584d5037d 0x19ea083c6490a66 0x3412b84f5178a 0x9ac0838add00aa) (w 0x14cc27380010bd6 0x131a02ac059086a 0xdc2083c53309ce 0x41c12987a706e6))) (q (q (w 0x54188834907ce 0x14cc273826b15ba 0x95c31b41858bd6 0x61e50d856d090a) (w 0x18cc2c9860d1b89 0x1894677418d86ce 0x94c12b818d08ea 0x61c17b867b17e2)) (q (w 0x540068185183e 0x17ac60784e715ba 0x48a0c2c26b0a66 0x133c31287a70162) (w 0x8f40998bf10362 0x7d40c380c305ee 0xe44514851903ee 0x308c2738cc319ba)))) (q (q (q (w 0x10d42fd81850a1a 0x4299826b00b2 0x1ddc3e140b18bd6 0x168c09c889510d2) (w 0xb9465680370132 0x57c27a867b0aaa 0x33740fb83890162 0x28a428c8a8119f6)) (q (w 0x6142868c231986 0x42f5826b0bf6 0x16421a853309ce 0x180c089405580aa) (w 0x15940788ca08163 0x8545ae40f183da 0x4a407888a30a56 0x7d40fb8125024e))) (q (q (w 0x107420c82b902c6 0x218c28c8a290d52 0x14cc27385eb1846 0x9ac409886b00e2) (w 0x3c602c84310002 0x1ab453b84210661 0x13d417281490456 0x1e042d4855517e2)) (q (w 0x228c2958215000a 0x1c429984e70bd6 0x44e2ba881310d6 0x240408480b5155d) (w 0xda43498ab101de 0x32843d9836d036a 0x180c11d8a871a1a 0x2b42c780230376)))))) (q (q (q (q (q (w 0x3c42ba8113051a 0x1fb427385eb0cfa 0x9ac409886b00e2 0x3c602c84310002) (w 0xd1453b800b0661 0x57c0c882f70d5a 0x2fc427a82e50292 0x14cc27380010bd6)) (q (w 0x7dc4ec400b80e2 0x107420c8b9503ea 0x308c43185191452 0x2c2aa85a90aea) (w 0x85400286eb0f02 0x3c417d88a30a56 0x10c4135886b1026 0x17ac273853300aa))) (q (q (w 0x325a002c0590002 0x35fc57d8b471672 0x1bc454f86931682 0x26ba005c2b90006) (w 0x28a427c80790712 0x139c6b78c231986 0x2c42ba8d730252 0x8c15c806b0f8a)) (q (w 0x42f5881300e2 0x14dc217888d10d6 0x16400284331146 0x147a02ac00104d6) (w 0x190c13585631476 0x445180550cfa 0x15602c80050866 0x4078c5fb0809)))) (q (q (q (w 0x1372089c059000a 0xb1435280471752 0x14ac0388a6b0456 0xb140714185842a) (w 0x1ab447a869104c6 0x2c401141878d4a 0x26140b185190aea 0x97411785e5030e)) (q (w 0x17ac14781850292 0x34410a80710bfa 0x154435826b1026 0x44c33e842f111a) (w 0x400280590866 0xe4c0838ca08163 0x944482851d057a 0x61606885eb0bca))) (q (q (w 0x61412e82a705e1 0x8ac4c2814902c6 0x854435852b0b32 0x616068826b1026) (w 0x61435586ed0639 0x85405880ff0252 0x9ac2fe881300e2 0x10cc43580550226)) (q (w 0x1602c8001000a 0x30fc24f84990685 0x23f44918d6b065e 0x1d443a78693128a) (w 0xec40018b1d0eb6 0x207c472802280ab 0x2c6002868915a6 0x17f4058854f0045))))) (q (q (q (q (w 0x1642048435080a 0x17ec00080050972 0x26c002812d00b2 0x8ec14582208163) (w 0x12fc55881bb07ba 0xa345ff8add0b1e 0x17ac21787e909ce 0x14dc00280590002)) (q (w 0x39458d863a8227 0x4a405a813115aa 0x18044b98901092a 0x15d42f4828b0856) (w 0x2b400c8af11562 0xa340dd823b150e 0x132c5ff858f0002 0x12e402c84350626))) (q (q (w 0x139c29b85eb000a 0x6142ef8a88830b 0x2c4089823b1562 0x163c000828d0376) (w 0x2ca0c2c00517fe 0x105c20e82df0516 0x2a1c1798185172e 0x14dc2f581bb0476)) (q (w 0x2b4000828d09ce 0x1640588113086a 0x145ff858f0972 0x245417b867a8167) (w 0x14dc05980110282 0xa7a059c0b10226 0x82c108859f1172 0x1bc44f68b951776)))) (q (q (q (w 0xd0c3ad875305ce 0x35ac52e82e10e06 0x4b457c8003167a 0x44e15c8dcb0762) (w 0x82c108827312d9 0x1d6c5ca82cd19b2 0x44c34886930dde 0xc47a89231b96)) (q (w 0x44e09682b915f2 0x35ac66c8a6d0985 0xec408986890e9e 0x205c407881b15f2) (w 0x44e15c812d0006 0x35ac5a38bb10659 0x1d6c3a9869313da 0xcdc66c83a905ce))) (q (q (w 0x15d445b888508e6 0x44c0388bff021e 0x1400184fd025a 0x164000861501e2) (w 0x336449c8d0c8227 0x232444284730c06 0x43c2178575116e 0x4b402c83f917fe)) (q (w 0x1544074185800a 0x205c40f881b085e 0x44c09681851022 0x2c400280590166) (w 0x9e001802680ab 0x15604d80550045 0x2872058cbff0009 0x47c094813115aa)))))))) (q (q (q (q (q (w 0xe6c1cb84cb02c6 0x2d8c52f8d21050a 0x2c40fe84e70582 0x26c02a82b10bd6) (w 0x4b400240b18a66 0x44e48084ee8167 0x6161ee83e10869 0xf940c3c01909d1)) (q (w 0x4c456a80e4831b 0x13bc0898973016a 0x139c3d38185031a 0x1425c80590bd6) (w 0x8ec04d80b10166 0xa14143827b0002 0x34343d9869300aa 0x2c42ba858d0582))) (q (q (w 0x2ffc011860300aa 0x6343d34113800a 0x8ec1438a8706aa 0x2ffc2ba82c108e6) (w 0x22fc44c80ad09ce 0x15400085eb103e 0x1401180b10136 0x3c427f41138226)) (q (w 0x16400081130c86 0x2b62058c09b0162 0x10d459680f10d12 0x2c4204849d14ce) (w 0xac404d80230166 0x12e402c800100aa 0x2c64338055800a 0x21a448581c50045)))) (q (q (q (w 0x4b4058842f101a 0x21cc04d8537000a 0x3572058c05900aa 0x333c1468a9b0b1e) (w 0x14dc32184e717fe 0x14000861510e6 0x2c3d940b380aa 0x180c1c1863d0536)) (q (w 0x2ffc2ba80230572 0x21dc0968463101a 0x21bc00280b10166 0x2c6000826b00aa) (w 0x98c18d85591a31 0x3c621788688167 0x3552089c6f119ad 0x194a0c2c003168e))) (q (q (w 0x21c20c6c0b9017e 0x219a0dac999056e 0x112401141bf81e2 0x2c42cc80050972) (w 0x4135805507d2 0x6fc1518022838b 0x1540028059038a 0x2e643a789c0838b)) (q (w 0x127465e8911025a 0x127c0c289c883d7 0xae410a845515d6 0x11845ff8575025a) (w 0x7ac43781bf101a 0x71402a80590006 0x413580050162 0x92447d40058046))))) (q (q (q (w 0x2ec0df8055825a 0x10c443580050486 0x2c60818d9680b3 0x90c30a80590f75) (w 0x11141204059800a 0x18cc3d387f304fa 0x3714306844d1892 0x139c26481b1072e)) (q (w 0x90c21a86450a66 0x49a081c5eb000a 0x15c661805316c6 0x312405787f319ba) (w 0x14cc2738dc50c1a 0x17ac0028243086a 0x330433940538206 0x58c33940578726))) (q (q (w 0x1b1c47a805713ba 0x17ac319828f11de 0x2ec43d853309ce 0x9b2081c0050486) (w 0x6ec2c9851902f2 0x1fa402981030c1e 0x14cc27386451aa6 0x1412180bb086a)) (q (w 0x1eac65a40538bd6 0xb9414788470572 0x2fc431b862f0326 0x14c2b681071516) (w 0x14cc2738d530046 0x90c05d887b0182 0x14e21a8645000a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1474612),(1,67),(2,16711999540),(3,1153060609002692777),(4,9445872514449899380905),(5,1072094462028075529259024982048),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,77380587521266242058068052),(16,138555177050236),(17,16711999614),(19,4612194983465907298377),(21,1265580220942229536),(23,21104029996760417688589353667739050050),(24,172884213733461341704997803754207933120544),(25,67798335410198960808242130852264820780),(26,959370086870974611),(28,9187514498681872752846),(31,111225861386506744732450857),(33,7231862348606625349765),(35,227054990180414),(36,1085469776657268881),(37,4686022491608038694997),(38,1121523314164293729),(39,1121517267924459716),(41,76473745609626477422887124),(42,1121523307318517813),(43,767597181855171776105563086901),(44,1139547610426318920),(45,7305658333200229924999),(47,8389091360),(50,89464347903039054343880711),(53,4161085457),(55,8892253978219376681096),(57,1153045214162190541),(62,4259959615288764853432949037710638348119851070),(66,11073994836),(72,170431214952489),(73,13208337187766832341039),(75,170431215026217),(77,16711491636),(80,114860939934234693262360653),(81,4990047236500343923830606893908018),(82,9187478468785342161058),(83,4686036006802081357844),(84,571994494808431418821982707844),(85,594278926303732231058777817224),(86,132506655056079),(87,75566940541929766276989083),(88,344406633790938754329593103755995847753896),(89,7708083209995093001420355211173892),(93,1139537711398051893),(97,131951194325124),(98,21103786620225480697436294949458362421),(99,131953543258246),(100,131955690741894),(101,572017632124321845),(105,72541747931474690409611324),(115,1108005919353659542),(117,609131789255712101702833127477),(120,1121515618521759816),(122,9224371956933029675195),(123,508960090381336593),(124,9076798001593970188423),(125,77380107905922524700663953),(127,508939745993424904),(128,262468980437398880948345544710),(130,1950128466028879904),(131,136904701485220),(135,9187518942350196416553),(136,129757943062692),(137,238050777481264),(138,175930384195601),(139,169333179719700),(140,131956496638158),(141,1121514519011033236),(144,932349587209011350),(156,16979255381),(157,563003285440004149),(158,9445818460808271995045),(159,140754468946125),(161,9445746396066469290144),(162,117108928127037),(163,175929444237329),(165,1531277205459083284),(166,11363433067675876753413),(167,1315079681447624741),(168,1315075283132653572),(169,3579082731498989207584),(176,810742502202318980),(182,1121520016569286852),(183,67133782264491003214312282731416559692),(186,227057674961006),(190,131956026753228),(191,9335174024611935772819),(193,38387453470838591924379686),(195,981900731069595794),(196,40878466961410819600947843893285896328),(197,9076811514592278274183),(198,56494725384528361937416611274120404998),(199,1751958533391728684),(207,999896434793955470),(209,4686036006255144116265),(212,12101532530700077006853),(214,123709488275637),(215,1040433780048076967),(218,122113314174719611466252329),(219,188024743452742),(220,140752589643984),(221,102266259734690),(222,70126220951342823417462991),(223,1121515609998917704),(229,69276145475625),(231,1139535514053419196),(232,7637744768020833730696),(234,8560307163234766790804),(235,76171182140351088638034068),(241,128462463042712374295805999),(242,8302034751048126169233),(243,169330495365156),(244,1580810202880581638),(247,136905372737751),(248,557135586046667262227242877063),(253,7047444454062500708488),(256,517521505343009488080813179040),(260,119697677108564913964826656),(263,175930249420817),(267,13577312605488242360361),(278,9335065932723589333078),(282,463910897149280263),(284,9335174025163101184216),(288,102266662445202),(290,5132066196407804497628614035407016),(291,4169401049959086071849),(292,16711999551),(298,8302034753247350726801),(304,170428463538214),(308,3800466176181476409391),(314,1008862947822985257),(316,126035017979635242799349786),(319,20605326109423714648415534166020005954),(324,9076770979996205965462),(325,1108009767241474203),(326,132506654777517),(335,37480611392548597437677612),(338,38386863039906499495460884),(340,1139514621721690274),(343,139103657795686),(350,986405429000274068),(355,3445638017387039262688155848982772375653621804),(356,138546787311701),(361,80273342496835),(363,262474421489161483201370275844),(364,841831266642862133021472489478),(365,1333122119449780260),(366,887298196832829572),(367,896305396087570564),(369,124804368744580),(374,136354543165644),(375,1459212463857246212),(379,116561924366468),(388,3911169158622877384757),(389,54504960150234700186564868084101873670),(394,13614165527149926465544),(395,126457663250566),(396,589328980125787105439928926342),(399,1139540463332327612),(401,138552828133500),(404,21103766337811040899765554716277588012),(407,114860497212371975625351241),(412,20804788274),(414,1139547610023633084),(416,20804788277),(417,15053020595190753755202),(419,923326993851793540),(421,421967749342159459622588177011004198264836),(422,932334193106534532),(424,986377388634980484),(425,1824004582758588422),(427,307041169708493863709477290050),(430,15385147574503101579341),(432,609139043437913678974645813416),(439,29058932756),(442,20804427814),(445,115465402853049207104331808),(447,124826276857169123924820030),(449,572025878327296032),(450,1842030525603495980),(451,4685981958111276752969),(455,762596756419350460650466983942),(458,1004422578101199045),(460,1035944469373296661),(462,72846562295392469364818062),(475,7748766872050630666602952947908646),(482,77380587593332631518183569),(485,34155954870293305093595168),(492,609139043437913678974645805224),(498,74357276762474696936931475),(499,981902380739747986),(513,1052357243690982083009507115055),(515,314470925711982435748956061728),(517,38387453524891684869693513),(519,20805132360),(522,15680241429891399680048),(527,3925312289969836740056860765980560415600672786),(529,999917878962077846),(532,3121521),(542,1121523315238412495),(543,1531276106215890964),(549,8892371094902989766861),(551,436899746758787092),(552,139104395993269),(553,38388006967723750465118228),(564,269902968640626434002379194434),(565,1567320846489067604),(566,38387896273771601955635238),(585,120411020501140),(596,311992929939422362203222278210),(598,19931840550),(614,38388006936212298646732841),(616,77380587593332082232074402),(622,4169292957519238733862),(626,138554573168781),(629,1157557611426283683),(630,176477454991367),(636,609136625549358436973670629510),(639,77380587629366378084597928),(644,108203030288100962167283753),(645,468430991934406694),(647,972894631594934405),(648,32988570320916),(649,972895731307806868),(650,1376309),(653,1071984270166769830),(655,9445872513350387859624),(656,14020088513048997437500),(663,34156213174242234534854688),(664,1481734860644581396),(678,4686036006804967202857),(679,15238055566999756218455),(680,170436315299878),(687,1639371844329504812),(688,4575283464424686731308),(692,169330495414325),(693,9445872508950931685538),(697,1135039063399170220),(707,1010191112170163810792387452994),(709,175932665479228),(714,131957436039342),(715,596759340739570269703627743372),(722,114859316620748507757060116),(728,508960090515554321),(730,2576170584952838601561957374214188),(733,93089723346285693870686214),(747,53332622835720),(760,77380144799408472895103136),(761,1121532105357598761),(763,4685981958111478079529),(773,572013783833526319),(785,1441220606745362485),(788,68723637919776),(790,1139547611097366716),(796,222108462866476),(799,12987079838376689000521),(811,75264524615086170844102863),(812,20737048614),(813,3449113),(815,1020088284738206932730942390277),(816,1823994134176776196),(817,436883251936886804),(818,1842008532686258180),(819,65592084914381524554621062),(820,1751958533056086060),(821,15385147558008749203476),(822,11879637126),(824,1769972931565568044),(825,20804182054),(826,153937332576288),(827,3579091736498750930976),(828,77682819084264536679022688),(829,136904701411492),(830,138555176222816),(832,124826092160020613624643610),(833,14020966716627682312237),(835,841831266642862133021270769670),(838,990909028627644563),(840,3514649),(841,3547417),(842,3219739),(843,4686036004053436563488),(844,1747420847360221188),(845,3252517),(849,136354543149262),(852,8523404687681584226503),(853,3481897),(855,3547433),(856,1153060608667295932),(857,14499618272979467206722),(858,1139528917520515253),(859,122609976647877),(860,5192893617573409693003521182269524),(862,14942340130748496445506),(863,277330607474187983474303238160),(865,178677753569324),(866,123616797346970017514979344),(869,68725651447861),(872,3547445),(873,139102718173331),(879,56494705102122083274512523221138948116),(880,153936526999569),(882,80273342496875),(888,3547457),(889,3252549),(890,8892407117650882560162),(891,9076838537839242788999),(892,1639378441399410732),(893,1400689311288639550),(895,1153060607593439420),(896,3318087),(900,38387564200843729929895953),(901,3481929),(902,10920940906132697063462),(904,16980148387),(905,3318111),(906,14610298737421724516418),(907,756685010740740136),(908,1769950940997263366),(909,954843394345042004),(910,1134987379439861884),(911,80273342496894),(915,391859901523525685),(917,116561924366501),(919,262472306053458114634320543810),(923,3837283095438514454536),(925,594281344893407867997734977670),(927,1842034377115516977),(928,963850593599782998),(931,1580821747216007212),(932,1035908187637710950),(933,1008886589873487968),(939,391859901523542054),(940,15089999660526044921902),(942,80273342496840),(943,38387564205356127059689510),(945,3449191),(946,3481959),(947,132506990731428),(954,1387137825576951828),(961,3481969),(962,309519165997544756919897989124),(965,227056332455986),(966,51177427936563469212387987540404125700),(967,8276094665860639745236720230613024),(968,136354073264332),(969,63144820480369490933441471402446651424),(970,1139534415213011092),(971,572025878461734974),(972,68010121075104611535298600),(974,270245118056071188),(975,188022797295635),(979,1126036811544150194),(980,479138344104290253687573984152316280881156),(986,567611759686290798621655510148736522666028),(988,1139547609352544404),(990,8892375605649576943782),(1000,9445746396616225054880),(1002,9335137996365679403184),(1004,572025879401029680),(1006,62127306424337),(1008,15385147558008749203492),(1009,1121518367436087446),(1013,229260254863442),(1015,1153058410315260120),(1017,74357793388417197140459718),(1018,1585329197751697481),(1020,1966243),(1021,9445872495206566863053),(1023,15053034108739421585474),(1025,1139543211977121961),(1036,14093884496543895789647),(1042,99136086640987943144554504),(1049,69827377741911),(1052,1585335794821406800),(1059,15384967400829514850324),(1061,77380587498732848208527522),(1064,131957436039345),(1065,1139547611097522392),(1066,1720444883154198590),(1070,136349240836228),(1072,238718270457511956),(1074,1441214007192395808),(1089,572025879736934453),(1097,69825901371479),(1104,33853944816841031409844268),(1110,153937332297736),(1116,210015244632123),(1118,13577312602189103489072),(1120,111225861386504544165945392),(1122,262472305979671137240172052546),(1129,12618036868861838114889),(1130,3813571725788089097428966604677465285943738412),(1131,1139548160517644349),(1133,23689691156),(1134,4612122919273994035232),(1135,1720444885033271358),(1136,188022797295701),(1137,114860497212369227316109380),(1138,69827377766487),(1140,423386198426517524),(1143,169330495422517),(1144,3383639),(1145,4169428084752600719427),(1146,3383607),(1147,2547993),(1148,34088417493012),(1149,46733405364256),(1150,3416445),(1151,37783101264009320020279328),(1153,1261048031395184645),(1155,14093884496544566927422),(1156,1153060609606951132),(1157,9335174030110903410785),(1158,77380144848956865694212241),(1159,24093122670),(1161,14906410425567597264928),(1162,15570935971),(1163,3468379732013882802196),(1164,3837283095438648672264),(1165,77380587629354832205881492),(1166,20804255797),(1167,3394592769464282193940),(1168,972894631594008597),(1169,3383679),(1170,3137917),(1171,314474553079800153585719410768),(1174,1153060609405583580),(1175,9445746394417134674080),(1176,3800443658184346378260),(1177,563012082002665504),(1181,1724931989905735712),(1182,122113314269300151577575456),(1183,3121461),(1185,37480722203628425615786028),(1186,3416405),(1189,3514721),(1193,9335043388883439091857),(1195,14094852773213029253207),(1196,999887088206897294),(1197,210015244730462),(1198,3137857),(1199,9445818447612454764713),(1200,571984643688284192),(1201,436896997912944672),(1202,3137905),(1203,71939646596776409689276550),(1204,1153060609002799292),(1205,15200626076827186176032),(1206,262470492037476332793191841836),(1207,2287666510258040504352),(1208,1153060609606779061),(1210,1139529467276443796),(1211,34088887427092),(1212,3416373),(1213,1153060609002676412),(1216,572019281996005417),(1217,29319845709414273399390228),(1218,10920981438529343397926),(1219,3514709),(1221,3383655),(1222,16980336855),(1223,9335137999664684212432),(1224,9335052421375286984858),(1225,9445872508952140120240),(1226,2793753),(1227,3023129),(1228,1819512527466643500),(1229,1013429776952729726),(1230,13208364209916567248966),(1232,38388006967746290587664416),(1233,76171182117836391183908996),(1235,15237506058024617959494),(1236,1391681012522254396),(1237,1445688469291941908),(1238,38387453493361538668937248),(1239,8892267488468502978696),(1240,238052790648870),(1243,3121463),(1245,127558517137613),(1246,170432825565222),(1247,92368641335345),(1250,1139548159443697837),(1251,170432825540646),(1252,123314344747336099095494722),(1253,571990141380640800),(1254,4686035995257343541280),(1255,37782769222598398914625544),(1256,3137895),(1257,16980435107),(1258,1400688211777126460),(1259,102770058275970783923052564),(1262,136904701427878),(1263,1044959372659425413),(1266,3449175),(1267,4686035992510108131401),(1268,1724930340168548422),(1269,68725986992181),(1270,3449161),(1271,36558131129543863999969552932295409672),(1273,12101573063096723341353),(1274,14429888659),(1280,999903580948422798),(1281,37783433305411993916112928),(1284,8523395679932774629508),(1286,169328817643556),(1287,1878069772278399036),(1291,7674638256168252833927),(1292,8302025743848468381841),(1294,34087410860040),(1295,12544222866021097775177),(1296,170428463489062),(1297,139100905914530),(1299,95668787273862),(1301,1724931989905834064),(1302,3121495),(1303,3514711),(1305,208915598762037),(1306,391858252256002086),(1307,1783483730447679532),(1310,77380440041898041254002900),(1311,328796860410282016),(1312,277331515939624790701357154348),(1313,9076811514592278274246),(1314,1711437685778513980),(1315,37782916796576829731733536),(1317,194067963543584),(1318,936845489248239752),(1319,117661570228358),(1321,153936526999559),(1323,262463237744544753136515039236),(1324,2287666510258040471572),(1325,1153058409375523029),(1326,12987016787981905764384),(1328,238048294379556),(1329,314470321470415540720478142508),(1330,4612235516959716245536),(1331,572025878663061566),(1332,423386199231971366),(1335,279807698323500495343442067494),(1336,9335047913926496157736),(1337,1711436586065731629),(1338,1787965337157812228),(1339,3514697),(1341,77380144799408473029337248),(1342,9445854497302006997205),(1346,36875853429412795251048468),(1347,9076816018191838306482),(1349,8707908162161353261224),(1350,76472675441738631538278548),(1352,1531305793096949828),(1353,20804788262),(1354,170435576922150),(1355,1139547610023706840),(1356,1387155418031472676),(1359,3547447),(1360,279807698175895012607363776544),(1361,227055460081702),(1363,11274805288),(1364,12101573072442572193833),(1365,1711498158918287452),(1366,18791276552),(1368,103915996954786),(1370,1157562001888608368),(1371,8855473099851636269140),(1372,77380587498732848476881044),(1375,2531609),(1376,1035945576267300947),(1377,69825498619957),(1378,2695449),(1379,180871810416648),(1380,1139538264241578148),(1381,1080981565830127687),(1383,309517049676330112222436499502),(1384,4990069519723467428909853051265186),(1385,153936527171616),(1386,92368641007625),(1387,3579082725447983857672),(1389,12987070831176427577376),(1391,1657456611449176161),(1393,13208377720165357969481),(1394,131956831232041),(1397,4685968442362444513312),(1399,8781650092566125265041),(1402,1720444885033402430),(1403,38388006895683750760792096),(1404,4685909893919564873760),(1405,20804255763),(1406,12987079838376621940768),(1409,13208337187768711561257),(1410,9335115471767049961634),(1411,990910679573217461),(1412,1139529467276443829),(1414,136354408882380),(1415,74962477587087005037723798),(1417,1720545490481061935),(1422,12987070831176964505632),(1424,990910679573217301),(1425,208915598762076),(1426,1711436584052031547),(1427,136353871487108),(1428,1720444884831576111),(1429,1080990362929848399),(1431,1139542110049312935),(1432,9335133486711153532949),(1433,33249297426088229769650238),(1435,208915598639163),(1439,990910129817288852),(1441,108312969494662),(1442,131956831748201),(1443,153934379614215),(1445,990910129816895621),(1447,1720444884026376251),(1449,1085494518219399313),(1452,1819512527466668073),(1453,981902380337037398),(1454,31434358922440823179313160),(1455,1711471770773463132),(1456,1441214007326769193),(1457,131957436039359),(1458,172882219891467664331114629535527541915680),(1460,7674638256168252850309),(1461,122113314206249756928679968),(1462,1153060609002537147),(1463,122113314269304002955354144),(1465,2793783),(1467,13577884560991651110985),(1468,122408425186410819356295234),(1470,1121517267924459668),(1471,1720563082667499607),(1472,1860118046267129918),(1473,1139543212379840724),(1474,3837138962656239288328),(1477,12987070831177568526368),(1478,76473708756679523212951740),(1479,3579091732647238598664),(1481,69823015329840),(1482,175930383663136),(1486,32988905865236),(1488,1720506464261365885),(1489,8117490733720645304465),(1490,8892267488468502978700),(1491,6493974569610130817159),(1493,127007888580741),(1498,7768326305024339494601952006914054),(1501,6653437518339196800118881595760708),(1502,1787969188669833225),(1503,170431214927919),(1505,51509735027119074660946957828498800644),(1508,1711436586065690677),(1509,1139547611097366589),(1510,12987016787982040137801),(1511,9076798002144061571207),(1512,262470492295739760873408970758),(1513,1139547610023633044),(1515,1002765588071216758497387053122),(1516,124255820685381),(1517,609136020532996765652402487430),(1518,93392729681549981940858900),(1519,1585320401322975249),(1520,14093884491596093440062),(1523,1085495068713197741),(1524,27717001269),(1526,170428396429350),(1528,136905037242564),(1530,9076770979996407218326),(1531,815243901531111464),(1532,7859128219301800099880),(1533,1153060607593504956),(1534,13577600837514064396392),(1535,136905171460193),(1536,56826646987983072070380302455825514500),(1537,14130714927699797540944),(1538,38387564205347329960124424),(1539,9335137998564702724284),(1541,563003285842878496),(1542,14020966716625668907040),(1545,1126035162276708530),(1546,169328817643540),(1549,18791276564),(1551,1139538264241643693),(1552,120960776315027),(1553,136905171460294),(1554,572024229797994543),(1557,4612163447822349778997),(1559,170982581944430),(1560,999917878962151559),(1561,1044959372592316565),(1562,8302034753247350751377),(1564,14093884498193834369086),(1565,139103724478633),(1566,16644177929),(1567,210015244755038),(1571,1585320401457250321),(1573,18791079953),(1574,311992929976338370547801489474),(1576,1540287703248683081),(1577,972894631594926228),(1579,1139548160517742780),(1580,34088887402528),(1583,1121528813937500375),(1584,75264192600716641195188359),(1585,9445818456959444689056),(1586,572019278640160788),(1587,1139543212446990500),(1588,1153058409979633880),(1589,140754200355032),(1591,61147003104704681136571173945312116802),(1593,13577312605488242302993),(1594,1121518367436087431),(1595,169333179981877),(1596,314473646385412920766806753312),(1598,1711436586065559597),(1599,1040455223477985427),(1603,1135039063399170237),(1604,309519165997544756919495245870),(1605,2576128491667288936085707345477676),(1608,9335174030110970544343),(1610,307041169708493863709275947074),(1612,3136225748696426758176),(1613,1153060607593136290),(1614,111225344864159682557190192),(1615,127008022798471),(1616,1008926177124515936),(1619,15238406781248694181926),(1621,1711436584253612092),(1622,14228693133),(1623,119687567288493311217205314),(1624,13503521126143398363185),(1627,14093884498193834369118),(1628,1441220607819104301),(1629,2865988803515609755594741450668489226658807944),(1631,8707908162163501007045),(1633,9076870068535266394247),(1634,111225344864159681416142893),(1635,13577312605488242360365),(1637,119861063303365),(1638,279808000370424893023302664236),(1641,116561924366485),(1643,175928370511920),(1644,12986944723789791436832),(1647,1711436585126027349),(1648,1842030525804879918),(1649,15827783844637757161492),(1650,311994441502547770308997775426),(1654,11807303344999421444116),(1657,945894393560867997995703517246),(1658,15385147574503235821645),(1659,120960776315013),(1660,13208422760010325221414),(1663,2031679),(1664,12544200348022356475909),(1665,111225344837124888237309997),(1667,69825498636373),(1669,8117549295912521187534),(1670,210015244730478),(1672,76171182140351089174904980),(1673,423386198627844103),(1674,10920940892388331790341),(1675,75264524615085071063580817),(1677,13208364209916567142441),(1680,74357793388417197140197542),(1681,139103120875733),(1682,2535563671855448907461402672087084),(1684,119860593524808),(1687,1035947774888738918),(1688,69825498636341),(1689,132506319167657),(1690,981897982156013608),(1691,1711436585126035509),(1692,8707908162163903733966),(1694,1117019159009239113),(1695,1819512527668027438),(1696,1008905279020638229),(1697,1139543212446744740),(1698,1139543210030604452),(1701,139104865665236),(1703,77380587593326034985533609),(1704,8302030245798761267240),(1705,9445872504003532390573),(1707,111225344837137533896097839),(1709,9445818456959444811921),(1711,1842018981268070406),(1712,14093884496544566591535),(1713,11363685274753373192237),(1714,12101532537847171063878),(1715,75264155684703894810968198),(1716,468430991934406697),(1717,15090697706924220629024),(1720,1013429776952729672),(1722,74357830281905344559308966),(1723,56630687899689),(1724,8892407130847169839230),(1725,1117016417277452433),(1726,51081027052380305136082983),(1727,1441221702901375008),(1729,11474352243242302980116),(1730,77380144848956864553672879),(1732,3023169),(1733,810742502202318983),(1734,61147003104704681136526135748672733228),(1736,27917795378),(1737,8560307160485383684229),(1738,812186592599899358982828531782),(1742,1842008535035191302),(1743,4612122914325990211604),(1744,202864056565808),(1745,5050929127934815293999836757803145),(1748,1153060607928680610),(1749,56494339993990114379708428226505752596),(1750,279807698175895001061283725344),(1751,68010194893611054184792209),(1752,1540287703718486023),(1753,9187491980683735900322),(1757,9445872500154973249752),(1760,116557896908809),(1761,9335119974269850337366),(1763,1035947775090065607),(1764,1153060607929024727),(1765,14093884491595690663998),(1766,57181517570055),(1767,2576175536713622981926657091674158),(1771,1121528813870391512),(1772,4361203391989789400602839052197981),(1773,4685981958111478079561),(1775,37783470270965980770877486),(1778,139104396042404),(1779,1013431976446238865),(1781,15839592611),(1784,1531274456545263635),(1785,126457864577158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2596468 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14cc2738cbf17e1 0x145c0c982448207 0x1b1c47a805713ba 0x139c2f5814903ce) (w 0x90c05d887b0a66 0xa0c0904057800a 0xf9c06d87a70482 0x19ec17b800f001a)) (q (w 0x40c31280af00ae 0x12142678b83045a 0x17ac21a805308ea 0x139c00282430176) (w 0x64c6c58a26801f 0x14e1c9859313ba 0x2fc433d8b5b0ade 0x2ffc1fd84790916))) (q (q (w 0x2ec0078433111a 0x14a02bc0050486 0x13e2029c0050486 0x36273800d1756) (w 0x2be1ee860d1825 0x9040578dc31a71 0x542ca81b3015f 0x340b081931ace)) (q (w 0x2ec2f58d5300a6 0x14cc27380050486 0x36e1ef817e801b 0x242c5ff85fb0019) (w 0x2ec0078433111a 0x3602b80050486 0x5ec38589f31021 0x5fc33982dd0db2)))) (q (q (q (w 0x164c4ee81bb02c6 0xec45ff87e90726 0x223402c890b112a 0x1412180bb0866) (w 0x139c2998ac913be 0x3433d83f505ca 0x43c4084057801e 0x43e00282430176)) (q (w 0x622090c1b30b29 0x43c09081af1b46 0x22540068ac900ae 0x10cc4468bff1216) (w 0x1fa42738533001e 0x1412180bb0bd6 0x2804061400d80b2 0x5f2007c41d0832))) (q (q (w 0x13fa02bc47d0922 0x34217864309a2 0x364c007405993a6 0x21445b187f303fe) (w 0x327c0d781bb12ce 0x14cc27385eb1876 0x3e006805913a6 0x2a2a058c0b102f9)) (q (w 0x3c058856d07b2 0x10bc00282430bd6 0x16429984e7001a 0x139c2f58360801f) (w 0x115a058c1b30a66 0xa2c3f9841900ae 0x14cc27385eb07c2 0x3402c800f0c1e))))) (q (q (q (q (w 0xb741f1817e80af 0x15b40838bf102b6 0x2c464f805702fa 0x1644e9800d001e) (w 0x15e5b983f0801f 0x2c643e80c1137a 0x6ec51180ef0215 0x40c2b789d303f2)) (q (w 0x19ec6568c33068a 0x327c1f180c302b6 0x1aa428b824513ba 0x14cc27385eb0862) (w 0x14121800d085e 0x1f02085c059001e 0x60c4b088850432 0x11643368099025a))) (q (q (w 0x32b401b80b10216 0x30c0ad867b05ca 0x8c11883cf07c6 0xe342ba89dd02c6) (w 0x145c1228c9f0736 0x139c2f584310d52 0x90c21780590a66 0x166006800f000a)) (q (w 0x38c06081311b81 0x1b6c094869101be 0x1e9c14182650246 0x6ec30780590516) (w 0x58c0fc83970736 0x40c4ee85170ade 0x274c00783450d52 0x8c42f584e70a66)))) (q (q (q (w 0x342178431000a 0x2962007cc6b001b 0x122c0be40598522 0x2a466540b188f2) (w 0x2eac027874b0207 0x6f413680b1193e 0x19e41ed84e70a66 0x14121800f0c8a)) (q (w 0x42e00688530ff2 0x293c0d98015015d 0x5627387f30b2a 0x6ec0bd80db0e81) (w 0x17ac00a85931a42 0x1fe400282430176 0x14cc273800d10a6 0x13a00acbab1876))) (q (q (w 0x327c05880c30206 0x2eac00a83db037a 0x139c2998bff04da 0x1fe400282430216) (w 0x282200ac00d10a6 0x219c1d889ad092a 0x1fcc428804d1b26 0x2ec43d87f90bd6)) (q (w 0x9b42738853110a 0xae409680050486 0x21f45ff85750046 0x5400685330472) (w 0x2646e080e2809b 0x1b6c061803b0d22 0xf8c33d8197032a 0xe6c02989dd0682)))))) (q (q (q (q (q (w 0x13418681bd071a 0x2ffc0968c3b193e 0x8e443e802304da 0x5443d84e70a66) (w 0x214c00282430176 0xb9402b4015801a 0xf3c33d816304ca 0xc340de805313ba)) (q (w 0x139c00a80c10462 0x90c1368c3b0a66 0x1201dc00d000a 0x14e00a804d80aa) (w 0x2e0202ac5150009 0x282428c86c7092a 0x5240ad819303ce 0xec611405789ce))) (q (q (w 0x15c0838ca1061a 0x263442987f90bd6 0x8c15c82430cf2 0x19140298005002a) (w 0x3402a853b001e 0x2b4411f83e4801b 0x564f5887a801f 0xee3018c2f0681)) (q (w 0xf442a585491509 0x14e11880c10612 0x3941f983250989 0x16cc0548d3880ab) (w 0x2ffc0568c9f0e3a 0x3440084e71756 0x14121826d18d2 0x143a02bc42f0a6e)))) (q (q (q (w 0x2661ed842f087a 0x10bc63580570c9d 0x222202bc4b9001a 0x1360068057009a) (w 0x1202bc8db1639 0x72057c04d13d6 0x2a60548c21091a 0xd1c1a880eb1af1)) (q (w 0x15d405480c305be 0x13ac3fc40a987b6 0x2eac52d81bd0152 0x142f5842f07b6) (w 0x2a664f853309ce 0x13d40a4824912dd 0x92434b80228177 0x4b40ad84f50aaa))) (q (q (w 0x14cc27380050532 0x34cc2b2800e81b7 0x1f02007c4e7015a 0x80c10c819b149a) (w 0xec4297810706ca 0x3c44289a309ca 0x4b400685eb0aaa 0x2ffc2ba853309ce)) (q (w 0x327c38d88670fca 0x8c405480db0176 0x1414c812d015e 0x2ffc29984e7009a) (w 0x3e002824304da 0x1a0a026c299014d 0x1b4416386e90f4a 0x23bc233845f12f2))))) (q (q (q (q (w 0xae430182990006 0x9b464f82dc814f 0x10bc04c804f1842 0x28c22c80a710fa) (w 0x1fb444f82990046 0x19f411882430bd6 0x14cc2738005001a 0x375c63f80c28133)) (q (w 0x14cc21884e718c2 0x58c4d887a48147 0xdc2aa8cbb0c36 0x56c33d810709ea) (w 0x8c42f582990146 0x31ac2738005001a 0x14cc01186030862 0x3c33e809904da))) (q (q (w 0x3e00680050486 0x224436580a70045 0x21ec002800d1132 0x2dc5da4099801e) (w 0xae42ba84530c7a 0x11466181810c06 0x33dc3a0826d0046 0x375c44a84e70a66)) (q (w 0x26424184331842 0x90c00185eb0532 0x3400788990462 0x25743114099800a) (w 0x8c30182b91a1a 0x3444c8bff0aea 0x3c04c888d000a 0x186c49f8c14801f)))) (q (q (q (w 0xec2ce89d48133 0x180c14c8b930682 0x8a051c0050046 0x3c00280a79a62) (w 0x28e00680a30cfa 0x3400280a70cf9 0x358c30d400d801e 0x13f40d140a7853a)) (q (w 0x2a6051800d000a 0x23f43bd80a70d89 0x784658812b12f2 0xec31486d50946) (w 0x2e4c15c83411066 0x8c427e80a90532 0x3430180a3000a 0x992002c00f0046))) (q (q (w 0x23d43c580531afa 0xa6447787270d8e 0xf4409c82c90462 0x3e2588868801b) (w 0x32a011ca9f0681 0x15dc13580010572 0x14436887310f2 0x200c33e4053892a)) (q (w 0xd0454f87b3187e 0x125425c826b0002 0x3a029c05310f2 0x219c1358001001a) (w 0x360c207400d80a6 0x20f413580010182 0x21a4433800f90de 0x82029c4330862))))))) (q (q (q (q (q (q (w 0x17fc43986451106 0x443485ed03de 0x219c2a0826b001e 0x14c43c800510da) (w 0x17645908976801f 0x150c32485ff0906 0x21b4441829910e6 0x40078053000a)) (q (w 0x28e43c82b904d6 0x23d443986e70229 0x34a43df83410776 0x36ec26b87fb1ae2) (w 0x28c33e86450902 0x3425c826b0002 0x36007805310f2 0x3e1f180d70849))) (q (q (w 0x17fa029c2b90c51 0xae452c40a38c8a 0xacc0c740a98462 0x2ee2f68a42815f) (w 0x125425883871021 0x1ecc3b48cf28197 0xf8425a80f481b7 0x40e6a88d0a81eb)) (q (w 0x32da083c3871019 0x155c6ca410b9456 0x48654f8a20821f 0x292091cddb1019) (w 0x48c40a41278d6e 0xbd4289417f800a 0x1a405e80e08307 0x5c40b98100830b)))) (q (q (q (w 0x62665587928203 0x8dc0808d251261 0x32e459982630af2 0x1ce454f850b02e2) (w 0x63e17f83d10822 0x1c5a0c9c0051039 0x6b4000419585ea 0x66e0688000832f)) (q (w 0x1440a41a38532 0x208440d864b0aee 0x6be2578656835b 0x207c41082990151) (w 0x10bc1ed8c53016a 0x27ac40741b1825a 0x5d20d8c81f0362 0xa6c149868914c6))) (q (q (w 0x127c1a183831ad6 0x203c23180310932 0x1440a88171012 0x5d6406812d0c06) (w 0x5d41ed80d118a5 0x346000882106aa 0xa4c531816f0c79 0x4b430189cd0536)) (q (w 0x12645bc8aa708c6 0x203c23180318062 0x6c409680d1085e 0x205c40485991042) (w 0xd540028815103e 0x205c013880c81a3 0x5d6407816f9036 0x203c40f80d102dd))))) (q (q (q (q (w 0x1dd4105878c82df 0x18c37886d105a2 0x130c5c7875b00d2 0x203401c83b1092a) (w 0x4b400288171012 0x314c0d180b5068a 0x314c0cd842f07b6 0x206c0b7842f07b6)) (q (w 0x208201cc81f01a2 0x204400288151126 0x54a01cc03901a3 0x77c46a415388ba) (w 0x188c16885d10466 0x1bbc1258ced08ba 0x1a444bc866b11e2 0x4b414c868b0d12))) (q (q (w 0x52c1b7872c82df 0x12d469a414b9022 0x3645fb41b18512 0x108c1878bf68367) (w 0x6cc0738d35096e 0xe440f89eb0002 0x6c43f141b38bda 0x20d8c3db0bda)) (q (w 0x6c406c8bf900a6 0x203c01c8821025a 0x19aa0d8c81f0366 0x6ce345816f08ca) (w 0x205440b88090336 0x203c0d18811000a 0x2d406f80b50296 0x21c0cf414b825a)))) (q (q (q (w 0x1a2c01587b4833f 0x37c2e483d30742 0x5d42cc8d9f00ae 0x4b405a88171012) (w 0x10bc4078463101a 0x15e40f814b0362 0x15c17383a91305 0x10bc406880f08c6)) (q (w 0x2d4096814b0362 0x2efc1044057903e 0x1440a8809177a 0xbc410414b88c6) (w 0x287c2e8814b065a 0x251447e89ed0172 0x1d4c4c186f1153e 0x33641d4875b0ea2))) (q (q (w 0x205440b880905ce 0xbe4068463000a 0x52e1d68557148d 0x2082017c02f103d) (w 0x205423188090062 0x203440b8027000a 0x203c096802f103e 0x111c25b8d34805f)) (q (w 0x31d406b81948063 0x46c01c80310fc6 0xbe02b802f16fa 0xc6096816f01c9) (w 0x280a01cc8d31019 0x34202bc60508ba 0x379c69a40d1805e 0x20b7c4b101ce)))))) (q (q (q (q (q (w 0x9740004175854e 0x35612180d4832b 0x2066c0cd0001 0x96c00041a384b2) (w 0x55e0ab80008363 0x20dec23b0001 0x56400041c58542 0x5760ae800082b3)) (q (w 0x9ba0afc15f0001 0x90c0b041df8486 0x7ae12b800082c3 0x20f6c2ab0001) (w 0x2ac400041f592e2 0x7e6154800083ef 0x20fecb090001 0x2ae400041ff93ea))) (q (q (w 0x84e59780008413 0x3502110c4510001 0x307c000422b8486 0x8ee6ec80008473) (w 0x1faa11ec73b0001 0x754000423f8486 0x9065f3800083ab 0x75a063c0c70001)) (q (w 0x1ad400041d78486 0xd601a80008487 0x2122c28d0001 0x174454c4001960e) (w 0x1443f424987e2 0xe043974251910e 0x94e301863d11be 0x2092019cd5f0065)))) (q (q (q (w 0x2f40a64257958e 0x5c41058960829b 0xe7c6018be084b3 0x15dc26d84e1092a) (w 0x96c09480a884b7 0x150453e892d0aaa 0x10cc05a828f0a2a 0x120415c8bd3067a)) (q (w 0x149444b88831132 0x261c57186de84b7 0x23bc36386cf1316 0x17243048633051e) (w 0x97606086010b8e 0xfcc1f8827f0669 0x16ec1c78bc3004a 0x25144f68afb03ce))) (q (q (w 0x5ac0b98a9f0da2 0x11b43d987ab0f5a 0x326c0ed825d120e 0x21ec0608c650912) (w 0x21143f4889104b6 0xae42bb85250462 0x191444688831132 0x220c44c888d112e)) (q (w 0x1a41748256804b 0x22e45e1896d017a 0x149447a892315f6 0x26b424c849f0462) (w 0x1ffa12bc5770762 0xb343fa85a719c2 0x95c373874f0efa 0x36b44d68211093e))))) (q (q (q (q (w 0x15dc292812d04b2 0x95e11883b10572 0x9661288139111d 0x7160de81c50329) (w 0x198212dc2930eb1 0x52a032ca5700ca 0x23f42d2414b88ca 0x4cc631425d92f2)) (q (w 0x9ae2e78b0284bf 0xb22136c563180d 0xbf4343426f8272 0x25e44a289d684e7) (w 0x2f241af855e84f7 0x225a13ec2990c3a 0x226213fc88f000a 0xa0e14782990d62))) (q (q (w 0x1b64236876519f1 0xa1615c89bd0aee 0xa1e0b582b908d9 0x1a62145c5270aee) (w 0xae45b240af815e 0x8640978dac851b 0xa861038d56825f 0x61e1ef83dd030d)) (q (w 0x7e63158d8503f1 0xa8e478892312ad 0xa9e06f8b471b39 0x267420642a98f1e) (w 0x15e418288f11316 0x15dc15142ab8936 0xe7c61a42a3893a 0x5740ca42c18f6e)))) (q (q (q (w 0xb161d98c4682bb 0x342a163c48d1745 0xf6c25a84b714e2 0x292164c81d085e) (w 0x20743e982c9091e 0xb7e1d889ac8593 0xbc40987d31b65 0x40a170c2c9103a)) (q (w 0xf6c17084af0956 0xb240178813085e 0x28640c34103903a 0x1454069800104aa) (w 0x180c21984830266 0x1440a85770b32 0x120c00040d3903a 0xcb456286e08593))) (q (q (w 0xffc20082e5016a 0x1edc56a818705fe 0x4d41cf83c1101a 0x205432b84db09ae) (w 0x10cc0818811000a 0x120c0c3c81d0c92 0x2cca069c0d31036 0x6b44068b45154e)) (q (w 0x40c384db079e 0x34c14c84830266 0x40c4088005102a 0x208430a881d0866) (w 0x2034384882081a7 0x206c09a89bf0f6e 0x1914240818709b6 0x1440a80d30042)))))))) (q (q (q (q (q (q (q (w 0x207421981031022 0x61e321851e81a7 0x204440e817f1041 0x5fe06988130206) (w 0x123c0bf851f1035 0x2074069881301a2 0x190c091881a82ff 0x204c068882102fe)) (q (w 0x2074002881501a6 0x2082069c1031022 0x20740028815070e 0x204440680d3092a) (w 0xe5c2de41238206 0x158c28f8a710716 0x206c32180d30a7a 0x2042091c81d0246))) (q (q (w 0x125441081031066 0x34e091881f01a6 0x34d406c8df30175 0x12c46f3816f09b2) (w 0x10c42f681371b5e 0x31cc408881d0f6e 0x13f44068b45070e 0x1ebc3c185770b32)) (q (w 0x23f452284631026 0x34c4078cb70f56 0x20345de865e8207 0x28dc34d8a75029e) (w 0x1d7c0b981710202 0x43403d8aa715f6 0x2a7c4918809102e 0x1eac47e8a730f66)))) (q (q (q (w 0xa3c14c82930c06 0x34c4078cb70206 0x34d4065825480f7 0x1edc2f68daf0316) (w 0x20341c38c731022 0x15dc2cc807b018e 0x40c14c87af0f06 0x207430a80d11026)) (q (w 0x41c408407b996e 0x2d1403d40cb8862 0x34440981330196 0x18542cc84fd103a) (w 0x15dc553864080f7 0x41e09682de8207 0x7241654123901a 0x48a0a7c2110b52))) (q (q (w 0x32c07d41238aee 0x4543db85990c8a 0x1ecc3788811103a 0x203c137881f0206) (w 0x204a03dc07b01a6 0x1ee553807b0246 0xbe0f7802f1025 0xbc40883d10071)) (q (w 0x203c4f2881d030e 0xe603d881b01a6 0x20441378aa711bd 0x2072065c0d3101e) (w 0xe43d680cb005e 0x207201cc07b1036 0x1ec40d8039030e 0x1ee06086e08073))))) (q (q (q (q (w 0x43201cc0391041 0x2052065c07f019a 0x169a01cc0390326 0x52412440fb8746) (w 0x30427984f505ca 0x2724096828c8247 0x203c4048817070a 0x368464e416f81a6)) (q (w 0x14940b782110392 0x84466b416f8aee 0x34342e48a1f12da 0x1df437889451246) (w 0x5bc2d387890efe 0x203c4048817154e 0x20542bb852501a6 0x4b466c416f8762))) (q (q (w 0x126424f816e82ff 0x2ec0c58316835b 0xdfa05dc5ed0862 0x9543db418b954e) (w 0x34d40c5877d18e6 0x12541bb837d0176 0x10c440a85770a4a 0x13646d787988317)) (q (w 0x125425281350876 0x19c43a288130812 0x16bc2d387b70386 0x204c218881718e6) (w 0x136c147858a8387 0x207c30086450c66 0x1bc42bb8c390c7a 0x2a9c3be89230f12)))) (q (q (q (w 0xb040e141c98862 0x10c40c581c918e6 0x12540d68813103a 0x20542bb85250072) (w 0x2ec69a418b8326 0x1edc61a83c3077a 0x1e0c40e843118e6 0x15dc2928b4f0f5e)) (q (w 0x31ba0d6c2b5102a 0x1ec43c1894b02fe 0x34430a88b90f5e 0xec424c849f103a) (w 0x203c40481ad1026 0x15dc292849501a6 0x4b46d6417f902a 0x15dc29282bb0416))) (q (q (w 0x16ba0e1c815035b 0x7241058c730582 0x149424a881d0862 0x70c40988150aee) (w 0xe40c9817f0316 0x20740c3802e82ff 0x22f2017c17f1036 0x20320bfc379198a)) (q (w 0x34440e402f805e 0xbe017882081a3 0x1e6c1ae87b100f9 0x15dc3988a2f0dce) (w 0xbfc2058c51008e 0x180c02582b907a2 0x203c404880d04de 0x2074002881501a6)))))) (q (q (q (q (q (w 0xe401788111042 0xe64cb8c72805f 0x12e002834f0175 0x157c31c8525031d) (w 0x2f443028cdf18fa 0x251447e83ed05ce 0x1ce439887710de2 0x24c420880b906a6)) (q (w 0x2a5203ec2ff07a2 0x1ce454f807d02e6 0x205c40883d118a2 0x11dc69a83771012) (w 0x20740028815090e 0xbc22c8489103e 0x1f6069880f101a 0x2ee3438b370201))) (q (q (w 0x1bc44a288fd1972 0x11b43d987ab02e6 0x2a9c30185771872 0x203c40488171042) (w 0x206c002881501a6 0x1403e81ef168a 0x207c4068459103a 0x11dc69a83770912)) (q (w 0x34203ec02f090e 0x34603e88130c2a 0x126445c81ad02dd 0x1440a81030aee) (w 0x20343a78923103a 0x248c24f810282df 0x206c52e874f02de 0x2084406802f08b2)))) (q (q (q (w 0x20740968005102a 0x18b2017c07d1026 0x2074017807d83da 0x34c068881f0a2a) (w 0xde414c8188805f 0x34e548819481a3 0x34ba081cd7710cd 0x26620b7c791000a)) (q (w 0xe1a032c00300ca 0x21720c4c5770816 0x62e017807700ea 0x2561018215012a) (w 0x15dc4c58923076d 0x64e490861c831f 0x226a0d6c6050a41 0x238a09cc88b0272))) (q (q (w 0x18c20e1c94511fa 0x14f432184f50bba 0x82e0f681c98ac6 0x7e2124c1810a29) (w 0x14f40c3822d0776 0x9243f485630392 0x243c67c42558302 0xa362938577050e)) (q (w 0xb06002888f112a 0x4f44c78b6d0de9 0x92412a83bb03f2 0x1fa42b18187045a) (w 0x140c0853d0c86 0x1ec48687c2827b 0xa0c47786cf0d22 0x158c401887b0136))))) (q (q (q (q (w 0x14f409e802f001a 0x924105400d8c86 0x123c0f5862c827b 0x6041248187027a) (w 0x5660ac802e827b 0x190c48480091a9d 0x26247813d005e 0x150c32185d51479)) (q (w 0x35140cc895e830f 0x666321836906c6 0x664003847d16b5 0x3432181871212) (w 0x1e004813d005e 0x5ac006c2c11135 0xbc0038005111e 0x61e601863c827b))) (q (q (w 0x95a09ec09b0279 0x21a409e8891108a 0x2254002888f1136 0x4f44348025000e) (w 0x223c00388951136 0x11846724007800a 0x4bc07b85b108b6 0x1ba42e58a0e804b)) (q (w 0x346a07bc2cd18b2 0x15dc2938cb713a2 0x23f40c98c14825f 0x1504017413d92f2) (w 0x12dc25a8ca08327 0xad410683848333 0x35fc67082cd05a2 0x155c232892683d7)))) (q (q (q (w 0x82e37d891c83f3 0x1292116c92304a5 0x1442e42558676 0xbc3ae8d770fe2) (w 0x2172141c74105ba 0x2172160c0c303de 0xb8606182df8a7a 0x2d414180990135)) (q (w 0x155420081450c06 0x319c6f585d90e3a 0x30c324853d14fa 0xb741608b4305c6) (w 0xb743fe84330906 0xbda04cc2dd100a 0x1ff4061853d122a 0x299204cc2dd0132))) (q (q (w 0x201409686030572 0x2643a584f50aaa 0x319c38e82dd028a 0x30c1718b430a7a) (w 0x30c29e891505ee 0x1c4404cc85d05ba 0x3d20a2c01b0e3a 0x12dc61840f58c22)) (q (w 0x66625881988507 0x9ba160c3450895 0x149c28442dd99ea 0xbc62a288a085d3) (w 0x8ea150c5270541 0x1fe411e423b8132 0xbce2a28a40847b 0x9ba047c08f03e1))))))) (q (q (q (q (q (q (w 0xa6412e41f193ce 0xbee14c845284bb 0xba184c12d0cc5 0x88c017430f8a86) (w 0x896112802e8447 0xba188c53f005d 0x14e401743178a6a 0x8a6114802e8637)) (q (w 0xba10fc21f005d 0x674017421d843a 0x1de03b802e833b 0xba03ac075005d) (w 0x5dc017415782ae 0x5e60bc802e82ef 0xba0bdc17b005d 0x56c017415582aa))) (q (q (w 0x26e04d802e82b7 0x582017c1a1005d 0x60413841618302 0x1e60c080788343) (w 0x13ca0c0c2990365 0x264061856305be 0x13da0d9c71d05c6 0x29843d2427182b2)) (q (w 0x1c7c14c86030c36 0x13cc2aa82710366 0x26417184f70292 0x1e9430c42df85c2) (w 0x180c09686e50016 0x6c408d431d8366 0x273c38f831d0e36 0x14a40b0823b00e2)))) (q (q (q (w 0x74c0a4875d05be 0x13cc27b8ca10aaa 0xb8c42e816f03de 0xd1c0d980c30132) (w 0x6c6170834d06a2 0x13cc27b81d302c1 0x8ee18884f683a7 0x74a16fc31104e1)) (q (w 0x264061885d0a7a 0x50427b41d385c6 0x30c18881b10283 0x74e0e982e30132) (w 0x1fba170c2990705 0x30c324816d0bb2 0x24f218ec85d0132 0x2172107c12b041e))) (q (q (w 0x291a18ec31d0866 0xc961d484650aba 0x199433083430c72 0x2dc3ae823512c6) (w 0x31645ce8c0b017a 0x4b437282d30462 0x6cc18e874b0532 0x74c3a080050e92)) (q (w 0xbfc3ae42d390ba 0x1d0400287490e4e 0xb4c38d829903a6 0x1d720d9c85d0366) (w 0xb7c00287491aee 0x217417180990186 0x14f40a041b38366 0xb8c04c80c30362))))) (q (q (q (q (w 0x2660d9874110ba 0x19820a0cb290d7d 0x17020d8c3531be2 0x1445541b38622) (w 0x127c4e442d39176 0x6ea171c4c50986 0x244a112c225043e 0x10c40d7431d9356)) (q (w 0x3ee2bc80fa835f 0x44219ac15b005d 0x2fd2088c40103ae 0x56c4ef41d797b6) (w 0x4ba0adc31709ce 0x36424a842705f2 0x4be1ed85ed18ea 0x1ee436980cf0131))) (q (q (w 0x75e1ed81d6866f 0x229c14781490391 0x8c408b824b049a 0x9361d589428393) (w 0x8345ac863904c1 0xcee03a8ba684c3 0xd1615d858315e9 0xd1e293816b0509)) (q (w 0x51600880170289 0x35d21a4c5dd18cd 0x26218dc31b02f2 0x4e0098019003a) (w 0x13cc63387d50e55 0x242414085dd044a 0x158c30a814512d2 0x5cc34340198622)))) (q (q (q (w 0x5160208160803b 0x586188815909f5 0x4a140cd771165 0x10b4497814314f6) (w 0xf5c0a68c00869f 0x4a0a6c8d30ba2 0x1d9a0a1c1430966 0x7621a8c1550ace)) (q (w 0xd7e0aa80810446 0x5562b7815509e9 0xd0a1b0c73f0685 0x704681436399c2) (w 0xd9e01480ae8383 0x26411781570329 0x7fc06c8263018e 0x54434d876e818f))) (q (q (w 0xda615788b282af 0x274041808902f9 0xef40be4089942e 0x9f21b6c0890786) (w 0x234009415782ae 0x181c11b827884fb 0x1b0434a867101d2 0x5c04c40e98436)) (q (w 0xd7a008c01b0022 0x179406940178ade 0x6e27d84f505ca 0x7440ec83650791) (w 0x70a069c081013e 0x16a0e1c55505ca 0xc4c0bd807501b2 0x9e606981ba83b3)))))) (q (q (q (q (q (w 0x2f3a1afc36b190d 0x5721b2c0c30872 0x6f4543415d82ea 0xdbe68a8d0082eb) (w 0xbc216bc0a105ad 0xdc630e861b08ce 0x306a1b9c2951649 0x30a1a9c00306a6)) (q (w 0xba061c07500ee 0x4a1bcc1590622 0x332c59f437d86ee 0x1bc13e809c870f) (w 0xefc009427d8262 0x1be114806f04fa 0x9f62a585471a19 0x1621c5c31f18cd))) (q (q (w 0x15f408340598466 0x127c2034107893e 0x39419080928467 0x1eb44b686930ec6) (w 0x2bac32083a10f66 0xa9414b8a63135a 0xd82049c12d00b2 0x3144d68aeb074a)) (q (w 0x23e2062c059054a 0x33b431c42a5825a 0x1bc434986d106a6 0x130c5c7875b00c6) (w 0x2e72190c12d0182 0x1a4c1a9438d8182 0xb0c69f8c9d0f12 0xe0445a8235071a)))) (q (q (q (w 0xec420483210952 0xadc002812d0462 0xa9646180c1054a 0x1bc4349835316d5) (w 0x130c5c7875b00c6 0xe3609680c10762 0x25401e808b04f1 0x3b407780990186)) (q (w 0x80c08681090676 0xe043c88dad0106 0x4c41c684a906ee 0xa3c01287cb131a) (w 0x8c425c840914b2 0xa9445d812d0182 0x116422d84610006 0xb0c3ce40258022))) (q (q (w 0xd4c69f40958462 0x1bc434982d114a6 0xe0404a8c9d0f12 0x9415b83210952) (w 0x30409682a51176 0xc230845b0812 0x15fc6d640258762 0x9f204ac36112da)) (q (w 0x252086cb7712ca 0xc083805918ca 0x118406082b9025a 0x96012810d08b6) (w 0x2566b588f7177d 0x127c5bc89c91a7e 0x30409680930152 0xae4118846108b6))))) (q (q (q (q (w 0x231c00288af1196 0x960018025116e 0x118422d83610611 0x24e09680c100b2) (w 0x16bc3c486930ce9 0x3632083c12d0586 0x23bc3668783198e 0x41e15982b7020e)) (q (w 0x312086c02510f1 0x118422d8093093e 0x24e15c812d0182 0x43400180c590de) (w 0xe9c35f410d804a 0x127c4d6860b15d6 0x43443942798572 0xdf44b64025804a))) (q (q (w 0x436147829712f6 0x174037c13100dd 0x4b45e58c98854b 0x2fec086430987d2) (w 0x15ac0ed828f0522 0xae4184410d8022 0xa943e743098462 0x263434886e101ca)) (q (w 0x4b4086824b0d9e 0xc2443c88c30182 0x43632180030462 0x2bac3d981dd0241) (w 0xae424f85850c82 0x43456188ce8243 0x116422d8461004a 0x39415287ca804b)))) (q (q (q (w 0xc446a1410d8dc2 0x211c12782e50292 0xb8a125c9790182 0x33b44b683850742) (w 0x1a4c4bc86ef0eb6 0x2634086868b0d22 0x30442d88bb056a 0xb3412586e8821b)) (q (w 0x1d6c10d81128497 0x1b045c784c300da 0x25b43388b790742 0x16412582971a7e) (w 0x216c45d8599021a 0x16044d6410d8182 0x18d2089c49f0742 0x158c582424b8bc2))) (q (q (w 0x288c6128601138a 0x1dac296801103b6 0x233c08681210d7a 0x216c45d846108b6) (w 0x1164012812d0b32 0x2c142ee8154821b 0x4451185630c6a 0x2a606080a8854b)) (q (w 0x2a2086c10d10e9 0x22ec11989c919c2 0xae446383b110b6 0xb8e0868875119e) (w 0xc2600886511935 0xc240ed812d05c5 0x43608684b908b2 0x17742c889bb0025))))))))) (q (q (q (q (q (q (q (q (w 0x24244c685c50b7e 0x190c2b5821f0ac6 0x22d2171c0110a46 0x1446588790a4a) (w 0x272404a896c8643 0x21cc5318279012b 0x118422d88b7115e 0x22ac0494279800a)) (q (w 0x9e406280050a4a 0xc8405482970522 0x43417180030462 0x960968459004a) (w 0xae424c86090415 0x31661e87368127 0x1e442c881b3077e 0x158c152821f131a))) (q (q (w 0xd5c1aa835b0622 0x22c40898093192a 0x4b442d88bb0c2a 0x9446782b910ea) (w 0x3384525410d88b2 0xe8409087430986 0xae464a846f093e 0x1e445a980c48243)) (q (w 0xd6c1d48875131a 0x434049812106aa 0x4b442d88bb0c2a 0x3160128875119e) (w 0xb1414b82910d7d 0x1bc44a582cd059e 0x126442a87b30f62 0x30f41d989ee821b)))) (q (q (q (w 0x4820d9c8750f96 0xcb2105c85b1176 0xb3428186eb13da 0x2c9a13cc2b91396) (w 0x10ac63384f30082 0x9e446b85d50bba 0x17041df8dc7187a 0xa942b1821f0b22)) (q (w 0x21d446783db1162 0x1e4458682310a46 0x58c50e4041931a 0x1045a987bd187a) (w 0x233c15c898d0f22 0xd6c1d48523025a 0x221c062887506aa 0x82a020c459004a))) (q (q (w 0x233c43a80410126 0x106012812d0c2a 0x216c45d82571161 0x56c593409390ea) (w 0x26340be830d0856 0x18540908355161a 0x4b41ed885b1176 0x21d40128887119e)) (q (w 0x231c04985ef0082 0x322049c8cf0082 0x2eec1728b3f03b2 0x1bc44f68b6f0e02) (w 0x31e43ad87531162 0x126430484c30366 0x21d41d88093067e 0x4b445d84590812))))) (q (q (q (q (w 0x1044638025110e 0x10644c84093919e 0x264200838701e6 0x147418683130192) (w 0x139c18485ef02f2 0x24c2918d3d02b6 0xf6c02088c710ea 0x9425c8459110e)) (q (w 0x4c2c886b88083 0x4340908355131a 0x222c440812d0572 0x6fc0ed821f0006) (w 0xc3c2ff856b14b6 0x116420485990c86 0x1042f680250c2a 0x220412b40938022))) (q (q (w 0x221412888671082 0x9601280931116 0x13c052898d0729 0x116402080250022) (w 0x10669e8874804b 0x14a049c30f1921 0x233446780c5825a 0xc5c27a40f3804a)) (q (w 0x44093804e8243 0xd2a093c459009f 0x45c15982110052 0x188c1688bbf141a) (w 0xa643788a9f0da2 0x118c44540298462 0x220c0bec0f3024e 0x49c231888504a2)))) (q (q (q (w 0x2f5c08341b381e6 0x14941d88c99063a 0x23ea0dfc0c10462 0xa5c1488ccd020e) (w 0xec445f885f037e 0x22cc09688770a4a 0x118422d88c9000a 0x3cc09381b31112)) (q (w 0x3140be4107804a 0x12d41aa8012824f 0x44c0868c95096e 0x125411882b90c16) (w 0x217c22c83e9014a 0x4b400288b3117e 0xa5c04a410d8022 0xae4054811300b2))) (q (q (w 0x116c23080c10462 0x1664096810d1112 0x1445988bf10be 0x41c09388d110ee) (w 0x3fa012c02501e6 0x16609680710532 0x1774633814509e5 0x25629e85631212)) (q (w 0x3ce321856b0356 0x252012c2490049 0x4407940958c86 0x3fe157889c81e7) (w 0xc3c52d8c5f10f9 0x7aa079c64301e6 0x4ac55b82171b12 0x1f04433888b076a)))))) (q (q (q (q (q (w 0x149c2188645003e 0x13c440888510fa 0x28a00fc00501fe 0x21f421881078326) (w 0x3cc00f85ed009e 0x116430a846b0e86 0x7bc43e401f804a 0x220c44540f3809e)) (q (w 0x3cc0278251110a 0x9422c801f0cfa 0x23bc55f807a803f 0x25ec1e2828f0f8a) (w 0x4c2c88992809f 0xc3c10f898d009e 0x190c2b581ab012a 0x13e0f7801110d6))) (q (q (w 0x1407f83471145 0x1ea04ac459009e 0x25445440398072 0x48c147831e812b) (w 0x1eac368894511de 0x6645f0856d0f66 0x1be45fe40f3892a 0x19a40a4876d005e)) (q (w 0x1b1c3be856903ce 0x58c0b880c317d2 0x149401c82850f8a 0x21ac4518577113e) (w 0xae463280f3001e 0x228c11586150bda 0x1407f8459009e 0x5a086c0950326)))) (q (q (q (w 0xac40794017855a 0x2ac06180ed023a 0x15b4582821d0116 0x106c0988199096e) (w 0x15dc01c87c5002e 0x44451886b0a4a 0xe2402d81d281e7 0x7ec055809d00fe)) (q (w 0x47c09280ed0186 0x16e045821d0262 0x36406183350131 0x64c10e805b01ae) (w 0x1fc4ac80d480b7 0x3bc0098109011a 0x2a3458281bb0ada 0x2634098805b1446))) (q (q (w 0x5c079828502c6 0x21ac29280390f8a 0x2541f48193021a 0x116402788a30aee) (w 0x5e008800501fe 0x30c04c803d01a5 0x254c084833b01da 0x88c15681ab0262)) (q (w 0x22a201cc0110102 0x5e012801f002e 0x5c21886451b91 0xf61758156802f) (w 0xae4027c22d0d8d 0x212444f8409022e 0x119c22f867d0456 0x7c00b88a90cfa))))) (q (q (q (q (w 0xf0c009405b804a 0xf040394095877a 0x6bc324804b0026 0x13c47740738862) (w 0xc14c88b70572 0x13e03984091106 0x13c45780c10099 0x266a026c073000a)) (q (w 0x1ba40a387cf0096 0x232c26c88ef12f2 0x10c414c84b10266 0x119c02d804d00e6) (w 0x7c00b867d08be 0xd3a00bc02508b2 0x1e54136864701fa 0x962e48906803f))) (q (q (w 0x7441b6807f0131 0x4a025c0c3026e 0x35ec025809f0106 0x77a025c0c3026e) (w 0x191c00c4017802e 0x13e2bb8186809b 0x206202dc0f90131 0x1bda039c3a11276)) (q (w 0xbac0d4407f8bde 0x27e17e84a4813b 0x4a069c9a91829 0x237206ac48d08f6) (w 0x113a076c99916f2 0xd8a077c3b1025a 0x131431f81dd0752 0x26f442a82cd172a)))) (q (q (q (w 0x23d449186ef0eb6 0x4b434486910d26 0x4b462c40f38572 0x34426241098572) (w 0x23f4377875b0982 0x34634586910d26 0x43617585310139 0x288a08ec0110375)) (q (w 0x440fb411f8022 0x49600886668247 0xd32093c0111095 0x446d441378022) (w 0x51e008856a828b 0x2a320abc0111935 0x444a9417d8022 0x6660088200830f))) (q (q (w 0x122052c0110149 0x4411240498022 0x248c01283ee8023 0x963458689128a) (w 0x7e244801f0099 0xa2407380b11a15 0x178c07c404d87b6 0x44c060801c8163)) (q (w 0x2a7c4a282b9137a 0x76262875b0ea2 0x219a073c2970ac1 0x2104440888504ae) (w 0x77c217800510fe 0x6a606080ee81f3 0xd0a00ec12d0039 0xae40798d6b15f2))))))) (q (q (q (q (q (q (w 0x741d483a1025a 0x3e656180f8835f 0x1b4457d85691785 0x36a0d9c231153e) (w 0x5c40d9872d04e6 0xae41428c6502e6 0x21f4060889f1092 0x1444e8525085e)) (q (w 0x78c2da41b38862 0x15a4686823118ca 0x1ca454f86d11246 0xeac1d1872d0e46) (w 0x6cc175810d07e6 0x1494060889f1092 0x21f4002889d0aee 0x21ac4518431085e))) (q (q (w 0x77c218801701f2 0x21e40d4888a81f3 0x5c07c88a91196 0x3e60ef8431085e) (w 0x309414a829d01d9 0xc52076c60301a6 0x59e150820702ce 0x19c4a2878505b1)) (q (w 0xa840b3877f00c2 0x249c24f849912da 0x3b2030c10b03f2 0x21b4060886f107a) (w 0x3b6174896c80cf 0x2a62085ca9f0121 0x7042e8869d02a2 0x9ec3c183ef0362)))) (q (q (q (w 0x18c19386d1128a 0xbac3ad87510eaa 0x260c52e8ad705aa 0x21da0a8c12d0762) (w 0x2d407741b193d6 0x1445783db12ea 0x6ee0c985fe8367 0x21fc0d981bf8c9e)) (q (w 0x17b400288af0352 0x36402641a98972 0x5c077404d866e 0x1ee412b888a81b3) (w 0xae402741b38006 0x7062a2854b1186 0x70406c80b50365 0x3e40d483b10a4a))) (q (q (w 0x54206cc01703be 0x36600b80d90182 0x4b40a8c2b911f1 0x2d45988b7c8367) (w 0x22120d9c1df0366 0x215c45b81b3035e 0x3e40d480d91196 0x17b40df801703be)) (q (w 0x36625c80f903be 0x60a026c5ed0099 0xd9c16640cf819e 0x1d44378866b0fc2) (w 0xa6449984c50eb6 0x4de14181368353 0x362007c6b7001e 0x1340ef40d98492))))) (q (q (q (q (w 0x1345618866809b 0x6fc026c0d901f2 0x12e407c85ed10f2 0x21e20d7c0d903be) (w 0x1d72026c0d9009a 0x75c06480d70306 0x1443685ed025e 0x35e43c887710e6)) (q (w 0x12f465b810b0f65 0xa7403083ad00ce 0x35c433813b052a 0x21b4437883d10f2) (w 0x21dc439800515ca 0x5c06c81af009a 0x36a026c0f903be 0x15dc07582f90046))) (q (q (w 0x227445482b90a4a 0x17b400281930146 0x17b4083402387b6 0x18401188a280c3) (w 0xfbc1ea838e8047 0x294c363872307e6 0xae4115802517d2 0x2274454887d0462)) (q (w 0x17b400281930146 0x3e402680170046 0x41c451402383be 0x3e40ef80230bda) (w 0x120c0524023809a 0x4f46c840258962 0xa6411886030572 0x2b8c6ef8d3680c3)))) (q (q (q (w 0x1b543b087a5177e 0x34c33586d10b8e 0x19e14c8231022e 0x17b40dd80250c9d) (w 0x960ef80f90046 0x222a051c6cb10fd 0x1405188830d96 0x13401180170cfa)) (q (w 0x2212051c02503be 0x19f400b80a30d96 0x940ef804d0046 0x14441886c8047) (w 0x17b443c810710ee 0x77c011886b10e6 0x8e124804d01f2 0xae4441839905f5))) (q (q (w 0x4b40a888d0804b 0x13406880de809b 0x3c665404d825a 0x2d408d81830926) (w 0xc21785ed009a 0x22a4030867c801f 0xf6c2178093001e 0x2f2c459400f83de)) (q (w 0x22d443f82e10152 0x424445404d800a 0x1d444c380548127 0x23bc13d86cf0d16) (w 0x156118812d0126 0x8c402a80c10125 0x44c6b5858680ab 0xae4079801d15f2)))))) (q (q (q (q (q (w 0x4b444488d1117e 0xa3c31682990006 0x3c096804d00aa 0x18b414780a8803b) (w 0x21e443389eb10ee 0x76007812d003a 0x1a1c2e485811a19 0x1a444c38a5307de)) (q (w 0x72436386cf1246 0x140f7889d113e 0x22a4435887d0456 0x9240f7800f003a) (w 0x760d88866801f 0x8c0ef8017001d 0x21fc4f588b2801f 0x21d40208188802f))) (q (q (w 0xbb461a40239162 0xafc0b284dc8083 0x367448b404d840e 0x15668989630686) (w 0x37a049c4e70241 0xd0c0318d9d0302 0x4b40a989631232 0x3674018406385fe)) (q (w 0x126c6578343177a 0xc617f812d02a6 0x1ce4051c6f11225 0x28b462840a58cc2) (w 0x3592054c3d71956 0x1c64033825d0e0e 0x129c62687450aae 0xbfc6e682990152)))) (q (q (q (w 0x86402587ca80cf 0x2382025c8c70406 0x1b1c18288f1189a 0x9bc14c8c770e4e) (w 0x1740378c3c8153 0x34e0c5806e81a3 0x23f405b80a701d1 0x1b544bb81e112f2)) (q (w 0xd0415c8b930076 0xee30182990462 0x180c52284690c35 0x93c0e3803c814f) (w 0x25e447e825d108e 0x27a431d403d8532 0x3661d881a881af 0x2bd206dc3110669))) (q (q (w 0xdc206fc2cb12ba 0x376c3df40e991fa 0x1f243e387cf0f8a 0x14940c440eb8f86) (w 0x5ac32c8c1481e7 0x3ec4b640f98462 0xa5414e81710f0e 0x338c233845f0c2e)) (q (w 0x8c44988727146a 0x41e29282ff07a2 0x21da003c0071131 0x240c33041098502) (w 0x1a4c4788b6f0f3e 0x130c3ad874f0de2 0xec4096849d1a26 0x14455884d116a))))) (q (q (q (q (w 0x2274085c00510da 0x3cc435411b800a 0xba079c11b1126 0x4860c98157043a) (w 0x21c15881990155 0x2d406488f90112 0x4c40ce85fd1236 0x49a01cc48f0072)) (q (w 0xba043c21d023e 0xe624780870072 0x21842888297015d 0x8740c380b511f2) (w 0x8c4096848f0406 0x21c2fc802e810f 0x1b469180eb0072 0x230c042805d00d2))) (q (q (w 0xf2c48c8163092a 0x3cc13780050a16 0x46c29282ff025a 0xec40ef800f000e) (w 0x77c00380f310f2 0x1c07988a9001e 0x234201cc00f03be 0xe433e88771bb6)) (q (w 0x3c0ef80070236 0x1a617f82468073 0xad443280e7007d 0x1b9c3be83ad0576) (w 0x12741518aa115d6 0x149c09682150aee 0x1c085806910f2 0xfe01c81df001e)))) (q (q (q (w 0x14034cd771139 0x3c003806d90d6 0xe601c803f03be 0x1412c8ddb0271) (w 0x1c137888910ce 0xe443e800f03be 0x3c0ef800704de 0x22bc44988ca8073)) (q (w 0x1c01c88a3000a 0x48201cc00f03be 0x5b41e684f10186 0x24b43e884e1027e) (w 0x3f40bb85d50bb2 0x122419e81450376 0x32421986d30c8a 0x77c010824917a6))) (q (q (w 0x62409c403f8072 0x3fc44288670a4a 0xe401080050972 0x77c003826f007e) (w 0x223c4418021801e 0xe600781df000a 0x5fc08786c30c51 0x12a417e857901f6)) (q (w 0x364387878908ba 0x149444888450052 0x4b414c88ff0762 0x1444788690072) (w 0x77c007802107d2 0x130c014875a8073 0x223c43483b10072 0x77c00288451122)))))))) (q (q (q (q (q (q (w 0xe6007812d0042 0x2e7448984ed1b39 0xfe35e83430532 0x2134455886d11fe) (w 0x8414c81df000a 0xe424d8497025a 0x28cc2148ade810f 0x22400180628113)) (q (w 0xa6429283b111fe 0x82031c12d0042 0x126c24b812d007e 0x21c031883d10de) (w 0xa64096814b0072 0x154436403f8042 0x77c002884d1156 0xfc02b814b0072))) (q (q (w 0x1560108299025a 0x2f405b8db10f51 0xa45ce87390eb6 0xf2c437812d0532) (w 0xe401f805511e6 0x244a014c12d0042 0x2dc4d386610dce 0x2e746e68579017a)) (q (w 0x212414c888300ce 0x227429282ff113e 0x3c4468021000a 0xcca01cc1df0052) (w 0x1b1c382811701ba 0x19c1d18579134e 0xfe29282ff1106 0x1444e80210072)))) (q (q (q (w 0x223444f884903be 0xe6014886b001e 0x104c05e80b70149 0x227c4248055973a) (w 0x21ac17f80391a26 0x3c4468005113a 0x77c01480210532 0x1bf41d582ee80af)) (q (w 0x3746ce83330662 0x1b443858185022e 0x104c39c87350d26 0x18e29282ff1b9a) (w 0xfa4435803900ae 0x77c002889d0042 0x3c014888d1092 0x19dc6ce85868053))) (q (q (w 0x8c4474823512c6 0xc41928a368073 0x17c05e80b714ea 0x8c45ce823504d2) (w 0x2b2c018c12d0532 0x1445788b70042 0x21cc007889503be 0x4b40a9803910ae)) (q (w 0x215c0108acb10e6 0x77c00288af116e 0x15e451800f112a 0x16443440298052) (w 0x21b2033c00f0042 0x840ef800500b2 0x32240db861880b3 0x125c15484bb06e6))))) (q (q (q (q (w 0x11940a640878006 0x2ddc04388f3179a 0x23c415587870eaa 0x1c2c34986d111fa) (w 0x1c3c383870514ee 0xec40388aa902ce 0x21e0028ae505fe 0x1bac1a1865b054d)) (q (w 0xa6409688650296 0x20f443784970936 0xf5c16b40a5810e 0x2dc3cd874f0b92) (w 0x3e45518a69017a 0x35a4437823102d6 0x294043800515ca 0x1d9405080ec8157))) (q (q (w 0x1d3c2e485cd07ae 0x2a8c53486d90f36 0xc14118816b0122 0x294043883d10de) (w 0x21e055829d052a 0x14048cae51ad1 0x840ef8059010e 0x223202cc02900ce)) (q (w 0x77c007805900da 0x24445740598052 0x144578acb000a 0x164007889503be) (w 0x28c38740298052 0x1af414c82ff1b2a 0x125c0a58caf0de6 0x1661d882990936)))) (q (q (q (w 0x3c44788831135 0x19e01081df000a 0x128c1a089b7014d 0x22ac45a88330942) (w 0xc14c84b9000a 0x1e7405a811080db 0x230c042803f0326 0x8c425c86150266)) (q (w 0xa6403688830006 0xfe1f484330906 0x151c51989a70f35 0xfc0318054810f) (w 0xbfc2928dcd010e 0xfa414c806d0006 0xfa4036888310f2 0x840ef802900ce))) (q (q (w 0xfe0e588b48053 0xea014c2490051 0x20cc02984a10256 0x225445b88cb0077) (w 0x1560108029001e 0x1540028d77115d 0xa444a81df10e6 0x544464029801e)) (q (w 0x5e00b889c802b 0x22442080590795 0x15629289eb025a 0xbfc02a872710f9) (w 0x1430a80170532 0x7600e886a802f 0x185400e801703bd 0x3c0108029002a)))))) (q (q (q (w 0x119c01280a8802f 0x15a00ec6cb08be 0x8fc0834017802e 0xf4420880030e62) (w 0x222a02ac0c105fe 0xa40ef8005004a 0x213461540258042 0x21ba02bc0051156)) (q (w 0x14001801d00aa 0x77c01280570972 0x19c01080170052 0x76007889a802f) (w 0x144578acb0e4d 0x225401488850532 0x77c00b8021001e 0x8624f8072802f))) (q (w 0x77c00780c5000d 0x29f42ec8060804b 0x9444686490866 0x77c0038017061e) (w 0x3c44d800f10f6 0x258492 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,990910679573217332),(1,67),(2,2040039),(3,136903559970902),(4,139104932995285),(5,1072094462028075529259024982048),(6,9187559530271441494054),(7,1761333),(8,132503634845736),(9,14631420108),(10,8265105231898758266933),(11,1966133),(12,77380587593328784234414120),(13,841870561897551867150017929268),(14,8456421429),(15,1139543211977138216),(16,38387896242242554662821920),(17,1117019159948828759),(18,5772050485),(19,4612194983465907298377),(21,1265580220942229536),(23,8560081975006121230376),(24,20771337624602265640374142421491531829),(25,517249969179152948364710814578202489561094),(26,959370085729984564),(28,144296839352550130785973156280777268699168),(29,38388006963244341905498152),(30,8458074326608937863619533393428500),(31,126452293623849),(32,74961702841850857367634065),(33,7231862348606625349765),(35,227054990180414),(36,132503634845841),(37,74962256266692162140643368),(38,572019279982354473),(39,314473646385435442613838282814),(41,69827377405984),(45,74357129229057803783651460),(47,8389091360),(48,7969952822020400980021),(50,402911936814886646432656379286385699471364),(52,8486511133005321936937),(53,4161085457),(55,1085487366695616552),(58,79723788034088),(59,79723788017704),(60,75325540171817),(61,1261054629807300625),(62,1139547611097366580),(63,1040453574143393927),(66,11073994836),(71,68009715093587312283549831),(73,129757875568680),(74,123709689569425),(75,170431215026217),(76,9798992004),(77,16710533160),(78,12101532533449325879301),(79,866589160881824022731264958535),(83,63140905975320217622819765365561114684),(86,132506655056079),(88,9076820523440733282439),(89,7708083209995093001420355211173892),(93,34714455183451492334000953552023602420293843607558),(97,1080944184649654312),(99,767595367839059359630281310248),(101,8117414157132810461236),(102,10000310324),(103,118761685950597),(104,1117025213369090057),(105,9150670547926700400680),(106,14832804046),(107,38387896273766103323918406),(109,8892123368331014086696),(111,4686036005152948191280),(116,8458074326608937863612386903441452),(119,508960090381426708),(120,1121515618521759816),(122,120960977658043),(123,563009331210453024),(125,111225344855152483705151561),(128,262474421304599456974683562005),(129,954819751690534953),(130,1950128466028879904),(132,1135033558256771113),(134,31435465893739874790572037),(137,38387195238936259928244256),(138,175930384195601),(140,131956496638158),(142,12483674284),(145,12685000756),(146,8006846303025088307334),(155,972895730904744068),(159,140754468946125),(160,63473212966840620112853604467378290704),(161,77379554494590914934702240),(163,1153060609002799278),(167,111232981829720296198225965),(170,1139538264241578024),(172,11073388584),(173,127007888285736),(174,97868145918004),(175,11074052148),(176,1085497265722130472),(183,119860593524838),(186,9076816018191838306356),(187,96218475716648),(188,127005338427432),(189,127004801294376),(190,9335043388884110278804),(196,4685981958661636546633),(198,56494725384528361937416611274120404998),(199,124826276857169123924754470),(202,846774597487591476),(203,123709488275508),(205,14295408692),(207,8191151593832083234951),(208,2031657),(209,12684795956),(214,1711436583985127484),(218,122113314174719611466252329),(220,140752589643984),(222,12550823988),(225,15385652018895737552981),(226,102815344263220),(231,1139535514053419196),(234,8560307161585163599924),(239,2031669),(242,8302034751048126169233),(244,1580810202880581638),(246,16980090932),(247,136905372737751),(248,572004987136761929),(250,1153060609606778932),(254,1139529467276443700),(255,14429610036),(260,77380587498732847335899188),(263,122113314269310600025178129),(265,1139542110049198132),(267,13577312605488242360361),(271,132503030849576),(272,139104395993140),(276,132503030603816),(281,38387564173818284277743648),(284,1139538264241578036),(285,1085491768164909096),(286,72544109484058575287402548),(288,1085495068713132084),(289,1139528917520515124),(290,132506654711860),(292,434217),(293,1139540462862303411),(294,2515298598248234991777954761556012),(296,14227914836),(297,63473212974266446591045718230008610878),(298,12913153249393488019533),(300,1139537163924963430),(301,1842040974185308206),(303,1153054010859307213),(304,14906365385719207501862),(309,13208337187766832357417),(311,8322211925),(312,1044959371517657128),(314,1008862947822985257),(318,25636626539),(319,14362132566),(323,4686022494356885004329),(325,572024230469492777),(326,572019281995571238),(335,37480611392548597437677612),(350,986405429000274068),(352,1085494518420775117),(355,7859236316688711581841),(356,1013428677710069812),(361,876646),(365,1333122119449780260),(366,1878068120661958733),(367,1085491768163991592),(376,4132561606655657492524),(377,33853944744784538091667500),(379,116561924366468),(389,54504960150234700186564868084101873670),(391,136905372803112),(392,16175145000),(395,15638257704),(396,589328980125787105439928926342),(397,9076883578784056729640),(401,138552828133500),(404,21103766337811040899765554716277588012),(407,114860497212371975625351241),(412,20804788274),(414,1139547610023633084),(416,20804788277),(417,15053020595190753755202),(418,1720444885033345071),(420,1139548710609158308),(424,132506654711848),(425,1824111787223195654),(430,15385147574503101579341),(431,1135039063399112893),(432,279806488733480985624857493553),(434,41211057936373817265146020287122391172),(436,126458937704550),(438,594279228977908992485100683399),(439,6896752157180290783000830541111301),(442,20804427814),(444,8892123368331013423144),(445,115465402853049207104331808),(447,124826276857169123924820030),(449,572025878327296032),(453,76473450484245893477793956),(462,72846562295392469364818062),(482,77380587593332631518183569),(513,1052357243690982083009507115055),(522,15680241429891399680048),(527,3925312289969836740056860765980560415600672786),(543,1531276106215890964),(566,38387896273771601955635238),(585,120411020501140),(596,311992929939422362203222278210),(598,19931840550),(614,38388006936212298646732841),(622,4169292957519238733862),(653,1071984270166769830),(678,4686036006804967202857),(679,15238055566999756218455),(680,170436315299878),(697,1135039063399170220),(715,596759340739570269703627743372),(747,53332622835720),(760,77380144799408472895103136),(761,1121532105357598761),(763,4685981958111478079529),(799,12987079838376689000521),(813,3449113),(818,1842008532686258180),(830,138555176222816),(832,124826092160020613624643610),(833,14020966716627682312237),(838,990909028627644563),(840,3514649),(841,3547417),(849,136354543149262),(853,3481897),(855,3547433),(857,14499618272979467206722),(859,122609976647877),(862,14942340130748496445506),(869,68725651447861),(879,56494705102122083274512523221138948116),(888,3547457),(895,1153060607593439420),(901,3481929),(902,10920940906132697063462),(905,3318111),(906,14610298737421724516418),(931,1580821747216007212),(939,391859901523542054),(945,3449191),(947,132506990731428),(961,3481969),(968,136354073264332),(971,572025878461734974),(1004,572025879401029680),(1006,62127306424337),(1018,1585329197751697481),(1049,69827377741911),(1052,1585335794821406800),(1066,1720444883154198590),(1070,136349240836228),(1097,69825901371479),(1110,153937332297736),(1116,210015244632123),(1118,13577312602189103489072),(1120,111225861386504544165945392),(1122,262472305979671137240172052546),(1138,69827377766487),(1146,3383607),(1147,2547993),(1150,3416445),(1155,14093884496544566927422),(1156,1153060609606951132),(1167,3394592769464282193940),(1169,3383679),(1170,3137917),(1174,1153060609405583580),(1186,3416405),(1189,3514721),(1197,210015244730462),(1200,571984643688284192),(1205,15200626076827186176032),(1206,262470492037476332793191841836),(1216,572019281996005417),(1218,10920981438529343397926),(1221,3383655),(1222,16980336855),(1226,2793753),(1228,1819512527466643500),(1232,38388006967746290587664416),(1239,8892267488468502978696),(1251,170432825540646),(1252,123314344747336099095494722),(1255,37782769222598398914625544),(1270,3449161),(1294,34087410860040),(1303,3514711),(1307,1783483730447679532),(1311,328796860410282016),(1323,262463237744544753136515039236),(1331,572025878663061566),(1335,279807698323500495343442067494),(1337,1711436586065731629),(1338,1787965337157812228),(1342,9445854497302006997205),(1353,20804788262),(1355,1139547610023706840),(1359,3547447),(1365,1711498158918287452),(1366,18791276552),(1370,1157562001888608368),(1376,1035945576267300947),(1383,309517049676330112222436499502),(1385,153936527171616),(1389,12987070831176427577376),(1393,13208377720165357969481),(1394,131956831232041),(1399,8781650092566125265041),(1402,1720444885033402430),(1403,38388006895683750760792096),(1404,4685909893919564873760),(1405,20804255763),(1406,12987079838376621940768),(1415,74962477587087005037723798),(1417,1720545490481061935),(1425,208915598762076),(1429,1080990362929848399),(1435,208915598639163),(1443,153934379614215),(1445,990910129816895621),(1452,1819512527466668073),(1454,31434358922440823179313160),(1455,1711471770773463132),(1456,1441214007326769193),(1460,7674638256168252850309),(1468,122408425186410819356295234),(1471,1720563082667499607),(1474,3837138962656239288328),(1477,12987070831177568526368),(1478,76473708756679523212951740),(1482,175930383663136),(1486,32988905865236),(1488,1720506464261365885),(1490,8892267488468502978700),(1513,1139547610023633044),(1516,124255820685381),(1518,93392729681549981940858900),(1519,1585320401322975249),(1520,14093884491596093440062),(1526,170428396429350),(1538,38387564205347329960124424),(1541,563003285842878496),(1542,14020966716625668907040),(1561,1044959372592316565),(1564,14093884498193834369086),(1566,16644177929),(1567,210015244755038),(1573,18791079953),(1576,1540287703248683081),(1579,1139548160517742780),(1587,1139543212446990500),(1595,169333179981877),(1596,314473646385412920766806753312),(1603,1135039063399170237),(1605,2576128491667288936085707345477676),(1619,15238406781248694181926),(1622,14228693133),(1624,13503521126143398363185),(1628,1441220607819104301),(1637,119861063303365),(1641,116561924366485),(1644,12986944723789791436832),(1663,2031679),(1667,69825498636373),(1670,210015244730478),(1672,76171182140351089174904980),(1675,75264524615085071063580817),(1680,74357793388417197140197542),(1681,139103120875733),(1682,2535563671855448907461402672087084),(1688,69825498636341),(1694,1117019159009239113),(1701,139104865665236),(1709,9445818456959444811921),(1711,1842018981268070406),(1712,14093884496544566591535),(1717,15090697706924220629024),(1723,56630687899689),(1729,11474352243242302980116),(1749,56494339993990114379708428226505752596),(1765,14093884491595690663998),(1767,2576175536713622981926657091674158),(1778,139104396042404),(1779,1013431976446238865)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2596468 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x170a014c5f10285 0xf1c1148d5b1742 0x1a2c3d5807b0f86 0x180c365803d08b2) (w 0x192418780c10b32 0x3c00383e9002a 0x74012801703be 0x56124800f10d2)) (q (w 0x4cc241802909b5 0xefc18c401d8866 0x4c04580750b22 0xf14691814700de) (w 0x125433e848f0452 0x312c209803b0f8a 0xc3c2cc800f05fe 0x1444e8691002e))) (q (q (w 0x2a7c3d98b7f113e 0x541a086db145e 0x2dfc43e886b03be 0x1b6c54f8a2f0f66) (w 0x2422007c0150682 0x21424780258692 0x77c00b830f11a2 0xa6007888b001e)) (q (w 0xc40968c0b0071 0x22d446188a905fe 0x1400a80318006 0x3c014887903be) (w 0x29f4240892c801f 0xa424480188053 0x77c00b830f0ac6 0x4ac68b87ce8033)))) (q (q (q (w 0x100405a8b9d0252 0x29f42ec80610906 0x77c00b830f0866 0xec44540298532) (w 0x6433e80291102 0x12e40ef80170b32 0x31da007c015001e 0x3041e8823117ba)) (q (w 0x3c00a800304de 0x66698867c801f 0x5c007864300a6 0xea014c1df002a) (w 0x64014812d113e 0x3c32486430b32 0x660ef8015002e 0x6455a803110f1))) (q (q (w 0x3c3248599000a 0x3e00a801703be 0x3a00ac00510d9 0x165c2df400f8492) (w 0x6ac11385670102 0x21ac3248a7c802f 0xc1406b40198a7a 0x72014c4a30b02)) (q (w 0x182404f401d8c92 0x248c15c8d0d06fe 0x1fc04c40318aee 0x3d416080128073) (w 0xd4418d80d5023a 0xee2f780ad09ce 0x16a01ec3691139 0xf6c6658b4b0d6e))))) (q (q (q (q (w 0x119c22f825280a7 0x36aa02bc7b300ab 0xb1c00940598702 0x1eac57a405b857a) (w 0x18e007817480c3 0x1d41bc4067823a 0x1b6007821f02ee 0x7b40fe85e70329)) (q (w 0x14a037c00f0336 0x66c12181950bb6 0x3c01a898d091e 0xbd435b803880a7) (w 0x3c04d403987b6 0x5ac51f887680e7 0x4b400288b300e6 0x234415c88cd0cfa))) (q (q (w 0x3c0ac805280eb 0x3c03a81ed00ea 0x5ac5c240538342 0x14ac10a812d00e2) (w 0x14c21781fc80f7 0x14e007807507b6 0xc5c463854f12d5 0x4b444988b11bca)) (q (w 0x3c0ac8875093a 0x191c188802480eb 0x231a012c00f02b2 0x8e24080250046) (w 0x16c0be80c3011d 0x7b4037868d024a 0x9400781350902 0x8e413881590902)))) (q (q (q (w 0x66c00784e7062e 0x231c15c87dd0f96 0x3c43a8481004a 0x225c03a88a50046) (w 0x68446788cd00a6 0x1a012c0730047 0x8c00280530212 0x68c19e405b804a)) (q (w 0x21aa037c00f17a6 0x21ca03ac86d1126 0x21ac002886d0bee 0x1c42eb407f80de) (w 0x12746bb88af0762 0x2403f8069000a 0x14c0038005004a 0x2602d802300de))) (q (q (w 0x21e40078d770135 0x8c02980070012 0x8c0028009116a 0x24c1af84f68013) (w 0x5640048615062e 0x2540f24023801e 0x28dc3028a72804b 0x1dc02140538e2a)) (q (w 0x474036809905ea 0x7fc0e28131002e 0x3c18881590336 0x24c0118d10802f) (w 0x564004861509ce 0x30f2021c00f0336 0x2b6c5674017802e 0x5a02dc855059a)))))) (q (q (q (q (q (w 0x16a00bcaad0076 0x248c377875b068a 0x8434486910d26 0xae432680170c06) (w 0x22ec0018615025a 0x2401d88b110ea 0x8a41bc4017914a 0x86007805d187a)) (q (w 0x5e4638017119d 0x12643d9810506c1 0x268463c8c390aae 0x22ec69e88b1009e) (w 0xee1d882330c06 0x139c18b803904e1 0xc15c81ff0076 0x4b443a80170012))) (q (q (w 0x65c467800f114a 0x233a00bc00f112e 0x229400b800911ca 0xa3c15e80d08073) (w 0x1b9c34482cd01c6 0x66c15c80470266 0x34a01dc8cf001e 0x3c0cd8035057a)) (q (w 0x13c14780a6809f 0x233c3cb84a30942 0xc1f4803b0252 0x1f2c3cd84b91176) (w 0xbfc02386891896 0x33fc00b800910ea 0x16e007803902b2 0x5ec0ca85db0a39)))) (q (q (q (w 0xa3c01a885d0336 0x3c01d80f705f2 0x187c462832c8077 0xbe4023879b0e0a) (w 0x48c0bc80210a36 0x356c02785b3051e 0x4a409587cb0906 0x125425184a10076)) (q (w 0x155446782e50f2e 0x139c049815b0476 0xc4467f805b1162 0x564001800907d2) (w 0x12e400b88751176 0x233a01dc00f0072 0x34f400b804f8312 0x22c443a803b118e))) (q (q (w 0x8642ba841480b7 0x1f2c28d868f076a 0x174061805101c6 0x73411e817b005e) (w 0x15541b58573006a 0xc5c049802304e2 0x2430a805b09ce 0xec463887502b2)) (q (w 0x13c4584023801e 0x4a424180431a7a 0x21d401d88c70046 0xbca00bc039002e) (w 0x5ac50e402386b2 0xae40968071006b 0x5e0d080168073 0x40ff813701a9))))) (q (q (q (q (w 0x10bc067800f07b6 0x26c00b403b802e 0x17640004043801e 0x223432484830bfe) (w 0x14f4434889b0072 0x3c00b8005111e 0x223c021816b001a 0x600b80050076)) (q (w 0x223402180391135 0x223c00080f10866 0x600b80050076 0x642ec800f0591) (w 0x3600b800500ea 0x346bb801d1139 0x5c0218a67000a 0x3615c80010012))) (q (q (w 0x299c00cc06900e9 0x14004800d0866 0xae40218001002e 0x1ecc61c8872801b) (w 0x35dc0b58267153e 0x124c012401d8012 0x1ac24a87c70336 0x1400e889d1066)) (q (w 0xae40048a67002e 0x10cc00c401d801e 0xae40068a67003a 0x400b80050012) (w 0x4021803f0086 0x329a000c017000a 0x17940ae400991ea 0x334a006c00f0482)))) (q (q (q (w 0x32c200bc195039e 0x9dc45c816b06f6 0x2e541668b5904c2 0x1de409682b904fa) (w 0x4c25b83648033 0x8242ea856d019a 0x7b40fa8b8d0dfe 0x3c00081ff131a)) (q (w 0x2e5410a8018803b 0x12640114019825a 0x8e1bd84c1098a 0x9657e8d6b0685) (w 0x23342b181ed0715 0x4443845908c6 0xee007831102b2 0x251447e8aab0035))) (q (q (w 0xebc194401b801e 0x20e46868b130282 0x1b543a887ab172a 0x2be424f801b0dd2) (w 0xa3c149829b15ee 0x56409683830572 0x4443800f0c06 0x231c01d83111176)) (q (w 0x179400b403b919e 0x158c0f68c6702c2 0x564188803b119a 0x5e00788c70002) (w 0x1e943d980230c31 0xe0c14d800b0eb6 0x6d2005c12d0c06 0x2d1c1a98b37181a))))))) (q (q (q (q (q (q (w 0x1d44378869311fa 0x62011c12d0eb6 0x1a4447a89230dde 0x33640128b790d12) (w 0x6609684c10c7e 0x5e00181a1002d 0x1164231801d1199 0x341c44b84b90ca2)) (q (w 0x13d200ec001110e 0x233a01dc4f70386 0x3bc43a401d803a 0x4fc0638b0e8087) (w 0x225c46786510572 0x7b4000888704de 0x17842f3800f119a 0x10c05a81950bb6))) (q (q (w 0x743fa875b153e 0x10e443a859903da 0x446684b9002e 0x760d0800f02b2) (w 0x221c45d802710e9 0x5e00b801d0002 0x76007800100f9 0x9e007809b002d)) (q (w 0xec0ca86d50aa1 0xee0008c33001e 0x3c000807d10ed 0x35ac47b82608087) (w 0x4b423089c90d7a 0x1c401a88b2809f 0x1403e82b9025a 0xd600780430002)))) (q (q (q (w 0x3c000807d11a1 0xd600b8073006a 0x2c591892504f9 0xe4445400b88c6) (w 0x4128886700e6 0x1cc00588788073 0x265421f40438072 0x2c4009405181ca)) (q (w 0x32b4041807909ee 0x22c5d289af16d2 0x40e2811d0092 0x36007800d0262) (w 0x1a9c02288fd0065 0x57c16d89cf0132 0x1c40ff800d0292 0xe841cf8cd90a52))) (q (q (w 0x8c5c584951072 0x3c05a812d08c6 0x1f3c254843b00a2 0x2e2c5ef8cd90742) (w 0x22d444d80231072 0x118c096803f1186 0x10c2f980710016 0x1401c80730016)) (q (w 0x5c01a80030a7a 0x252c66c8024801b 0x4b437586ef0cb6 0xa7c54f8bec8027) (w 0x4c00c82cd0eb6 0x44c102820d009e 0x4b415c8b5d15f2 0x232c007816b00e2))))) (q (q (q (q (w 0x22bc45b807315ca 0x44428873000a 0xadc16180e88027 0x28745c2868b0056) (w 0x4b42318ad300be 0xe84254844100e2 0x8c41c8b8b19b2 0x2b94005816b1aee)) (q (w 0x22bc45b812d004e 0x4c2318873000a 0x344428003002e 0x5ac0c7400b8002) (w 0x172c4b0400d8572 0x4e0b582150516 0x252c57d8dcb083d 0x1bbc47a89230cb6))) (q (q (w 0x2e5457c86e70dd6 0x6610a812d0572 0x21e2011c26f000d 0x9c096801300f6) (w 0x6445a40138016 0x4c169887f00e6 0x5c00280030002 0x3c0ff400b8016)) (q (w 0x5e00088668027 0x6f200cc00f0329 0x3c0f64025801e 0xae0078212804f) (w 0x752019c00f0441 0x3c1224035801e 0x10e00780ca8073 0x9c2022c00f0389)))) (q (q (q (w 0x3c0ac4049801e 0x14600780c6809f 0x2292007c00f05bd 0x231a02dc89d000a) (w 0xb2a02ec8af000a 0x1ecc3788a9f04c2 0x1af41a1825b04a6 0xae40b585830b02)) (q (w 0x25a02fc46708be 0x52400d40698572 0x1aac30e82db051e 0x1b636a86d911fa) (w 0x14a4143805f04ce 0x227c000887d0006 0x2274039816b0812 0x229c30182b9000a))) (q (q (w 0x228c452853d003a 0x22a4005886b0016 0x9d4039401d8016 0x22340058005113a) (w 0x7600588a5003a 0x740f7801f1199 0x1eac47e8682803f 0x83c16582530436)) (q (w 0x1af41a186c104b6 0xae42c185810d66 0x8dc080406f8c06 0x58c010826301c2) (w 0x444388bb0572 0x1a4c47e868304ce 0x2bd43d987ab153e 0xc233845f00de)))))) (q (q (q (q (q (w 0x221c45d86030016 0x102400f82b90002 0x6a037c01d03de 0x6e30188fd16be) (w 0x19943908c4b0771 0xcc419982eb05ce 0x5cc28085050042 0x221c005800302c6)) (q (w 0x952010c8750002 0x18644cc82f10e26 0x8413340758d06 0x1c1c3458af50b02) (w 0x221c00d86d515f6 0x7c00e81ef0002 0x1eac15c804f0622 0x7c443806f0036))) (q (q (w 0x7bc000804f0622 0x15400d4021803a 0x8437386e91246 0x221c15c800b0006) (w 0xc4400f88bb0002 0x740f78409009e 0x7e11b82628037 0x740f7801b119d)) (q (w 0x1594031816e8037 0x17bc18d8767023a 0x22c42738039015a 0x740f7801b009e) (w 0x2cdc03a8c3e8037 0x2a7c47e86e70f66 0x6a010c6d511ea 0x6e00e81ef0342)))) (q (q (q (w 0xce00080330645 0x360c4a282dd0319 0x1d5c13383070daa 0x1a0c00f8c8a80ab) (w 0x1b9c3cd8a9f05ba 0x11c39c873102e2 0xae417f8c510eae 0x7e41983d10c06)) (q (w 0x47401b817901b5 0x159402282f70022 0xe43b3800f1866 0x21d400f88b109ce) (w 0x1cc44388bb112e 0xc000804f0622 0x3e00e801b0066 0x2bba008c16b00a9))) (q (q (w 0x379c02086a30b1a 0x22c43e58495078e 0x35dc035883305f2 0x225c21b8875099a) (w 0x7e15c88871176 0x2a4a01cc10310f5 0x14a4143805f00da 0x2c001889110d2)) (q (w 0x401c816b0c06 0xa443780108083 0xe402083d11aee 0x180c15c80030002) (w 0x15d416e80608023 0x2346af839d0686 0x6e422c816f123e 0x12841e38d5b04be))))) (q (q (q (q (w 0x1ac41987c7092a 0x13340f882f90602 0xb4c447825110da 0x1429e86490022) (w 0xae4301800f003e 0x6c01980030002 0x1cc467400f803a 0x7e01f889a8023)) (q (w 0x3c00888cf000a 0x2d402c400f8036 0x180400c895b1a1a 0xd542b68c570496) (w 0x9c244800b0006 0x3c03988c68023 0x160c02f80208037 0x180c14380691656))) (q (q (w 0x231c2188a971192 0x13f400d8ae50962 0x22dc00e800b0006 0x1024000800f110a) (w 0x232c007805d0572 0x35dc439401b801e 0x231c00288af00e6 0x3e007801b112a)) (q (w 0x93200dc00b10d5 0x16a4304814f117a 0xa2c373877d042e 0xae400685771302) (w 0x16c006c52b042a 0x6e001800f0036 0x7600580731149 0x227200dc00b0036)))) (q (q (q (w 0x7445280050516 0x2c007801b0c06 0x1b7c0b981e88037 0x15541bb8a6f094a) (w 0x4c62b87910096 0x1664013898d0022 0x15dc45d804f0812 0x17242e3860117c2)) (q (w 0x233415c89070c12 0x221c45888751a7a 0xc005800f0002 0x1d1a008c01b00e6) (w 0xc43c18403029e 0x1ca43788a9f1316 0x172c008872d0e46 0x2c45c890717c2))) (q (q (w 0x22c42bb88bb0812 0xae400788751a7a 0x67c1b6401180e6 0x10c02880c30132) (w 0x1224013898d0026 0x4543e581350962 0x443d986f1153e 0x3c2cc88cd0572)) (q (w 0xce2008c01b00e6 0x2f62009c96d046e 0x2b8c07d832b09c6 0x1d8c4f683a305fa) (w 0x763d787830f5a 0x74009845f0175 0x23f43c1814f065e 0x5cc3788a9f128a)))))))) (q (q (q (q (q (w 0x1ecc3d587af02e2 0xc15c890708da 0x3c30185771176 0x34f40088001110e) (w 0x13c00788b110ea 0x9400c401180e6 0x19c0b74019823a 0x145c28c830d02f2)) (q (w 0x6200ec5ef09fa 0xba00cc02b02f2 0x7400c8d2103e6 0x17bc03988cd02aa) (w 0xdac17b80371866 0x1664000804f09ea 0x139c18b8049001e 0x2a7c02b40198022))) (q (q (w 0x22ec15c89c70076 0x34841178163110e 0x15cc64381ab006a 0x1241b580190c2a) (w 0x17bc18b8c3309ea 0x13c039801109ce 0x166400580030002 0xa32008c409001e)) (q (w 0x3c005803d02d6 0x172c4e340198022 0x23d415c81651ac2 0x684008401d9246) (w 0x230200cc019000a 0xa2c43640218746 0x4400780190c06 0x940028874804b)))) (q (q (q (w 0x36ac05f80b2804b 0x23f4539832f1a4a 0x1c0c1854027928a 0x19412d802d02d2) (w 0x2d8465c8191130a 0x9c37486a70e0e 0x2bec57a8c3f0afa 0xae447a8923003a)) (q (w 0x14ac301828b042a 0x34941b7401d80e2 0x2614010816514ae 0x1c8c3be8cb9115a) (w 0x7437386890d4a 0x1c429582150572 0x4c2218c3e803b 0x15f447a89230d02))) (q (q (w 0x2d8406f85570dce 0x69c11b82930fb2 0x2c001801d034a 0x94416982b90812) (w 0x64301828b0002 0x94008800f042a 0x26142d0809c8023 0x1cb439486af0e16)) (q (w 0x2fc29582eb07e2 0xc8c0118d4a8033 0x860398874803b 0x180c145801510e9) (w 0x440108017003a 0x2bea00ac00f0002 0x46200bc0b91b06 0x137c26d87cb077a))))) (q (q (q (q (w 0x192c3ee8133092a 0x10dc2cc82b91066 0x444b8d4b0646 0x54008801b001e) (w 0x4a00ec0730037 0x23f41ae8a73035a 0x1b9c374857f11ea 0xae43018b6101be)) (q (w 0x15340034013842a 0x3412c400784fe 0x6c00280030646 0x3c0088015003a) (w 0x2fc086400d8002 0xa6c52b84670756 0x5c26e8dcf0526 0xae410a88330026))) (q (q (w 0x14ac0388c05009a 0x35dc43f88ab1582 0x6c0028007001a 0x3c0018001003a) (w 0x233c003c0150022 0x1c32008c073001b 0x5ac2958215095a 0x2c00388a88027)) (q (w 0x994181826a802b 0x4c159805314ea 0x15ec2bc8019115a 0x24348832f06ea) (w 0x251447e88f51316 0x1c3435386a50d5a 0x2a5c33e887900e2 0x4445800b0006)))) (q (w 0x22d4293816b1186 0x10c42588215000a 0x1c0078011001a 0x1c00f4001802a) (w 0x44000800d000a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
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
  intro h11 h12 h15 h27 h28 h32 h44 h58 h59 h64 h78 h79 h92 h100 h114 h122 h127 h188
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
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
  have u76 := (R u12 Z565 12)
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
  have good : Claims4 f s2596468 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4014,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1180,(R Z2166 u122 122),Z3105⟩,⟨⟨(R u78 Z287 78),Z4118,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u85 Z1482 85),Z2367,Z3401⟩,⟨(R u78 Z717 78),Z1774,Z2601,Z3649⟩,⟨Z989,(R u37 Z1972 37),Z2823,Z3828⟩⟩,⟨⟨⟨Z35,(R Z4033 u127 127),Z35,Z35⟩,Z1218,Z2217,Z3186⟩,⟨⟨(R u1 Z411 1),Z4136,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u78 Z1532 78),Z2394,Z3501⟩,⟨(R u79 Z773 79),Z1825,Z2646,Z3696⟩,⟨Z1038,Z2016,Z2869,Z3876⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4081,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1282 u91 91),(R u37 Z2290 37),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u12 Z475 12),Z4159,(R u12 Z475 12),(R u12 Z475 12)⟩,(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R Z2458 u44 44) u64 64),Z3546⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1882 37),(R u114 Z2688 114),Z3747⟩,⟨(R u21 Z1078 21),Z2051,Z2908,Z3907⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4100,(R u12 Z149 12),(R u12 Z149 12)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2340,Z3325⟩,⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),(R u101 (R u65 Z1703 65) 101),Z2487,Z3591⟩,⟨Z930,(R u101 Z1932 101),(R Z2778 u50 50),Z3786⟩,⟨(R u21 Z1133 21),(R u121 Z2102 121),(R u121 Z2941 121),(R Z3994 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4020,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u32 Z1190 32),Z2170,(R u57 Z3117 57)⟩,⟨⟨Z333,Z4122,Z333,Z333⟩,(R u85 Z1490 85),(R u78 Z2371 78),Z3432⟩,⟨(R u78 Z721 78),Z1788,(R Z2616 u59 59),Z3654⟩,⟨(R Z1010 u28 28),(R u101 Z1985 101),Z2830,Z3832⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4039,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1227,Z2221,Z3199⟩,⟨⟨(R u65 Z440 65),(R Z4140 u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1544,(R Z2408 u15 15),Z3510⟩,⟨Z777,Z1837,Z2657,Z3712⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2022,(R Z2881 u64 64),Z3881⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4085,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2307 101),Z3307⟩,⟨⟨(R u78 Z492 78),Z4163,(R u78 Z492 78),(R u78 Z492 78)⟩,(R u32 (R Z1627 u28 28) 32),Z2468,Z3564⟩,⟨Z883,(R u101 Z1891 101),(R u37 (R u21 Z2719 21) 37),Z3755⟩,⟨(R u21 Z1085 21),(R Z2058 u100 100),(R u57 Z2924 57),Z3914⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4104 u100 100),(R u12 Z156 12),(R u12 Z156 12)⟩,(R (R u27 (R Z1367 u11 11) 27) u59 59),(R Z2351 u14 14),Z3329⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1725,(R u114 Z2577 114),Z3615⟩,⟨(R u27 Z944 27),(R u101 Z1936 101),Z2793,Z3792⟩,⟨(R u21 Z1144 21),Z2117,(R (R u121 Z2945 121) u122 122),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4024,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u32 Z1197 32),(R (R (R Z2194 u11 11) u44 44) u59 59),(R u121 Z3150 121)⟩,⟨⟨(R u79 Z344 79),Z4127,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u32 Z1501 32),(R u78 Z2375 78),Z3437⟩,⟨(R u79 Z754 79),Z1810,Z2630,Z3661⟩,⟨(R Z1015 u28 28),(R u101 Z1995 101),Z2842,Z3841⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4044,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u57 (R u27 Z1239 27) 57),Z2255,(R Z3206 u122 122)⟩,⟨⟨(R u65 Z450 65),(R Z4151 u60 60),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1553,(R u79 Z2415 79),Z3517⟩,⟨(R u79 (R u78 Z805 78) 79),(R Z1842 u44 44),(R u114 Z2674 114),Z3718⟩,⟨(R u85 Z1065 85),Z2028,(R Z2885 u64 64),Z3885⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4091,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u92 Z1315 92),(R u101 Z2317 101),(R (R Z3315 u96 96) u127 127)⟩,⟨⟨(R u78 Z504 78),(R Z4167 u127 127),(R u78 Z504 78),(R u78 Z504 78)⟩,(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2475,Z3570⟩,⟨(R Z906 u50 50),(R u101 Z1898 101),(R u101 (R u85 Z2745 85) 101),Z3759⟩,⟨(R u85 Z1108 85),(R u57 Z2067 57),(R u57 Z2928 57),Z3981⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4109 u100 100),(R u12 Z161 12),(R u12 Z161 12)⟩,(R (R u92 (R (R Z1445 u76 76) u91 91) 92) u96 96),(R Z2355 u14 14),Z3338⟩,⟨(R u79 (R u78 Z648 78) 79),(R u114 Z1755 114),(R u114 Z2586 114),Z3619⟩,⟨(R u27 Z954 27),(R u101 Z1940 101),Z2799,Z3816⟩,⟨(R u85 Z1158 85),(R (R Z2141 u44 44) u58 58),(R u92 Z3085 92),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4029,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u32 Z1202 32),Z2201,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z402,Z4131,Z402,Z402⟩,(R u32 Z1513 32),Z2385,Z3488⟩,⟨(R u79 Z765 79),(R Z1815 u100 100),Z2642,Z3668⟩,⟨(R u92 Z1026 92),(R u101 Z1999 101),Z2859,Z3868⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4048,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u57 (R u27 Z1251 27) 57),(R (R Z2275 u76 76) u100 100),Z3225⟩,⟨⟨(R u12 Z463 12),Z4155,(R u12 Z463 12),(R u12 Z463 12)⟩,(R u32 (R u27 Z1560 27) 32),Z2435,Z3524⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1874 37),Z2680,Z3724⟩,⟨(R u85 Z1073 85),Z2035,Z2900,Z3901⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4096,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u92 Z1326 92),Z2329,Z3320⟩,⟨(R u79 Z556 79),(R u37 (R u1 Z1677 1) 37),Z2483,Z3577⟩,⟨(R u114 Z924 114),(R u37 Z1908 37),Z2768,Z3763⟩,⟨Z1128,(R u57 Z2080 57),(R u121 Z2937 121),Z3989⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4113 u100 100) u127 127),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,Z1470,Z2361,Z3351⟩,⟨(R u78 Z701 78),Z1765,(R (R u114 Z2592 114) u122 122),Z3637⟩,⟨Z969,(R u37 Z1960 37),Z2812,Z3824⟩,⟨(R u85 Z1168 85),Z2152,(R u92 Z3096 92),Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4015 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1182,(R Z2167 u122 122),(R u57 Z3106 57)⟩,⟨⟨(R u78 Z288 78),Z4119,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u85 Z1484 85),(R u78 Z2368 78),Z3415⟩,⟨(R u78 Z718 78),Z1775,Z2604,Z3651⟩,⟨Z990,(R u37 Z1973 37),Z2824,Z3829⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4036,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1220,Z2218,Z3187⟩,⟨⟨(R Z429 u11 11),Z4137,(R Z429 u11 11),(R Z429 u11 11)⟩,Z1533,Z2399,Z3505⟩,⟨(R u79 Z774 79),Z1828,Z2647,Z3707⟩,⟨(R u21 Z1044 21),Z2017,Z2872,Z3878⟩⟩,⟨⟨⟨Z87,Z4082,Z87,Z87⟩,Z1288,(R u37 Z2291 37),Z3301⟩,⟨⟨Z479,(R Z4160 u127 127),Z479,Z479⟩,(R u32 Z1608 32),(R (R Z2460 u44 44) u64 64),Z3550⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R Z1888 u5 5) 37),Z2691,Z3749⟩,⟨(R u21 Z1080 21),Z2052,Z2910,Z3908⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z4101 u127 127),(R u12 Z150 12),(R u12 Z150 12)⟩,(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),Z2341,Z3326⟩,⟨(R (R (R u12 (R Z590 u11 11) 12) u28 28) u44 44),(R u101 (R u65 Z1704 65) 101),Z2488,Z3602⟩,⟨Z936,(R u101 Z1933 101),(R u114 Z2790 114),Z3787⟩,⟨(R u21 Z1141 21),(R u121 Z2106 121),(R u121 Z2942 121),Z3995⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4021,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u32 Z1191 32),Z2181,(R u57 Z3118 57)⟩,⟨⟨(R u79 Z334 79),(R Z4123 u127 127),(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1493 85),Z2372,Z3433⟩,⟨(R u78 Z722 78),Z1791,(R Z2618 u59 59),Z3656⟩,⟨(R Z1011 u28 28),(R u101 Z1986 101),Z2832,Z3833⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4040,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1229 u96 96),Z2222,Z3200⟩,⟨⟨(R u65 Z443 65),Z4148,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u78 Z1545 78),Z2409,Z3512⟩,⟨(R u32 (R u12 Z794 12) 32),(R Z1839 u44 44),Z2666,Z3713⟩,⟨(R u85 Z1060 85),Z2023,Z2882,Z3882⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4086,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2310 101),(R (R Z3312 u96 96) u127 127)⟩,⟨⟨Z495,(R Z4164 u127 127),Z495,Z495⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2469,Z3566⟩,⟨Z894,(R u101 Z1892 101),(R u37 (R u21 Z2720 21) 37),Z3756⟩,⟨(R u85 Z1103 85),(R Z2059 u100 100),(R u57 Z2925 57),(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4105 u100 100),(R u12 Z158 12),(R u12 Z158 12)⟩,(R u92 Z1435 92),(R Z2352 u14 14),Z3331⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1727,(R u114 Z2579 114),Z3616⟩,⟨(R u27 Z945 27),(R u101 Z1937 101),Z2794,Z3799⟩,⟨Z1154,Z2135,(R u121 Z3027 121),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4025,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u32 Z1199 32),(R (R (R Z2195 u11 11) u44 44) u59 59),(R Z3155 u127 127)⟩,⟨⟨Z372,Z4128,Z372,Z372⟩,(R u32 Z1504 32),Z2376,Z3439⟩,⟨(R u79 Z755 79),Z1811,Z2636,Z3663⟩,⟨(R u92 Z1017 92),(R u101 Z1996 101),Z2851,Z3854⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4045,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u57 Z1242 57),Z2261,(R Z3207 u122 122)⟩,⟨⟨Z455,Z4152,Z455,Z455⟩,(R u32 (R u27 Z1554 27) 32),(R u79 Z2417 79),Z3519⟩,⟨(R u79 (R u78 Z807 78) 79),(R Z1843 u44 44),(R u114 Z2675 114),Z3719⟩,⟨(R u85 Z1066 85),Z2029,Z2887,Z3886⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4092,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u92 Z1316 92),(R u101 Z2320 101),Z3317⟩,⟨Z505,Z1659,Z2477,Z3572⟩,⟨(R Z908 u50 50),(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2746 85) 101),Z3760⟩,⟨(R u85 Z1109 85),(R u57 Z2070 57),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3982⟩⟩,⟨⟨⟨Z164,(R Z4110 u100 100),Z164,Z164⟩,(R u21 Z1449 21),Z2356,Z3339⟩,⟨(R u78 Z651 78),(R u114 Z1757 114),(R (R u114 Z2588 114) u122 122),Z3620⟩,⟨(R u27 Z956 27),(R u101 Z1941 101),Z2803,Z3817⟩,⟨(R u85 Z1159 85),(R (R Z2143 u44 44) u58 58),(R u92 Z3087 92),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4030,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1205,Z2203,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z403,(R Z4132 u127 127),Z403,Z403⟩,(R u32 Z1515 32),Z2387,Z3491⟩,⟨(R u79 Z770 79),Z1819,Z2643,Z3670⟩,⟨(R u92 Z1029 92),(R u101 Z2000 101),Z2862,Z3873⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4049 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u121 Z1268 121),Z2276,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z469,(R Z4156 u60 60),Z469,Z469⟩,(R u32 Z1562 32),Z2439,Z3525⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1875 37),Z2682,Z3735⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2045,Z2905,Z3904⟩⟩,⟨⟨⟨Z139,(R Z4097 u60 60),Z139,Z139⟩,(R u92 Z1328 92),Z2330,Z3321⟩,⟨(R (R Z562 u76 76) u91 91),(R u37 (R u1 Z1678 1) 37),Z2484,Z3578⟩,⟨(R u114 Z925 114),(R u37 Z1910 37),Z2769,Z3764⟩,⟨Z1129,(R u121 Z2093 121),(R u121 Z2938 121),Z3991⟩⟩,⟨⟨⟨Z247,Z4114,Z247,Z247⟩,(R u85 Z1475 85),(R u78 Z2362 78),Z3352⟩,⟨(R u78 Z706 78),Z1770,(R (R u114 Z2593 114) u122 122),Z3639⟩,⟨Z972,(R u37 Z1961 37),Z2813,Z3825⟩,⟨(R u85 Z1169 85),Z2154,(R u92 Z3097 92),(R Z4011 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4016 u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u32 Z1187 32),(R Z2168 u122 122),(R u57 Z3111 57)⟩,⟨⟨(R Z296 u69 69),Z4120,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1487 85),Z2369,Z3417⟩,⟨(R u78 Z719 78),Z1782,Z2613,Z3652⟩,⟨Z992,(R u37 Z1974 37),Z2826,Z3830⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4037,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1221,Z2219,Z3192⟩,⟨⟨(R u65 Z434 65),(R Z4138 u60 60),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u78 Z1536 78),(R Z2404 u15 15),Z3508⟩,⟨(R u79 Z775 79),Z1831,Z2653,Z3708⟩,⟨(R u21 Z1046 21),Z2019,Z2875,Z3879⟩⟩,⟨⟨⟨Z88,Z4083,Z88,Z88⟩,Z1294,Z2299,Z3302⟩,⟨⟨(R Z484 u14 14),(R Z4161 u127 127),(R Z484 u14 14),(R Z484 u14 14)⟩,(R u32 Z1609 32),(R (R Z2461 u44 44) u64 64),Z3551⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1889 101),(R u37 (R u21 Z2710 21) 37),Z3752⟩,⟨(R u21 Z1081 21),Z2053,Z2911,Z3909⟩⟩,⟨⟨⟨Z151,(R Z4102 u127 127),Z151,Z151⟩,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),Z2343,Z3327⟩,⟨(R (R (R u12 Z591 12) u28 28) u44 44),Z1712,(R Z2511 u50 50),Z3613⟩,⟨(R u27 Z941 27),(R u101 Z1934 101),(R u114 Z2791 114),Z3789⟩,⟨(R u21 Z1142 21),(R u121 Z2109 121),(R u121 Z2943 121),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4022 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u32 Z1193 32),(R (R Z2191 u44 44) u59 59),(R u121 Z3137 121)⟩,⟨⟨(R u79 Z335 79),Z4124,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1496,(R u78 Z2373 78),Z3434⟩,⟨(R u78 Z723 78),Z1808,(R Z2619 u59 59),Z3658⟩,⟨(R Z1013 u28 28),(R u101 Z1987 101),Z2838,Z3835⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4041,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1230 u96 96),Z2250,Z3204⟩,⟨⟨(R u65 Z446 65),Z4149,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u78 Z1546 78),(R u79 Z2412 79),Z3514⟩,⟨(R u32 (R u12 Z796 12) 32),(R Z1840 u44 44),(R (R Z2669 u50 50) u60 60),Z3715⟩,⟨(R u85 Z1061 85),Z2025,(R Z2883 u64 64),Z3883⟩⟩,⟨⟨⟨(R Z113 u11 11),Z4089,(R Z113 u11 11),(R Z113 u11 11)⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2313 101),(R (R Z3313 u96 96) u127 127)⟩,⟨⟨(R u78 Z502 78),(R Z4165 u60 60),(R u78 Z502 78),(R u78 Z502 78)⟩,(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2472,Z3568⟩,⟨Z897,(R u101 Z1894 101),(R u101 (R u85 Z2736 85) 101),Z3757⟩,⟨(R u85 Z1106 85),(R Z2060 u100 100),(R u57 Z2926 57),Z3916⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4107 u100 100),(R u12 Z159 12),(R u12 Z159 12)⟩,(R (R u92 (R (R Z1441 u76 76) u91 91) 92) u96 96),(R Z2353 u14 14),Z3333⟩,⟨(R u79 (R u78 Z645 78) 79),(R Z1735 u50 50),(R u114 Z2580 114),Z3617⟩,⟨Z946,(R u101 Z1938 101),(R u114 Z2796 114),Z3810⟩,⟨(R u85 Z1156 85),(R (R Z2138 u44 44) u58 58),(R u121 Z3028 121),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4027,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u32 Z1200 32),(R (R Z2196 u11 11) u59 59),Z3158⟩,⟨⟨Z400,Z4129,Z400,Z400⟩,Z1507,Z2382,Z3443⟩,⟨(R u79 Z761 79),(R Z1813 u100 100),Z2639,Z3665⟩,⟨(R u92 Z1020 92),(R u101 Z1997 101),(R Z2856 u127 127),Z3861⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4046,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u57 Z1245 57),(R (R Z2271 u76 76) u100 100),(R Z3209 u122 122)⟩,⟨⟨Z459,(R Z4153 u127 127),Z459,Z459⟩,(R u32 Z1557 32),(R u79 Z2421 79),Z3521⟩,⟨(R u79 Z812 79),(R Z1844 u44 44),(R u114 Z2677 114),Z3721⟩,⟨(R u85 Z1068 85),Z2030,Z2893,Z3899⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4093,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u92 Z1317 92),(R u101 Z2322 101),Z3318⟩,⟨(R Z509 u76 76),(R u37 (R u1 Z1666 1) 37),Z2479,Z3574⟩,⟨(R u114 Z922 114),Z1905,Z2753,Z3761⟩,⟨(R u85 Z1111 85),(R u57 Z2074 57),(R u121 Z2935 121),Z3983⟩⟩,⟨⟨⟨Z173,(R (R Z4111 u60 60) u100 100),Z173,Z173⟩,(R u21 Z1452 21),Z2358,Z3340⟩,⟨(R u78 Z654 78),(R u114 Z1758 114),(R (R u114 Z2589 114) u122 122),Z3632⟩,⟨Z959,Z1957,Z2806,Z3820⟩,⟨(R u85 Z1166 85),Z2145,(R u92 Z3088 92),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4031 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1214,Z2205,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z404,Z4134,Z404,Z404⟩,Z1518,Z2388,Z3495⟩,⟨(R u79 Z771 79),Z1821,Z2644,Z3680⟩,⟨(R u92 Z1033 92),Z2009,Z2863,Z3874⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4079 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u121 Z1271 121),(R u37 Z2278 37),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u12 Z473 12),(R Z4157 u60 60),(R u12 Z473 12),(R u12 Z473 12)⟩,(R u27 Z1566 27),Z2444,Z3540⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1878 37),(R u114 Z2684 114),Z3742⟩,⟨Z1076,Z2046,Z2906,Z3905⟩⟩,⟨⟨⟨Z141,(R Z4098 u60 60),Z141,Z141⟩,(R Z1339 u122 122),Z2332,Z3322⟩,⟨(R u12 Z576 12),(R u101 (R u65 Z1692 65) 101),Z2485,Z3579⟩,⟨(R u114 Z927 114),(R u37 Z1911 37),Z2773,Z3774⟩,⟨(R u21 Z1130 21),(R u121 Z2096 121),(R u121 Z2939 121),Z3992⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u14 14),Z4115,(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,(R u85 Z1478 85),(R u78 Z2365 78),Z3353⟩,⟨(R u78 Z709 78),Z1771,Z2594,Z3641⟩,⟨Z981,(R u37 Z1969 37),Z2814,Z3826⟩,⟨(R u85 Z1170 85),Z2158,(R u92 Z3098 92),(R Z4012 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4017,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1189,(R Z2169 u122 122),(R u57 Z3112 57)⟩,⟨⟨(R u79 Z331 79),(R Z4121 u60 60),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1488 85),(R u78 Z2370 78),Z3418⟩,⟨(R u78 Z720 78),Z1785,(R Z2615 u59 59),Z3653⟩,⟨Z995,Z1983,Z2829,Z3831⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4038 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1224,Z2220,Z3198⟩,⟨⟨(R u65 Z437 65),Z4139,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u78 Z1543 78),(R Z2406 u15 15),Z3509⟩,⟨(R u79 Z776 79),Z1834,Z2654,Z3710⟩,⟨(R u21 Z1050 21),Z2020,(R Z2880 u64 64),Z3880⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4084,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1305,(R u101 Z2304 101),Z3304⟩,⟨⟨(R u78 Z491 78),(R Z4162 u60 60),(R u78 Z491 78),(R u78 Z491 78)⟩,(R u32 Z1620 32),Z2466,Z3563⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1890 101),(R u37 (R u21 Z2716 21) 37),Z3754⟩,⟨(R u21 Z1083 21),Z2057,(R u57 Z2923 57),Z3911⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4103 u100 100),(R u12 Z155 12),(R u12 Z155 12)⟩,(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),Z2346,Z3328⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1723,(R u121 (R u114 Z2516 114) 121),Z3614⟩,⟨Z943,(R u101 Z1935 101),(R u114 Z2792 114),Z3791⟩,⟨(R u21 Z1143 21),Z2112,(R u121 Z2944 121),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4023,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u32 Z1196 32),(R (R (R Z2193 u11 11) u44 44) u59 59),(R u121 Z3138 121)⟩,⟨⟨Z336,Z4126,Z336,Z336⟩,Z1500,(R u78 Z2374 78),Z3436⟩,⟨(R u79 Z751 79),Z1809,(R Z2620 u59 59),Z3660⟩,⟨(R Z1014 u28 28),(R u101 Z1988 101),Z2839,Z3840⟩⟩,⟨⟨⟨Z61,Z4043,Z61,Z61⟩,Z1235,Z2252,(R Z3205 u122 122)⟩,⟨⟨(R u65 Z449 65),Z4150,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1548 u96 96),Z2413,Z3515⟩,⟨(R u32 Z797 32),Z1841,(R Z2672 u60 60),Z3716⟩,⟨(R u85 Z1064 85),Z2026,(R Z2884 u64 64),Z3884⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4090,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z2316 101),(R (R Z3314 u96 96) u127 127)⟩,⟨⟨(R u78 Z503 78),(R (R Z4166 u60 60) u127 127),(R u78 Z503 78),(R u78 Z503 78)⟩,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2474,Z3569⟩,⟨(R Z905 u50 50),(R u101 Z1895 101),(R u101 (R u85 Z2742 85) 101),Z3758⟩,⟨(R u85 Z1107 85),Z2064,(R u57 Z2927 57),(R Z3917 u127 127)⟩⟩,⟨⟨⟨Z160,(R Z4108 u100 100),Z160,Z160⟩,(R (R u92 (R (R Z1443 u76 76) u91 91) 92) u96 96),(R Z2354 u14 14),Z3337⟩,⟨(R u79 (R u78 Z647 78) 79),(R Z1737 u50 50),(R u114 Z2583 114),Z3618⟩,⟨(R u27 Z953 27),(R u101 Z1939 101),(R u114 Z2797 114),Z3813⟩,⟨(R u85 Z1157 85),(R (R Z2140 u44 44) u58 58),(R u121 Z3039 121),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4028,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1201,Z2198,Z3178⟩,⟨⟨Z401,(R Z4130 u60 60),Z401,Z401⟩,(R u32 Z1511 32),Z2383,Z3447⟩,⟨(R u79 Z763 79),(R Z1814 u100 100),Z2641,Z3666⟩,⟨(R u92 Z1023 92),(R u101 Z1998 101),(R Z2858 u127 127),Z3866⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4047 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u57 (R u27 Z1248 27) 57),(R (R Z2273 u76 76) u100 100),(R Z3210 u122 122)⟩,⟨⟨(R u12 Z462 12),Z4154,(R u12 Z462 12),(R u12 Z462 12)⟩,(R u32 (R u27 Z1558 27) 32),(R u79 Z2426 79),Z3522⟩,⟨(R u78 Z818 78),(R u37 Z1873 37),Z2678,Z3722⟩,⟨(R u85 Z1069 85),Z2031,Z2899,Z3900⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4095,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u92 Z1325 92),Z2325,Z3319⟩,⟨(R u79 Z551 79),(R u37 (R u1 Z1672 1) 37),Z2482,Z3575⟩,⟨Z923,(R u37 Z1907 37),Z2767,Z3762⟩,⟨(R u85 Z1112 85),(R u57 Z2076 57),(R u121 Z2936 121),Z3984⟩⟩,⟨⟨⟨Z179,(R Z4112 u100 100),Z179,Z179⟩,(R u21 Z1456 21),(R u78 Z2359 78),Z3341⟩,⟨(R u78 Z698 78),(R Z1760 u100 100),(R (R u114 Z2591 114) u122 122),Z3635⟩,⟨Z968,Z1958,Z2811,Z3823⟩,⟨(R u85 Z1167 85),Z2148,Z3095,Z4009⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4032,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1215,Z2211,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z405,Z4135,Z405,Z405⟩,(R Z1525 u14 14),Z2390,Z3500⟩,⟨(R u79 Z772 79),Z1822,Z2645,Z3692⟩,⟨(R u92 Z1035 92),Z2011,Z2866,Z3875⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4080 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u121 Z1280 121),(R u37 Z2287 37),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u12 Z474 12),Z4158,(R u12 Z474 12),(R u12 Z474 12)⟩,(R u27 Z1571 27),(R (R Z2456 u44 44) u64 64),Z3545⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1879 37),(R u114 Z2686 114),Z3746⟩,⟨(R u21 Z1077 21),Z2047,Z2907,(R Z3906 u100 100)⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4099,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u27 Z1352 27),Z2335,Z3323⟩,⟨(R (R (R u12 (R Z588 u11 11) 12) u28 28) u44 44),(R u101 (R u65 Z1698 65) 101),Z2486,Z3589⟩,⟨(R u114 Z929 114),(R u37 Z1913 37),(R Z2776 u50 50),Z3784⟩,⟨(R u21 Z1131 21),(R u121 Z2100 121),(R u121 Z2940 121),(R Z3993 u100 100)⟩⟩,⟨⟨⟨(R u78 Z284 78),Z4117,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u85 Z1481 85),Z2366,Z3378⟩,⟨(R u78 Z712 78),Z1773,Z2600,Z3645⟩,⟨(R Z983 u91 91),(R u37 Z1971 37),Z2815,Z3827⟩,⟨(R u85 Z1171 85),(R Z2164 u122 122),(R Z3099 u122 122),Z4013⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
