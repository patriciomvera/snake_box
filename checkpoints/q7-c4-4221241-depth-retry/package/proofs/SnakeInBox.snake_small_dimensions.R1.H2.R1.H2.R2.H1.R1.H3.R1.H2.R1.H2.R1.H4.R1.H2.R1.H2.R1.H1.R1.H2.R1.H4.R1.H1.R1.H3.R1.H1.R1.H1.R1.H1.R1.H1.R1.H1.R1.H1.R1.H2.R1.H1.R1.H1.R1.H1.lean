import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2755178 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 10469859356) (lf 155653) (lf 155653)) (lf 1417261) (lf 123709085573321) (lf 16712130791)) (node (node (lf 86321394720901) (lf 15033172035) (lf 86321394720901) (lf 86321394720901)) (lf 1387141674136010772) (lf 14967070875) (lf 3416479)) (node (node (lf 2080563219) (lf 17047576702) (lf 2080563219) (lf 2080563219)) (lf 12819325087) (lf 15101264080) (lf 3342663)) (node (lf 105014031999119) (lf 1477220814650114056) (lf 69826572574767) (lf 3539315))) (node (node (node (lf 4630683653) (lf 10604077086) (lf 4630683653) (lf 4630683653)) (lf 8707709976289488437388) (lf 8265082710607389065360) (lf 2056315)) (node (node (lf 82209907429036952849055752) (lf 17047249022) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16711622837) (lf 53332690034775) (lf 3490073)) (node (lf 18143619768341) (lf 12752191664) (lf 128108608413863) (lf 3490133)) (node (lf 10625756950164884652048) (lf 1794255) (lf 1974385) (lf 3506559))) (node (node (node (lf 79187223900077411688054791) (lf 819235) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 8781505959783715618958) (lf 1540282755446358086) (lf 8389500989)) (node (node (lf 1220629) (lf 131955757547606) (lf 1220629) (lf 1220629)) (lf 33539064504349) (lf 123710025195735) (lf 3162411)) (node (lf 828746454143238280) (lf 55530236715013) (lf 136355549880520) (lf 3228003)) (node (lf 55528894341157) (lf 1695823) (lf 1085498367919587536) (lf 16644177936))) (node (node (node (lf 40133315338245) (lf 13087703092) (lf 40133315338245) (lf 40133315338245)) (lf 434227) (lf 123709622509769) (lf 140203773386943)) (node (node (lf 99516339658901) (lf 2031716) (lf 99516339658901) (lf 99516339658901)) (lf 16980091061) (lf 9371954918371161194702) (lf 3506487)) (node (lf 981886983818403986) (lf 98531217785703672605851654) (lf 62129722466349) (lf 3244397)) (node (lf 2617548809) (lf 13893165199) (lf 2007219) (lf 15771828248)))) (node (node (node (node (lf 1335429) (lf 138548935098396) (lf 1335429) (lf 1335429)) (lf 4094009381) (lf 123709085573265) (lf 16577781975)) (node (node (lf 112710479093893) (lf 15435874371) (lf 112710479093893) (lf 112710479093893)) (lf 9002839869819446395028) (lf 794715) (lf 3547567)) (node (node (lf 5838659591) (lf 16913465468) (lf 5838659591) (lf 5838659591)) (lf 17114325151) (lf 1053968771877191842) (lf 3457353)) (node (lf 999903581552459918) (lf 128107668906121) (lf 110621361578709332567638062) (lf 3219847))) (node (node (node (lf 11074084997) (lf 138549069316126) (lf 11074084997) (lf 11074084997)) (lf 4228243495) (lf 679955) (lf 8523833435)) (node (node (lf 936845489248256136) (lf 126457259802696) (lf 936845489248256136) (lf 936845489248256136)) (lf 4228358203) (lf 53332690001951) (lf 3293467)) (node (lf 10330320810210796666888) (lf 581699) (lf 9076870068535266394278) (lf 3424599)) (node (lf 417827) (lf 1053962173398220994) (lf 1657386792662171728) (lf 9663963152))) (node (node (node (lf 13355786375) (lf 1925155) (lf 13355786375) (lf 13355786375)) (lf 3288702993) (lf 12617996332616565440534) (lf 139105000128700)) (node (node (lf 29139004497941) (lf 15033204832) (lf 29139004497941) (lf 29139004497941)) (lf 68723570810909) (lf 140202833862871) (lf 3326251)) (node (lf 972878684850651272) (lf 109964384813188) (lf 876643) (lf 3391845)) (node (lf 1368103) (lf 6375989319) (lf 1085497268139327664) (lf 86871619387416))) (node (node (node (lf 4899086345) (lf 12080414772) (lf 4899086345) (lf 4899086345)) (lf 417811) (lf 119311441666201) (lf 1148555359906676926)) (node (node (lf 810731505810817156) (lf 15772467302) (lf 810731505810817156) (lf 810731505810817156)) (lf 103915996946589) (lf 1843297) (lf 3178813)) (node (lf 846763051944411276) (lf 113812943986823) (lf 139104396091597) (lf 3285391)) (node (lf 162730942447624) (lf 1712209) (lf 2023603) (lf 139648178307096)))) (node (node (node (node (lf 1597575) (lf 98966650126366) (lf 1597575) (lf 1597575)) (lf 11879686285) (lf 114912724066449) (lf 136905641107641)) (node (node (lf 96217938927759) (lf 1925315) (lf 96217938927759) (lf 96217938927759)) (lf 3422871575) (lf 1024097) (lf 3490065)) (node (lf 87421443301511) (lf 12819341497) (lf 1603336999258325028) (lf 3195211)) (node (lf 18144022437905) (lf 8560262138234951729288) (lf 140203907735759) (lf 3441021))) (node (node (node (lf 11074183301) (lf 1335363) (lf 11074183301) (lf 11074183301)) (lf 11879702671) (lf 14430134419) (lf 16980599003)) (node (node (lf 1812127763) (lf 16644636744) (lf 1812127763) (lf 1812127763)) (lf 94905178124558541550665754) (lf 52232909938719) (lf 3244321)) (node (lf 1261025489527685128) (lf 1630403) (lf 9076870067985174806694) (lf 3211615)) (node (lf 1466531) (lf 630853) (lf 1657386792527724592) (lf 13087408144))) (node (node (node (lf 11208417415) (lf 16107462768) (lf 11208417415) (lf 11208417415)) (lf 11879702673) (lf 119311441649815) (lf 2089087)) (node (node (lf 3556974613) (lf 131956428636256) (lf 3556974613) (lf 3556974613)) (lf 12685107381) (lf 140202833862815) (lf 3391797)) (node (lf 87421711769747) (lf 56630151028807) (lf 1925347) (lf 3539301)) (node (lf 843815) (lf 7449731087) (lf 811091) (lf 10201096216))) (node (node (node (lf 110510650499207) (lf 131953475846196) (lf 110510650499207) (lf 110510650499207)) (lf 837768498751226002) (lf 136904298930329) (lf 3187075)) (node (node (lf 1677910035) (lf 139653412798566) (lf 1677910035) (lf 1677910035)) (lf 9298010295745849426076) (lf 6510223393) (lf 3211583)) (node (lf 103364630315148) (lf 127008023109831) (lf 1135039063399415980) (lf 3441009)) (node (lf 1532077) (lf 62127843434513) (lf 1859795) (lf 98966515908636)))) (node (node (node (node (lf 1089541) (lf 117658348077086) (lf 1089541) (lf 1089541)) (lf 15906218149) (lf 132506252353737) (lf 1121531563521802424)) (node (node (lf 113811198828687) (lf 2031811) (lf 113811198828687) (lf 113811198828687)) (lf 170427658059798) (lf 630813) (lf 3375385)) (node (lf 118208171532423) (lf 104466222612656) (lf 1612349146651181094) (lf 3359055)) (node (lf 53328528777241) (lf 1679555) (lf 140203773452463) (lf 3383707))) (node (node (node (lf 4764803079) (lf 14362001443) (lf 4764803079) (lf 4764803079)) (lf 16040452263) (lf 565269) (lf 9372081034554964132026)) (node (node (lf 10403111059) (lf 14362116182) (lf 10403111059) (lf 10403111059)) (lf 12550824091) (lf 69825364418591) (lf 3424553)) (node (lf 101715094446217) (lf 5167980613) (lf 136905372803273) (lf 3440993)) (node (lf 6778363941) (lf 15906513101) (lf 132507192074417) (lf 9664495632))) (node (node (node (lf 1122313) (lf 16912769148) (lf 1122313) (lf 1122313)) (lf 132503030833297) (lf 9076798002144061571222) (lf 1720444884832075838)) (node (node (lf 86321931657363) (lf 15435874404) (lf 86321931657363) (lf 86321931657363)) (lf 139100906021045) (lf 140202699579599) (lf 3359031)) (node (lf 102815008776339) (lf 56630687948871) (lf 62129722662989) (lf 3457383)) (node (lf 6912532487) (lf 16040730831) (lf 2023669) (lf 123155503644696))) (node (node (node (lf 110511187370117) (lf 13422362691) (lf 110511187370117) (lf 110511187370117)) (lf 1387141674136125476) (lf 1117012018962432152) (lf 3260675)) (node (node (lf 47830836387863) (lf 2031851) (lf 47830836387863) (lf 47830836387863)) (lf 4228243487) (lf 123709958062288) (lf 3178821)) (node (lf 86441664369572614550798358) (lf 1646665) (lf 69826572574823) (lf 3539313)) (node (lf 1925295) (lf 62128917192777) (lf 16980582645) (lf 117658213859356))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15771861020) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288703013) (lf 132505178595529) (lf 16712130775)) (node (node (lf 95117487743109) (lf 15033983072) (lf 95117487743109) (lf 95117487743109)) (lf 6936804533563976614036) (lf 14698569883) (lf 3449251)) (node (node (lf 5838659603) (lf 16644964464) (lf 5838659603) (lf 5838659603)) (lf 17114325179) (lf 1859683) (lf 3375433)) (node (lf 855771350710796430) (lf 1477224663142154248) (lf 69826438291535) (lf 3252619))) (node (node (node (lf 4630814725) (lf 15771877406) (lf 4630814725) (lf 4630814725)) (lf 3288719399) (lf 1728595) (lf 8523849851)) (node (node (lf 792713258540826760) (lf 117661166649416) (lf 792713258540826760) (lf 792713258540826760)) (lf 136901614280857) (lf 69825498701915) (lf 3522841)) (node (lf 13745439023113) (lf 12617973936) (lf 127008828350631) (lf 3539285)) (node (lf 1335331) (lf 1925327) (lf 62129856946225) (lf 3539327))) (node (node (node (lf 9597689991) (lf 1335396) (lf 9597689991) (lf 9597689991)) (lf 1450033) (lf 1540282755446358038) (lf 1711436586065690684)) (node (node (lf 29138736029715) (lf 16644751446) (lf 29138736029715) (lf 29138736029715)) (lf 68723570860085) (lf 140202833862875) (lf 3244331)) (node (lf 972861642219094152) (lf 6778626117) (lf 1925227) (lf 3309923)) (node (lf 55528894275589) (lf 5436465223) (lf 1085498367919587504) (lf 138548129792016))) (node (node (node (lf 1677795333) (lf 109963242962996) (lf 1677795333) (lf 1677795333)) (lf 3959857203) (lf 136904298930391) (lf 1148555360443678942)) (node (node (lf 99516071190661) (lf 16912449636) (lf 99516071190661) (lf 99516071190661)) (lf 12684992669) (lf 8265145767599913156766) (lf 3522871)) (node (lf 981886983952621714) (lf 98531217821735768159698950) (lf 68726792429613) (lf 3309933)) (node (lf 3288653833) (lf 16040845519) (lf 2056439) (lf 131951596797976)))) (node (node (node (node (lf 1597573) (lf 139648446742556) (lf 1597573) (lf 1597573)) (lf 7315365933) (lf 132505178595473) (lf 136905775456473)) (node (node (lf 43432789794823) (lf 15436636262) (lf 43432789794823) (lf 43432789794823)) (lf 9002857884217955877012) (lf 8389402715) (lf 3383707)) (node (node (lf 84023517438318590189256710) (lf 17047683198) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 140200551866527) (lf 55531981545509) (lf 3490121)) (node (lf 999903581552427150) (lf 8560262142083443769540) (lf 140203907735783) (lf 3375485))) (node (node (node (lf 13221568645) (lf 139648580960286) (lf 13221568645) (lf 13221568645)) (lf 7449600047) (lf 6107619411) (lf 8523833403)) (node (node (lf 936845489248239752) (lf 13422649416) (lf 936845489248239752) (lf 936845489248239752)) (lf 4094124083) (lf 69825498701903) (lf 3490079)) (node (lf 10330320810210796666888) (lf 680003) (lf 8781695141208057757862) (lf 3473751)) (node (lf 811043) (lf 1679437) (lf 1657386792662171696) (lf 10939924496))) (node (node (node (lf 10134610055) (lf 1335403) (lf 10134610055) (lf 10134610055)) (lf 7583703085) (lf 119311441748167) (lf 139105000063164)) (node (node (lf 1946361877) (lf 126458870415456) (lf 1946361877) (lf 1946361877)) (lf 11658617006051033448476) (lf 123710025162911) (lf 3178801)) (node (lf 1269787) (lf 112163408068740) (lf 1007723) (lf 3424613)) (node (lf 385063) (lf 7449731143) (lf 1007715) (lf 10200834072))) (node (node (node (lf 4899151881) (lf 126455917625396) (lf 4899151881) (lf 4899151881)) (lf 12550840499) (lf 136903762043033) (lf 1148553160883421374)) (node (node (lf 810733704834072708) (lf 131956831289446) (lf 810733704834072708) (lf 810733704834072708)) (lf 139100905971885) (lf 6510338129) (lf 3244349)) (node (lf 86321998758028) (lf 127008023060679) (lf 139104396091565) (lf 3342703)) (node (lf 162730942431240) (lf 53331750412361) (lf 2056419) (lf 86871887822876)))) (node (node (node (node (lf 1335443) (lf 10603749406) (lf 1335443) (lf 1335443)) (lf 15906250925) (lf 132506252353741) (lf 136904835801273)) (node (node (lf 113810124972175) (lf 16107044931) (lf 113810124972175) (lf 113810124972175)) (lf 4228177943) (lf 794653) (lf 3358995)) (node (lf 118208171548823) (lf 12819341489) (lf 1603340847750348836) (lf 3244363)) (node (lf 53328528793625) (lf 8560262142083443769480) (lf 140203907735727) (lf 3473789))) (node (node (node (lf 13221666949) (lf 1597603) (lf 13221666949) (lf 13221666949)) (lf 16040468655) (lf 14698569875) (lf 16980598971)) (node (node (lf 82814444134824463330082835) (lf 138551887888456) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819341499) (lf 69825364451359) (lf 3326241)) (node (lf 1261025489527668744) (lf 1728707) (lf 136905372803303) (lf 3318163)) (node (lf 1859747) (lf 7315497029) (lf 132507192107241) (lf 109960827043856))) (node (node (node (lf 13355901063) (lf 2031651) (lf 13355901063) (lf 13355901063)) (lf 16174686383) (lf 118211661586583) (lf 69827243532351)) (node (node (lf 3557007381) (lf 16644833376) (lf 3557007381) (lf 3557007381)) (lf 12685107357) (lf 140202699612375) (lf 3473717)) (node (lf 102815008792731) (lf 56630687899719) (lf 2056427) (lf 3359079)) (node (lf 6912532487) (lf 100949364644900102929432590) (lf 811059) (lf 13087473688))) (node (node (node (lf 110511187370119) (lf 16644472884) (lf 110511187370119) (lf 110511187370119)) (lf 1482805) (lf 136903761928345) (lf 3195139)) (node (node (lf 47830433718291) (lf 16107044971) (lf 47830433718291) (lf 47830433718291)) (lf 1564735) (lf 1585320401457250336) (lf 3277119)) (node (lf 1302559) (lf 127008023044231) (lf 1080994218401956012) (lf 3457393)) (node (lf 1925293) (lf 53331750395977) (lf 1859763) (lf 10469531676)))) (node (node (node (node (lf 1409359877) (lf 123155906297886) (lf 1409359877) (lf 1409359877)) (lf 12684992653) (lf 123709085524113) (lf 9187586568371679461560)) (node (node (lf 927837190414786694) (lf 16912449603) (lf 927837190414786694) (lf 927837190414786694)) (lf 170428463366166) (lf 1024029) (lf 3408153)) (node (lf 711652314142883974) (lf 104466222612656) (lf 1612345298024710182) (lf 3375445)) (node (lf 53328528777233) (lf 1794253) (lf 131407143362735) (lf 3408255))) (node (node (node (lf 2617434119) (lf 14362632278) (lf 2617434119) (lf 2617434119)) (lf 12819226767) (lf 186922480205844) (lf 2072701)) (node (node (lf 12013756563) (lf 126458199326806) (lf 12013756563) (lf 12013756563)) (lf 16845856923) (lf 69825364353055) (lf 3457321)) (node (lf 119307280490633) (lf 55530505183301) (lf 136355549880550) (lf 3473761)) (node (lf 3557072901) (lf 15906480325) (lf 132507057856721) (lf 126453501706256))) (node (node (node (lf 1677795335) (lf 17046683683) (lf 1677795335) (lf 1677795335)) (lf 16174686353) (lf 9076770979996205891734) (lf 1720444884831944766)) (node (node (lf 99516071190675) (lf 876644) (lf 99516071190675) (lf 99516071190675)) (lf 139100906021021) (lf 122609976598687) (lf 3408183)) (node (lf 837756402579759250) (lf 56630151012359) (lf 62129722662957) (lf 3506535)) (node (lf 95668720124038) (lf 14027448463) (lf 2056437) (lf 10201366552))) (node (node (node (lf 110511187435657) (lf 13423370312) (lf 110511187435657) (lf 110511187435657)) (lf 1387141674136125460) (lf 778331) (lf 3293443)) (node (node (lf 1677910023) (lf 16912449643) (lf 1677910023) (lf 1677910023)) (lf 8523341871) (lf 15101313240) (lf 3227973)) (node (lf 122606218076311) (lf 40136939708425) (lf 62129856897103) (lf 3359091)) (node (lf 1532067) (lf 53331750363153) (lf 16712114357) (lf 123155772080156))))) (node (node (node (node (node (lf 1106053) (lf 131951865233436) (lf 1106053) (lf 1106053)) (lf 4094042157) (lf 114912858284177) (lf 17114783975)) (node (node (lf 95118293082253) (lf 819267) (lf 95118293082253) (lf 95118293082253)) (lf 9002857885867424759972) (lf 16846119067) (lf 3482023)) (node (node (lf 2080563207) (lf 138554572243056) (lf 2080563207) (lf 2080563207)) (lf 12819226783) (lf 6913040483) (lf 3408201)) (node (lf 999886538786652302) (lf 1477224663142137864) (lf 69826438291503) (lf 3449251))) (node (node (node (lf 9463472261) (lf 131951999451166) (lf 9463472261) (lf 9463472261)) (lf 4228259887) (lf 712787) (lf 8389615707)) (node (node (lf 936828446616682632) (lf 123158724870216) (lf 936828446616682632) (lf 936828446616682632)) (lf 16711622809) (lf 53332690001999) (lf 3244315)) (node (lf 18143619768329) (lf 1597507) (lf 131407143297191) (lf 3359063)) (node (lf 303139) (lf 1794243) (lf 62129856716849) (lf 83572547584016))) (node (node (node (lf 10134560903) (lf 15435874339) (lf 10134560903) (lf 10134560903)) (lf 3288719377) (lf 1540278906820018198) (lf 139105000128748)) (node (node (lf 1677893651) (lf 138552827412566) (lf 1677893651) (lf 1677893651)) (lf 33538661785629) (lf 123710025195679) (lf 3260715)) (node (lf 972878684850667668) (lf 6778560517) (lf 893035) (lf 3342691)) (node (lf 99517413499013) (lf 6376005711) (lf 1085498367919390896) (lf 139647641436176))) (node (node (node (lf 1677860873) (lf 117659824472116) (lf 1677860873) (lf 1677860873)) (lf 3557187603) (lf 123709622509721) (lf 1148555360443678910)) (node (node (lf 99516339626117) (lf 17046683748) (lf 99516339626117) (lf 99516339626117)) (lf 16980091053) (lf 9371954918371161129118) (lf 3359035)) (node (lf 1286173) (lf 118211393167559) (lf 110016824881924623630434348) (lf 3342701)) (node (lf 162730942447652) (lf 16040714383) (lf 2023651) (lf 16644243480)))) (node (node (node (node (lf 1204359) (lf 10603487262) (lf 1204359) (lf 1204359)) (lf 11879686309) (lf 123709085556937) (lf 136905775456441)) (node (node (lf 87420906365063) (lf 1925187) (lf 87420906365063) (lf 87420906365063)) (lf 9002857885867424645268) (lf 1024091) (lf 3490055)) (node (node (lf 87421443301523) (lf 139654889193596) (lf 87421443301523) (lf 87421443301523)) (lf 140200551768223) (lf 1603340847750594628) (lf 3539273)) (node (lf 18144022470681) (lf 7969930299079227113608) (lf 132507192058063) (lf 3391869))) (node (node (node (lf 10000375941) (lf 12080021539) (lf 10000375941) (lf 10000375941)) (lf 11879702695) (lf 5839151123) (lf 8255135803)) (node (node (lf 1204243) (lf 15772221512) (lf 1204243) (lf 1204243)) (lf 8254890043) (lf 69825498701855) (lf 3522847)) (node (lf 1261025489527685140) (lf 811075) (lf 9076843046387410583718) (lf 3490135)) (node (lf 1351843) (lf 663629) (lf 13577312605488510795824) (lf 98965710602256))) (node (node (node (lf 11208351879) (lf 1925283) (lf 11208351879) (lf 11208351879)) (lf 7583703057) (lf 122610110881991) (lf 1139548161054703804)) (node (node (lf 29138736029701) (lf 15033262176) (lf 29138736029701) (lf 29138736029701)) (lf 11658900734477227884572) (lf 140202833862863) (lf 3309873)) (node (lf 10404368998033204142098) (lf 1630279) (lf 1941739) (lf 3457381)) (node (lf 6912598055) (lf 5302181903) (lf 1007699) (lf 10939990040))) (node (node (node (lf 79791760533807327459983364) (lf 12080472116) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12148170899) (lf 136904298930377) (lf 9408965512754617893054)) (node (node (lf 1237015) (lf 16644882534) (lf 1237015) (lf 1237015)) (lf 139100905971869) (lf 6510338081) (lf 3277117)) (node (lf 103364630364308) (lf 118210990497927) (lf 132507057627309) (lf 3375473)) (node (lf 10994736881380318609442) (lf 62127843434569) (lf 2056403) (lf 10469269532)))) (node (node (node (node (lf 1597587) (lf 13087522846) (lf 1597587) (lf 1597587)) (lf 12684992677) (lf 123709085556881) (lf 1121531563521933528)) (node (node (lf 113811198713999) (lf 16107724912) (lf 113811198713999) (lf 113811198713999)) (lf 170428463464486) (lf 8389402653) (lf 3178773)) (node (lf 118207768879239) (lf 12819308721) (lf 1892455) (lf 3293515)) (node (lf 53328528793617) (lf 12175328519692063703106) (lf 132507191861423) (lf 3539325))) (node (node (node (lf 1105927) (lf 13422362659) (lf 1105927) (lf 1105927)) (lf 12819226791) (lf 981902380672499858) (lf 17114816731)) (node (node (lf 10134659219) (lf 139651399532616) (lf 10134659219) (lf 10134659219)) (lf 12685107355) (lf 69825364418639) (lf 3375401)) (node (lf 101715094462613) (lf 1859779) (lf 132506789404873) (lf 3375457)) (node (lf 1351717) (lf 893005) (lf 132507192107217) (lf 117657408552976))) (node (node (node (lf 13356032135) (lf 2031779) (lf 13356032135) (lf 13356032135)) (lf 11879686289) (lf 9076798002144061571270) (lf 69826438225983)) (node (node (lf 3556941829) (lf 138553498501216) (lf 3556941829) (lf 3556941829)) (lf 16980091067) (lf 122610245099679) (lf 3506485)) (node (lf 120407194837147) (lf 47833655336967) (lf 1941613) (lf 3408231)) (node (lf 3154436103) (lf 14027448519) (lf 679987) (lf 109961363914776))) (node (node (node (lf 84122371432581) (lf 138550545711156) (lf 84122371432581) (lf 84122371432581)) (lf 29140480991253) (lf 1117015867454570696) (lf 3227907)) (node (node (lf 17044108140551) (lf 16108052592) (lf 17044108140551) (lf 17044108140551)) (lf 4228341791) (lf 123710025179345) (lf 3350935)) (node (lf 52231030448159) (lf 7896134315035445444742) (lf 1135037413930401964) (lf 3482023)) (node (lf 1433763) (lf 62127843418185) (lf 1728691) (lf 13087506460)))) (node (node (node (node (lf 4630585349) (lf 10604019742) (lf 4630585349) (lf 4630585349)) (lf 15906349229) (lf 132505178546321) (lf 1121531562716496056)) (node (node (lf 927837191354310790) (lf 16913031292) (lf 927837191354310790) (lf 927837191354310790)) (lf 1396149972701069334) (lf 8389238813) (lf 3424537)) (node (lf 963857191810515078) (lf 12752224440) (lf 1612349146650951718) (lf 3391829)) (node (lf 53328528744465) (lf 1925325) (lf 8855513644349823500462) (lf 3441023))) (node (node (node (lf 4764917767) (lf 15033172003) (lf 4764917767) (lf 4764917767)) (lf 16040583343) (lf 1761367) (lf 68727732019261)) (node (node (lf 14161240211) (lf 14362173526) (lf 14161240211) (lf 14161240211)) (lf 9224227824150620029082) (lf 105784551419033653416149022) (lf 3506473)) (node (lf 119309428007061) (lf 6778593349) (lf 131957033582792) (lf 3514795)) (node (lf 6778429477) (lf 15906480269) (lf 132507057856689) (lf 15771762704))) (node (node (node (lf 40133852209159) (lf 17046986878) (lf 40133852209159) (lf 40133852209159)) (lf 1080961229026328720) (lf 9076798002144061472918) (lf 1720444884026638398)) (node (node (lf 99516339626131) (lf 1925220) (lf 99516339626131) (lf 99516339626131)) (lf 12685058221) (lf 140202699579551) (lf 3424567)) (node (lf 981871590655615122) (lf 56630687883271) (lf 68727060930637) (lf 3539303)) (node (lf 126455515504802) (lf 14966972615) (lf 2007267) (lf 126454038577176))) (node (node (node (lf 684626317392527492) (lf 14362001475) (lf 684626317392527492) (lf 684626317392527492)) (lf 1387137825643986964) (lf 6376087579) (lf 3326211)) (node (node (lf 47830433718279) (lf 16913358972) (lf 47830433718279) (lf 47830433718279)) (lf 8523341855) (lf 15101313232) (lf 3211591)) (node (lf 105014032031887) (lf 1477224663142154308) (lf 62129856897071) (lf 3391859)) (node (lf 1925307) (lf 62127843385361) (lf 16980549813) (lf 10469802012))))) (node (node (node (node (node (lf 1204357) (lf 16644276252) (lf 1204357) (lf 1204357)) (lf 7315267629) (lf 132506252353743) (lf 17114783959)) (node (node (lf 112710479126669) (lf 1597540) (lf 112710479126669) (lf 112710479126669)) (lf 9002857885867424759956) (lf 1126021967331868826) (lf 3514795)) (node (node (lf 5838725143) (lf 139654083887216) (lf 5838725143) (lf 5838725143)) (lf 17114325167) (lf 106993846205060452603936802) (lf 3424585)) (node (lf 999903581552459926) (lf 128106595147913) (lf 110620845065368920025317422) (lf 3187075))) (node (node (node (lf 10000343173) (lf 16644292638) (lf 10000343173) (lf 10000343173)) (lf 7449485359) (lf 745555) (lf 8389615675)) (node (node (lf 936845489248256140) (lf 13422592072) (lf 936845489248256140) (lf 936845489248256140)) (lf 136351858458776) (lf 69825498701911) (lf 3277083)) (node (lf 18143619751945) (lf 565315) (lf 9076870068535266394310) (lf 3408215)) (node (lf 319523) (lf 1925339) (lf 62129722499121) (lf 86871082516496))) (node (node (node (lf 11208302727) (lf 15436374118) (lf 11208302727) (lf 11208302727)) (lf 7583703087) (lf 1540282755446259734) (lf 1139548161054703804)) (node (node (lf 3556941843) (lf 139652339056726) (lf 3556941843) (lf 3556941843)) (lf 68723570810925) (lf 123710025162959) (lf 3309867)) (node (lf 972878684850667656) (lf 97926681079912863791333380) (lf 909419) (lf 3375461)) (node (lf 94569074278532) (lf 7449747535) (lf 1085498367650955440) (lf 85772107743256))) (node (node (node (lf 40133852274697) (lf 123157382692916) (lf 40133852274697) (lf 40133852274697)) (lf 483379) (lf 136903762043081) (lf 1148555360443547838)) (node (node (lf 702645114753925252) (lf 15435915366) (lf 702645114753925252) (lf 702645114753925252)) (lf 16980091037) (lf 9371950412022486253726) (lf 3522875)) (node (lf 33537050976269) (lf 127007486189767) (lf 110016824868412175078228012) (lf 3244399)) (node (lf 162730271342600) (lf 8781650092566125265038) (lf 2023635) (lf 138548666662936)))) (node (node (node (node (lf 1335431) (lf 10940039198) (lf 1335431) (lf 1335431)) (lf 12685025453) (lf 132505178579145) (lf 136905641238745)) (node (node (lf 113809185431687) (lf 1597547) (lf 113809185431687) (lf 113809185431687)) (lf 4228276263) (lf 794701) (lf 3178761)) (node (lf 118207768879251) (lf 1144019321196232862) (lf 1603340847750594596) (lf 3162443)) (node (lf 53328528793629) (lf 8560226109437932765320) (lf 132507192058031) (lf 3416479))) (node (node (node (lf 11074117765) (lf 12080930868) (lf 11074117765) (lf 11074117765)) (lf 12819243183) (lf 14698602707) (lf 17114833147)) (node (node (lf 1543675923) (lf 131954818023496) (lf 1543675923) (lf 1543675923)) (lf 8254906427) (lf 69825364451415) (lf 3211553)) (node (lf 1261021641035644936) (lf 1614019) (lf 9076870068535266164902) (lf 3539287)) (node (lf 1368227) (lf 7315529805) (lf 1657386792661942320) (lf 9664225296))) (node (node (node (lf 13355835527) (lf 16107044899) (lf 13355835527) (lf 13355835527)) (lf 11216124826914795126800) (lf 122610110881943) (lf 139104597409980)) (node (node (lf 1677893637) (lf 15772418144) (lf 1677893637) (lf 1677893637)) (lf 11658900734476825231388) (lf 123710025097375) (lf 3375413)) (node (lf 10404369013426501156891) (lf 47834058006599) (lf 1958123) (lf 3506533)) (node (lf 319495) (lf 7449862223) (lf 1007667) (lf 98966247473176))) (node (node (node (lf 84122371432583) (lf 15772057652) (lf 84122371432583) (lf 84122371432583)) (lf 12550824083) (lf 123709622395033) (lf 3162371)) (node (node (lf 17044108140563) (lf 138553901154406) (lf 17044108140563) (lf 17044108140563)) (lf 139100905906333) (lf 53332689952801) (lf 3309885)) (node (lf 103364630364300) (lf 127007083520135) (lf 139104127393965) (lf 3408241)) (node (lf 1433773) (lf 62128917192783) (lf 2056371) (lf 10940022812)))) (node (node (node (node (lf 873787397950718084) (lf 109961766567966) (lf 873787397950718084) (lf 873787397950718084)) (lf 11611185293) (lf 132505178579089) (lf 1121531563521933496)) (node (node (lf 96217938911367) (lf 2031683) (lf 96217938911367) (lf 96217938911367)) (lf 170428463464470) (lf 1024077) (lf 3277079)) (node (lf 118208171532435) (lf 12685090993) (lf 1612349146651181126) (lf 3342667)) (node (lf 18143888220177) (lf 1695949) (lf 140203773452495) (lf 3359103))) (node (node (node (lf 1543577607) (lf 13423108168) (lf 1543577607) (lf 1543577607)) (lf 11745419407) (lf 679957) (lf 17114816699)) (node (node (lf 10403094675) (lf 123159664394326) (lf 10403094675) (lf 10403094675)) (lf 12819325083) (lf 52232641437727) (lf 3408169)) (node (lf 119309428007063) (lf 1613893) (lf 136904835915977) (lf 3408225)) (node (lf 3557138469) (lf 14027432133) (lf 132507192107185) (lf 123154966773776))) (node (node (node (lf 7305658333200028598407) (lf 16912449571) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16174686381) (lf 8191327264458147414166) (lf 1720444884832075870)) (node (node (lf 83417800140907063963435012) (lf 139653010145376) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 103916399665309) (lf 140202699612319) (lf 3522869)) (node (lf 120407060603027) (lf 56629748359175) (lf 68727060930661) (lf 3424615)) (node (lf 6912598055) (lf 14966989007) (lf 1666398938913718322) (lf 117657945423896))) (node (node (node (lf 110510650499205) (lf 139650057355316) (lf 110510650499205) (lf 110510650499205)) (lf 33538661720085) (lf 1008925627905540248) (lf 3252619)) (node (node (lf 2080579607) (lf 2031723) (lf 2080579607) (lf 2080579607)) (lf 8523341883) (lf 123709958062288) (lf 3547567)) (node (lf 52231030431771) (lf 8486430125394151096454) (lf 1957999) (lf 3506545)) (node (lf 1532079) (lf 62128917192781) (lf 9224480056518695862450) (lf 109961632350236)))) (node (node (node (node (lf 2483200005) (lf 126454441230366) (lf 2483200005) (lf 2483200005)) (lf 15906218125) (lf 132506252353681) (lf 1121530463204868280)) (node (node (lf 1187857) (lf 17046683715) (lf 1187857) (lf 1187857)) (lf 12416622745) (lf 1826911) (lf 3473689)) (node (lf 1253401) (lf 12752224432) (lf 131407277777095) (lf 3473749)) (node (lf 10625473221738958618640) (lf 1695939) (lf 9372026984762365821102) (lf 3473791))) (node (node (node (lf 4765048839) (lf 15033720928) (lf 4765048839) (lf 4765048839)) (lf 16040452239) (lf 52232641372183) (lf 8389615677)) (node (node (lf 7748434236364146507923) (lf 15772336214) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1548349) (lf 105785658228184424664121374) (lf 3522857)) (node (lf 119309428007049) (lf 4899512325) (lf 136355080093896) (lf 3539297)) (node (lf 6778298373) (lf 1062963875027648652) (lf 132506789224625) (lf 131951059927056))) (node (node (node (lf 4899020807) (lf 12080144436) (lf 4899020807) (lf 4899020807)) (lf 1466419) (lf 9076798001593970114710) (lf 14093884496544365527102)) (node (node (lf 86321931657349) (lf 16107044964) (lf 86321931657349) (lf 86321931657349)) (lf 12685058205) (lf 140202699514015) (lf 3473719)) (node (lf 981886983952629915) (lf 98530627489893313900199942) (lf 68727060930605) (lf 3178861)) (node (lf 3288653861) (lf 16040714439) (lf 2007251) (lf 10201423896))) (node (node (node (lf 900799099506311300) (lf 14362894422) (lf 900799099506311300) (lf 900799099506311300)) (lf 11363464594523139899412) (lf 14967070931) (lf 3350935)) (node (node (lf 5838675991) (lf 17046683755) (lf 5838675991) (lf 5838675991)) (lf 11732696719070832476190) (lf 123709958062288) (lf 3227975)) (node (lf 122608365592731) (lf 12101424440460528091144) (lf 69826572574799) (lf 3506547)) (node (lf 1053944579064430754) (lf 62128917192721) (lf 17114800375) (lf 126454307012636))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ce2487c3530881 0xa32488c69d0f0a 0xba4141c2830bc2 0x196a0e2c0e5038a) (w 0x245617e89138c46 0x7fa48bc4250885 0x196a48cc303060e 0x1e3c3a4491b8b9a)) (q (w 0x111a48ec76f0e93 0x4c434c868b0e4a 0x193c2ed864a923f 0x193e068827a8c97) (w 0xa7c143492184c2 0x136422a492385be 0x1e6439249258c0e 0x111c494c703124f))) (q (q (w 0x146c2e982989257 0x1a1434387590dc2 0x744223872b0e5a 0x1e6436c492d86a6) (w 0xa5c498c699125f 0x344499c261025a 0x24de2568914926b 0xa523c6c78f0f19)) (q (w 0x1b0c0f682fb0396 0x24e600186750cee 0x24ee2f485f30a51 0x196249ec0ff0259) (w 0x17b4331493f8af2 0xad40b149418bce 0x25160b581711287 0x110c4a3c9270d31)))) (q (q (q (w 0xa5a4a4c0670262 0x1e74370865b0b9e 0x1ca439686830d0e 0x133c26283a89297) (w 0x253e2ea8442929b 0x41c4a8c261052d 0x2556303845892a7 0x1e2c4abc7990f2d)) (q (w 0x434088801692b3 0x2576083844492b7 0x41c25c894b0885 0x179c22e495f884a) (w 0x131c1b2845788ae 0x25863c6876e88bb 0x24224b1c0c904f5 0x19124b2c5fb0bfa))) (q (q (w 0xc140ff49678bc6 0x188432f49698602 0x25b6282851692d7 0x25be23984711149) (w 0x25bc469846f1161 0x1f5423687d892e3 0x19224b9c9710fca 0x1e6438d49758c5e)) (q (w 0x14e448349778e4a 0x186430f85ff116a 0x187c2ec861c92f3 0x25ee3c487108c3f) (w 0x25f617085fd12e9 0x175a4bbc9770875 0x18523bdc68b0ef6 0x134427d497f8bf2))))) (q (q (q (q (w 0x260e18681fe9303 0x261626e83090ccd 0x261e3ac87750e55 0x1c724c4c92f0d9d) (w 0xdac22d498b8f1e 0x263e2fc8618931b 0x195a4c8c4cb08b1 0x265622089938b9a)) (q (w 0x191a4cbc7870dd1 0x1e643c549998c5e 0x267629c861e9337 0x267e431847310e5) (w 0x14024d0c6d90529 0x98413e49a38832 0x269e2aa864c934b 0x26a62ff8603118d))) (q (q (w 0x21d24d5c7990ed9 0x1c524d6c5fb0bf2 0x7b41ca86c70e66 0x26c63018618935f) (w 0x21ca4d9c8b11146 0x218a4dac5fd0bf2 0xa1a4dbc8b10bf6 0xf444ca49b984da)) (q (w 0xb8432443cd879a 0xc824cac5fd07a3 0x19fc36449bb8612 0x177c22d46c983da) (w 0x26fe184818a937b 0x19224e0c5d30a21 0x7fa4e1c2ed0bfa 0xedc1c949c58c66)))) (q (q (q (w 0x8340ff43b78722 0x27263c786d0938f 0x226642a8899002d 0x192a4e5c5df0c91) (w 0x1cf436a49cd8ad2 0x10ec13e89cf8e42 0x11a423988c293a3 0x22c423588a293a7)) (q (w 0x1dd438f49d393a6 0x275e21d89d58e9a 0x1cf439049d98a22 0x276e2ff86168e43) (w 0x192a4eec4910fcd 0x84c0ff49df8aaa 0x1d4a4f0c3050602 0x27963a389e38f32))) (q (q (w 0x10ea4f3c6290cb5 0x1b1c0f649e98baa 0x27ae2ff86188d8f 0x1e5a4f6c0d90285) (w 0x26ae32c87979356 0x10ce2198157090d 0x110a4dfc4d1137d 0x3840a449ef9236)) (q (w 0x203c40a801693e3 0x44c08a810f102b 0x21fc4ad881893e7 0xc8a4adc9f31076) (w 0x7dc13849f585ce 0x27de0d782a103b6 0x51a4fcc7850f21 0x256432149fb80f6)))))) (q (q (q (q (q (w 0x27fe130827893fb 0x280611a822d0631 0x280e368878f0d6d 0x37c0a44a0583ca) (w 0x138624084e0940f 0x28260c5818307ba 0x1ca63ce87850e51 0x1e143834a0b8882)) (q (w 0x198a507c739141b 0x1e1436e4a118c5e 0x196c14a86dd8f3a 0x285603487a49427) (w 0x1b0c50bc7830ce9 0xbac0ff4a198006 0x1dc43c286b89437 0xb6616c8a1a8d73))) (q (q (w 0xe540018a170e25 0x286e3c18712942f 0x1c1250ec4a70881 0x121a50fc71d0f1e) (w 0x98414a4a2182aa 0xb6c17781fe9447 0xbbe0de851085b7 0x143233ec67f0cf9)) (q (w 0x121431c467f8ba2 0x114c30d89f70bee 0x6240c580b908a2 0x1cf4396445380aa) (w 0x26e2513c6e1144b 0x6f40f249b981ba 0xea42b781fe9453 0x192c32486310c66)))) (q (q (q (w 0xb9c18f4a2b85b6 0x28ac516c235045a 0x27743f081af1457 0xcc430a847706ce) (w 0x10f429084e90c02 0x2772517c4930f8e 0x28be5178a318bf2 0x17ec519c2a10c2d)) (q (w 0x185c15087ce946b 0x277251bc5210c02 0x1f240c787c705ce 0x284a51cc31f0316) (w 0x188c2568a3b85fa 0x28fe24987c6947b 0xcf4520c1bd0a25 0x290e2e185550fb6))) (q (q (w 0x290c3f183f909e5 0x1b6434587350e8e 0x1f2425682fd052a 0x8d41168a390316) (w 0x6bc13081db046e 0x1f5429280550392 0x1854226845106d6 0x14843008a2f0fae)) (q (w 0x76a517c7e9146e 0x28c45174a37845a 0x28e611a81da945f 0x6bc2ed8a438cca) (w 0x28e43354a4580aa 0x29165228615089a 0x154523c1af03b5 0x290e3178a429493))))) (q (q (q (q (w 0x28bc4ee8055035e 0x1102517c5250c02 0x84c2e04a4b884a 0x11343314a4d8b8e) (w 0x185c30f85db149f 0x11342ed861494a3 0x15d2529c66b0cca 0x7fa2e0c5c1149a)) (q (w 0x289c14c4a4d8c6e 0x3fc130844714ab 0x296639e870a94af 0x1a243514a5b8d7a) (w 0xc8417189688d47 0xffc2794a5d8646 0x298606587f094bf 0x19d633b86750005))) (q (q (w 0x239233bc68b1341 0x22e24d0c8b5067a 0x8b418f4a63837a 0xee42ba4a65846a) (w 0x21da533c5c30b8e 0x54c0c34a69946a 0x229c2ab88ae94d7 0x29be150887694db)) (q (w 0xe02538c0650261 0xcf44344a7380d6 0x1b243b54a7590c6 0x1afe34486be8ed7) (w 0xe0a53bc6890dc5 0x29ee0358a7987f2 0x269253ec15302dd 0x54c0ff49a581a2)))) (q (q (q (w 0x62c0c387f1046e 0x1b5a53fc1af0332 0xcfc45346898d12 0x28040ed46d7868a) (w 0xbec2558a129503 0x1b0438781ed072a 0x286650c81ec9507 0x7b2542c3f906f9)) (q (w 0x174c14a46c38d86 0x2a262e5850c950f 0x7fa389c7130729 0xb5c0ff4a8b85a2) (w 0x1dd43b942d785d2 0x1dce19e837c85d3 0x17e43178a4f0c29 0x202a527c8b51166))) (q (q (w 0x24040d781991456 0x270c2f7828a9457 0x3440da887705da 0x1af409981e70182) (w 0x1c2c34286870d3e 0x28ac03583810e12 0x239440585f9067a 0x7241a68331121a)) (q (w 0x19dc38146858926 0x293c52286848e17 0x148402a81af0c02 0x1a161b8836b0a4a) (w 0x1a6a4fbc9f70bed 0x1c12515c6d10f1e 0x27a413e4a458e92 0x1fda527c6d10e3a))))))) (q (q (q (q (q (q (w 0x1d2435b4a8d8196 0xa1a548c513151f 0x34413e4215842a 0x3dc17e89349527) (w 0x1c263ba8708952b 0x3445304a978d3e 0x2a6605d827094c3 0x10ea54dca970265)) (q (w 0xffc3d94a9d943e 0x2040b84a9f87f2 0x64c53f88109543 0x12b40c5881094ff) (w 0x1a0c39c8a7f09e6 0xfe40358a790e0e 0x1ac54d8a788d07 0xb9c3f54a7f81a2))) (q (q (w 0x6640c98a650316 0x8dc11a868314fe 0xa840ed81ef03f2 0x185430b844d08a2) (w 0x1540d78601069a 0x28bc24886850a42 0x62c40b46838bf2 0x1fda54dc19314ff)) (q (w 0x2a5453f4aa38926 0x76c11b82351536 0x113422882a110c6 0x1540d786150c2e) (w 0x3dc14d4a7f8bf2 0x18043418a7e9537 0x1244342836b0a42 0x180430b4683945e)))) (q (q (q (w 0x24e2552c5f914ff 0x62c4124aa78376 0x2aa2555ca951553 0xa844388aab0326) (w 0xa8454c84869553 0x1540d781db03ee 0xea431885f70c62 0x114455485c30ad2)) (q (w 0x14943008331089a 0x8dc0fc85f906e2 0x6bc0ed822d046a 0x1a143418aa500aa) (w 0x14842918a2f0922 0x121e498813088a3 0x148430084510c29 0x112c30a44518bf2))) (q (q (w 0x148430085f908a2 0x11464c5869a8897 0x19be338866f0005 0x76c0f7822d14cd) (w 0x14942908055035e 0x2a6a338c90511fa 0x114c414868385fa 0x8d4381868b0db2)) (q (w 0x1ac53c81f7046e 0xd3430d844d03b6 0x1540e481af0c02 0x1a1432885230a42) (w 0x19c447e836b1166 0x3ec1048aa6889b 0x24844d282f701e2 0x1b6436882950532))))) (q (q (q (q (w 0x1c0c382868b0d02 0x21d40358a7904c2 0x7241a6844d0542 0x215c47d836b1166) (w 0x113634286711136 0x123c16689971505 0x7042e684270926 0x1c7452789210876)) (q (w 0x1c2c34082f70da2 0x98419e87730e0a 0x11344d688e301a2 0x215c47d81c9069a) (w 0x19c41fc86851136 0x238a0e0c36b1166 0x114e4d6844d837a 0x28bc248844b0381))) (q (q (w 0x202416f8a808383 0x2022225c1af0332 0x32c143852385be 0xa84225812d0182) (w 0x1a64370829904be 0x1c94396868b0d0e 0x7241a680ff088a 0x2314517842500aa)) (q (w 0x249c367444b8382 0x3fc4d284450ce3 0x1dd435d4681884a 0x1a0235dc69f0d0b) (w 0x251c2224681869a 0x1b4621280ff127a 0x704462844d0d01 0x112e517844b10ea)))) (q (q (q (w 0x984385ca550889 0x112c4d6899781fe 0x7241a688c5084a 0x2932225c1c1145e) (w 0x6a45494a4d8aa6 0x12442254a4f834a 0x29e607d81308897 0x199234ec7850d39)) (q (w 0x6bc51b4a818c5e 0x2a0e2128a1c946f 0xa6c1798a8114dd 0x111439686870dc2) (w 0x1a1e21280ff132e 0x6bc3438a43118d 0x1a1e2fc86170392 0x28b4521c4930fe1))) (q (q (w 0x29be0e484a714ae 0x29bc2498a2d0ff1 0x185c0d782a103b6 0x70422586870bf2) (w 0x148402a8601069a 0x9f20e0ca2f0a4a 0x98414c444b9456 0x28be2ea84448d0f)) (q (w 0x4ca537c2df050d 0x6f40f34aa5819a 0x1a2c36c8298954f 0x29a554c0f70d17) (w 0x2a5c0984aab810a 0x29cc52d8aa6955b 0xa9430b4aaf80d6 0x70429086011563)))))) (q (q (q (q (q (w 0x1ad255ac9ad1567 0x2ae636c8ab78f32 0x20a24afc2fd12bd 0x28244144abb820e) (w 0x199438580ed020e 0x7240ed8237046a 0x98402a834d035e 0x13a42928601118a)) (q (w 0x23142128ab50bb6 0x187a11bcab30bf2 0x8dc2358a09854a 0xe0a0e0c1c10a42) (w 0x11cc1ba423780b2 0xaec15c85f69567 0x28f61308a3c956b 0x2af62af82c70c85))) (q (q (w 0x25ee1ca897b0e61 0x2afe14e8a270889 0x702545c2dd1515 0x1e5c2d541c18922) (w 0x16041238ac18cae 0xf7455986149587 0x294c332866b0bb6 0x11c45044ab38662)) (q (w 0x2aca563c8d7158b 0x1540d78ac71472 0x295c15088669473 0xdd423687d9116e) (w 0x176c24f83dd0c2a 0x8d452986650cd6 0xd340d781c903b6 0x148430080550662)))) (q (q (q (w 0x219a529c1c10a4a 0x11b44b988b714ae 0x127c1ee837506f2 0x29442ed85fb0cc6) (w 0x72452986170c3a 0x154198834d0c02 0x18760e085250a42 0x17ec212899710ed)) (q (w 0xdac23688c70c2a 0x2aba528c34d0c02 0x22d41a688e5067a 0x1fa446b8a6914a2) (w 0x70451c861d0392 0x148630085210a4a 0x792292c4cb09f1 0x137422c461d8d7e))) (q (q (w 0x29463cc87469473 0x174c28746d98db2 0x9f252bc27d14a7 0x143c28985d30872) (w 0x155c0de86cf0e8e 0xbf40838abe94d3 0x171c1dc85c2955f 0xdc41b384769567)) (q (w 0x2b2e03581e89593 0x197a4d5c9ab0b55 0x145a566c5170b96 0x2a2a567c4450ba2) (w 0x2b46190831d04a2 0xc7419182551231 0x26c256ac2df15a7 0x83414249b188c6))))) (q (q (q (q (w 0x84c32385ef15af 0x2b6e2bc865695b3 0x195c56ec7970b5d 0x2b863c2879c95bf) (w 0x2b8e30085330c2d 0x972572c08502e1 0xc8418e8233041e 0x2ba62fd89b095cf)) (q (w 0x144c32189f90e95 0x2bae263845493f3 0x2bb621784c108a9 0x1eca577cab70e49) (w 0x2a2a578c06b00ca 0x7fa579c2e111fa 0x199a57ac2d305c6 0xff43d64af789a2))) (q (q (w 0x190c4cd875295f3 0x266e28285570a32 0x2bee28e89870889 0x7c413581c70509) (w 0xe0c54b812a95fb 0x2bfe3c78754952f 0xa0a580c0cb100d 0xf7c2cf4b03836a)) (q (w 0x2c1e5228380960b 0x2c262c18585135d 0xe02585c5d10a35 0x14dc30d4b0d9252) (w 0x2c463c28770961f 0x26ba589c7570b56 0x157c17b82fb095e 0x196432b83c5075e)))) (q (q (q (w 0x1db43ce85af0b56 0x1d4c3ab87990f0a 0x15e431181d10a3a 0x2c5e3b685ae962b) (w 0x51a589cb130a31 0x15e44cd4b19808e 0x155c589499b8c46 0x245258dc5050af2)) (q (w 0x173c14e4b1d8972 0x1dd43ce86df0cbe 0x2c7e3ab87590f0a 0x146a590c2530641) (w 0x1cb42e9873d0eb6 0xa72396c445157e 0x146437b85d30dc6 0x12e458e8b1f0f46))) (q (q (w 0x1402371c2fd020e 0x2c7c28c4abf881a 0x1d2e3c2874a963f 0x2c8e456853911e9) (w 0x1d5a592c9d50a19 0x188c56f4ae195c2 0x2c9e395844095bf 0x2184437894d1021)) (q (w 0xc8c12b8968929b 0x1dd43ac4b29863a 0x1c7657f871c8eb3 0xde42128a750875) (w 0x2cae0e8851a95ff 0x2cb620384c709fd 0x1d4a597c4c109f5 0x1e45034753956e)))))))) (q (q (q (q (q (q (q (w 0x2ade2ab8642940f 0x110a598c34d0a61 0x109408383851252 0x2cd617989129667) (w 0x27e619e855713f1 0x231448684b91051 0x1e5e3cb85b0966f 0x5123a6c7750e99)) (q (w 0x187a3bac147004e 0x2c443834b398a66 0xff41c285b10e0f 0x8b41904b1180d2) (w 0xb745458969045b 0xc8c12a89689677 0x2441204b3d863a 0x2a2c59d896904a2))) (q (q (w 0xc8a59dcb3d05ba 0xc1c48c8a8b04aa 0x17bc1434b3f95a2 0x3045a1c6491683) (w 0x269c2894b458876 0xa3414381b50bde 0x2d1e19b83be934f 0x245a5a4c1530579)) (q (w 0xa41414b4b8e52 0x3045814b4d804e 0x2d3e0a9816c9607 0x76e11a805103b5) (w 0x11142888a510e49 0x1c962828353067a 0x2c724e3c22f138d 0x294608384b91696)))) (q (q (q (w 0x14b25a5c49b100d 0x9ac4e34b518092 0xa361918287051a 0x2b7a5a9c49f0315) (w 0x17ac3324b558af2 0xa125abc6050a62 0xe125acc5dd0be6 0xee42804b5b87fa)) (q (w 0x19f633e800296bb 0xc725afc0690709 0x2d8e15f8b6185e6 0x1cb2371c5790dc5) (w 0x234054472d86a6 0x2d9e282851896cb 0x255210ac2150511 0x1408e4b698992))) (q (q (w 0x178c3244b6b800e 0x2dbe2fd861916db 0x198a5b8c02f02e1 0x141428d4b7389ea) (w 0x18843264b7586a6 0x12e456f4b778aaa 0x1e9412687e296f3 0x2df6526866496f7)) (q (w 0x2dfe3e1824d1209 0x136023804d0145 0x2e06457824d0f65 0x2e0e46f824d0f71) (w 0x10ea5c2c9690641 0x1e143ab4b8786f6 0x1e161198a4c8eaf 0x7fa5c4c49f09f5))))) (q (q (q (q (w 0xbc25c5c2e505aa 0xe0a178c1ef03ee 0x188c4fc4b8d9252 0x1ab637b86ac93f3) (w 0x19624fec9fd1225 0x11b44ce4b8f8c46 0x199c2c98a4c9723 0x286c37d4b938cd6)) (q (w 0x2e4a37dc347072a 0x95c19149839306 0x15343234a1b85ba 0xc74143828d0bde) (w 0x178c335428d85c2 0x41c40f46698cd2 0x201424d89048cd7 0x22cc19e88e2972b))) (q (q (w 0xbc10b81c6972f 0x17641838666842f 0x6bc0ed4b998bb6 0x85e0d6821683b7) (w 0x9c20eec1af03b9 0x154c31c42718362 0x16762a7859c8c73 0x14221bbc33106ed)) (q (w 0xcc41ba4509866a 0x10d6199843486eb 0xd221a5c32f0695 0x118422e432f865e) (w 0x11762a7859e8693 0x15c22b9c54d0ae5 0x15342ba45718a9a 0x71e0d681c68aeb)))) (q (q (q (w 0x2a62229c5f908a5 0x6b44e3459f8572 0x2a662a78b04938f 0x159a491c0e11245) (w 0x15142b245678a8a 0xd1e19383468acb 0xd8a1afc32906bd 0xca41b043638652)) (q (w 0x16262a3858886c3 0x141a2c3c5470b0d 0xa7c4f845078a92 0x2b661758ad893e3) (w 0xf320fdc1fb15f9 0x93458843cd896a 0x2c162a38b0895fb 0x269a584c5fd1689))) (q (q (w 0x69449c49a78bfa 0x19ee33d80029273 0xa339c6730005 0x1a3402040038cf2) (w 0x2ce34980b28083 0x7b233cc6c103d9 0x1b9415841ed8d8a 0xac637382b08d1b)) (q (w 0xe52349c70f0729 0x1c541ca46c18e22 0xe5638b83948d8b 0x141a1e9c71907a5) (w 0x1d1428346e58e82 0x141e3a185068dcf 0x175a387c77d0bad 0x1dfc2eb47118f02)))))) (q (q (q (q (q (w 0x2ce3cc80b28baf 0xf4a346c7990d19 0x1e3c38743d38f32 0x1a4639e86908e1f) (w 0x1aaa350c73d0d41 0x1cf402046ab8e7a 0xac637b82b08083 0x1a4a33cc7870cf1)) (q (w 0x1e2433946938f0e 0x1b063c486c08ce7 0x1b9237bc7830dfd 0x1da400146e58f06) (w 0x7b63b481ec8007 0x19ea354c7330d51 0x1ccc362467b8e66 0x1ace37a86b28d8b))) (q (q (w 0x5a37ac891002d 0xccc00b439f873e 0x1bfe44780168667 0x5a192c325002d) (w 0xcd400b43318662 0xe661cc8016866b 0x5a1d2c3a5002d 0x21ec00b4715910e)) (q (w 0x1c6644e80168e2f 0x5a399c8a1002d 0x21fc00b473d912a 0x1d0e44580168e83) (w 0x5a3a2c7d3002d 0x218400b47699106 0x1dfe3d880168efb 0xea200bc7f5002d)))) (q (q (q (w 0x20cc1d44015802a 0x2e00583a88f03 0x1e02008c0110751 0x213437a43a9909a) (w 0x14260d985088deb 0x1bfa2cfc1b10b3d 0x20c419246ff9096 0xcd60d98334864b)) (q (w 0x141a373c1ab0dcd 0x6ac37245078356 0x1c5642187148dcb 0x1c6238bc8370e2d) (w 0x2174399471990b2 0x1cf6428873c8e67 0x1d0a3a0c83b0e81 0x1f343a24743908e))) (q (q (w 0x1da641f87688e8b 0x1dfa3bec82f0ef9 0x1fbc00b477f8f56 0x1e062fe8ad8802f) (w 0x9e23c1c1bd14ad 0x28623c3c1bd1382 0x71a3c4c26504c6 0xa614482150052)) (q (w 0x1e1e4e487490f0d 0x2c00880151131 0x1d24287478f91f2 0x22cc03481ea8f33) (w 0x9e23d5c5f908a6 0x1e44344874b14a6 0x6f42ab86430f2a 0x1f4e53b82968f63))))) (q (q (q (q (w 0x133400847f58f46 0x87432448338986 0xecc4d748618ae6 0x143c2888545040e) (w 0x10b41aa867490f7 0x21aa43fc443088e 0x1912441c8710af2 0x252c48b486190c2)) (q (w 0x1ae635c85b0910f 0x19a43c2c20f0f09 0xc24190831d0cce 0x143a445c60709ba) (w 0x9e42e586d30e9a 0x223e2ab81bd0f62 0x223a448c3070641 0x2aa3d8c7b10b9e))) (q (q (w 0x97c14b488f843e 0x22760188284912b 0x7fc450c1fb04d6 0xc8c18e8781045e) (w 0x85c0b849c1851a 0x285a56cc28314af 0xe1250bc429084e 0x22cc0358b1187f2)) (q (w 0x277c2d84b45972e 0x262c4f4827a9737 0x84c4e249e99392 0x28624e2c64b0c92) (w 0x199a0e6c1cd03a6 0x17f44e04b9d8c5e 0x8640e34b9f85c2 0x17bc14282870062)))) (q (q (q (w 0xa1a018c64b0c92 0x7fa10cc26b1142 0x19d2450c25504a2 0x74428c4ba181e2) (w 0x15025d1c5050af2 0x1b1a5d2c53106d6 0xa4c17b81e50372 0x128c4f34ba785f6)) (q (w 0xfbc1fb839493cf 0x2c6058814c87df 0x19325d4c6290cad 0x21c14585730bde) (w 0x17f40b88217010a 0x2eae2ac85a8842f 0xa6a5d6c5ed08b5 0x2ea25d7c12f03c6))) (q (q (w 0x2ea62d283ef0946 0xfbc32c862b0d91 0x2d9a5d8c9e70b4a 0x9ac5a44bb383a2) (w 0x2ed618f88a10c66 0x2ede098829303d1 0x2ee62bb849f0cc5 0x143c2818ba50a51)) (q (w 0x28625d2c1c903be 0x168c5d24bbb84ce 0x2e9630485a10aee 0x2ef62d7865509e5) (w 0x2efe0d381a503c9 0xaf25e0c4890729 0x7fc0a8826d0c62 0x24c04888990f1e))))))) (q (q (q (q (q (q (w 0x2040438085011a 0x23e442a80ab0152 0x13542178a209787 0x10443c74bc58c62) (w 0x2f0c4588405880a 0x1de25e3c05900d6 0x45c05f4bc98d46 0x3740a8826d0862)) (q (w 0x1dc03888989797 0xfa41fc8bc31162 0x23e445087c09787 0x1a8c5db4bcd90aa) (w 0x124c3fe4bb78d7e 0x2f0e5e58bc2979f 0x16c078867b174d 0x1a8c5db812d00c6))) (q (q (w 0x2f0c2498806974f 0x2f0e17e882705e6 0x2ef639f87791779 0x2e9a5e3cbc5178d) (w 0x2edc5e386bf1602 0x214c1798bc3177a 0xbf4413889711ee 0xffc5db8bbc9603)) (q (w 0x22541454ba780ca 0x159a44ac0c10242 0x5323b1c6c50ec6 0xb3c31582b10912) (w 0xc37786c70d4e 0x4bc07882910cf6 0x6fc0e781cb112a 0x7ac0f481b50372)))) (q (q (q (w 0x6642fe863b04e6 0x5363518a770326 0x9a40e582011431 0xa5c14d896904ce) (w 0x18c02d8125178e 0x23e447b885310aa 0x19f2092c14d112e 0x4c406780c501f6)) (q (w 0x314096414d8266 0x16c33e429181e2 0xa440a682b180c6 0x123c2558394829b) (w 0x534148c3ef09e6 0x15642bf8394859f 0x1cec17485b10b5e 0x1a9e0a682cf07de))) (q (q (w 0x19f413380f1052d 0x6e40e781cb0d92 0x1bbe0f581e9037e 0x3c439dc269052d) (w 0x225415886ee912b 0x24bc39c82910d0a 0x1a9c34c869f0d3a 0x13745ce42b18912)) (q (w 0x181c5ce469d8c0e 0x314077812c8d4f 0x29dc35f812481df 0x201c44b88f710a6) (w 0x1f040c988270332 0x1de45cd4125833a 0x25a412a812509e2 0x64c4138bb505e6))))) (q (q (q (q (w 0x6743e08199100e 0x2712092c85511f2 0x2e9c3e08b0104a2 0x49447c88550bfa) (w 0x214c09282b111c2 0x496470889711ee 0xac618f8309104d 0x134c3c746ef8326)) (q (w 0x2e6e4ba890a9603 0x4962fe88c3024a 0x221421d8b030a21 0x2c0e1958327065a) (w 0xa425d3c6330c91 0xc2435342918912 0x8340e34bb589ba 0x24961b28924976f))) (q (q (w 0x2ef626d84d50f1d 0x195a092c2e10249 0xe542bf85a916ee 0x1b24247848909da) (w 0xa52278c4f105ee 0x123c4d74b778b9e 0x197432d857f0c56 0x13c42768bc393ce)) (q (w 0x13c612582470bfa 0x1ac5e3c33d0709 0x2f4e0e7829897a3 0xa5c06781cf1775) (w 0x2ebe44a8baf0536 0x240400580110e65 0x20403b80aa9777 0x2d960388b6480ef)))) (q (q (q (w 0xc7a5eac243063d 0x15e428b4bd78612 0x85e072821697b3 0x4c25edc0850145) (w 0x210207ac05b01ea 0x2f760d281ab0a1e 0x4c25d0c0fb1741 0xbdc3644bdf80d6)) (q (w 0xa5a5d4cba91762 0x10140544bb181ee 0x85c44c8071011a 0x13c4377890a842f) (w 0x1c0c50689570ee2 0x85c45883f917a2 0x201c4138bc51796 0x90c2d081990326))) (q (q (w 0x238444b88f710a6 0x1016170824d0f82 0x2e8c32c8ba511d9 0x24bc4f18957052a) (w 0x18ac13382f70e92 0xb3c364869b0d32 0x92c12384890522 0x238444b88f710a6)) (q (w 0x2f145e582168523 0x3dc17e8bae842f 0x124c10b8806859f 0x2f4445882cf104e) (w 0x1a8c4ab8a0d1752 0x1cfc39a873914ee 0x91c12185a10522 0x225c47b88530496)))))) (q (q (q (q (q (w 0xb8412687c111c2 0xb842fe8b9b080a 0x196c4ab8698842f 0xb3e35681788523) (w 0x49609282171185 0x226c10bc5570a19 0x13c624888e2880b 0xc9c19684051109)) (q (w 0x1bbe3118ab6880b 0xb2a39cc4911011 0x124442b42cb8dd2 0x1ce624987388ee3) (w 0xaa417f81ed0de5 0x2e96179831e8de7 0x22625d4c4911189 0x22625d7c07716ca))) (q (q (w 0x242208bc1170232 0x4960928be18922 0x15920a6c14d0729 0xebc349c6930ebe) (w 0x1a4a1d7c545040e 0x19e436546938a8a 0x8428946cb849e 0x2f9617b829497c7)) (q (w 0x2f922b2c2070ac9 0xc9c5394be584ce 0x15242874be78652 0x2fae112829497d3) (w 0x2fb60d381a503cd 0x2d9a5f7c03d0a35 0x4ca111c2270446 0x148a113c063019e)))) (q (q (q (w 0xec5f7452385c2 0x2fc62c585c697df 0x79a5f9c5050a19 0x6fc5f14bf580d6) (w 0x2fde2b5896897c7 0x2fe614585ef0c91 0x195a5fdc5fd05c2 0x23fa5fec54b0a8e)) (q (w 0x14325ffc8fb12fa 0x123c1ca4c01876a 0x17f45fc4c038912 0x215c4be885a97f3) (w 0x301e2aa8644980b 0x2fa2604c06b0705 0x8143214be98a8a 0x2a243214c0b8ac6))) (q (q (w 0x30361f583829513 0x79a53cc05b14f1 0x4438a401f803e 0x7aa607c00b002a) (w 0xa62608c1bf00c6 0x1aec0f54c1383c2 0x21645794c158266 0x162c2974af385c2)) (q (w 0x295c5fd4c178c0e 0x2fee0da851294af 0x306645989751169 0xa5a2c3c7670b0d) (w 0x96c48347678552 0x15242864c1b8f8a 0x18ac32c4c1d8a8a 0x308607b8298983f))))) (q (q (q (q (w 0x17f4175856b1331 0x308e10c81fe85d7 0x102c2c6837107cd 0xcc2205c4db0126) (w 0x95c18f4c25802a 0x882613c3091726 0x1722110c0850ad6 0x1d025fbc31f17ee)) (q (w 0x22fc00a800b0022 0x25604a80a89853 0x283e2798a0f0709 0x162c22f85f10a4d) (w 0x19b2615c53506d6 0x30ac29381db0bd6 0xdac304858b182e 0x19b616c8c2283b7))) (q (q (w 0xe1460bc0f71559 0x30ae48c8b929847 0xe12616c75303d1 0x2df2617c69f0e12) (w 0x2df612b82531232 0x24244b282e112e9 0x79a618c90b0922 0x14140e88511151e)) (q (w 0x30d6129831e9867 0x15ac319896903fe 0x23e442a864b0c92 0x30c42568827186f) (w 0x124448482e112ca 0x4c261cc1251206 0x209c17e80f70522 0x1ac3248621186e)))) (q (q (q (w 0x30de0e881e68523 0x25941708c390521 0x22c461884911212 0x76a148c1251206) (w 0x223c2e241db8a6a 0x1b7c3ac8bb30aee 0x121e243829a9863 0x2641b2840307cd)) (q (w 0x18c40ff878f0b2a 0x19242b4856b0c66 0xf9e47c88550c96 0x165614d86551765) (w 0xf9a61cc25b063d 0x1244484896505c2 0x96c20e8bf687cf 0x2ecc1e5851a97ef))) (q (q (w 0x286261dc1d10a0a 0xa6c133826905f2 0x30c461ec0f71842 0x16c03287c1083a) (w 0x23dc429805900c6 0x74412b8201112e 0x240c42a88f91856 0x199c2ed828a9863)) (q (w 0x97c17980c1036a 0x308414d812903ce 0x3dc53b86a30d7e 0x19a417984868253) (w 0x4a43ae8bb30aee 0x30ac16e80f71862 0x74442a88f90c0e 0xac448181db11da))))))))) (q (q (q (q (q (q (q (q (w 0x215461582dd04ae 0x4a6481860711f2 0x76e29a858b1565 0x6e40f282070a1d) (w 0x29dc35f8749187a 0x2422158c75d0eaa 0x1bf42b486c10916 0x30ec2bb835f0b8a)) (q (w 0x214c1588bb30a36 0x14141d5889711ee 0x76c47682b183a2 0x16c03287c104b6) (w 0xd7e207837900c6 0x76e2c58b7d03b5 0xac4045835b0081 0x7a40f38243037e))) (q (q (w 0x30ec3ae875b0d7e 0x1daa020c1d101ee 0x99c17c85890372 0x308414d8bb303ce) (w 0x1a7c49789e30d0a 0x1040e880f70d32 0xd7c0ed88ed0262 0x209c3c780f7081e)) (q (w 0x4a426984dd09b2 0x214c42a890b0c0e 0x230c47088f911ee 0xa441bc81251206) (w 0x22e2bb86568083 0x18c40ff80950f1d 0x19242b585690c66 0x96c47c88550c96)))) (q (q (q (w 0x1244484896505c2 0x1943e0841d00b2 0x25614881251206 0x4a609889310d05) (w 0x14b4293823903fd 0x19242b585eb0c66 0x14d41b582b18c96 0xb8447c88550c12)) (q (w 0x4a607b812886b7 0x74409483e7104d 0x24244b2835b11da 0x25448188c30922) (w 0xd6e0208291024a 0xd7e201840f0f1d 0x24244b282e10561 0x182429a836b0922))) (q (q (w 0x27321f3c8f910aa 0x2ef4248890905c2 0x23b40e88129104e 0xa441ad809507ce) (w 0x10446181251206 0x2f144e6878e8083 0xb7c20584911212 0xc7c1108968812b)) (q (w 0x30cc0da84911212 0x23e442a809511da 0x22c419e825b05be 0x256458806b11c2) (w 0x96c04a841d175d 0x201c41387c11796 0x1040cc8193033a 0x10609288c31206))))) (q (q (q (q (w 0x25622a80530235 0x3d407782270ce9 0x198c2f5852881df 0x149a07ac5330b16) (w 0x162c0e086630bd6 0x1d7207ac53301ea 0x128c362412594ee 0x128c38942218956)) (q (w 0x19dc35a42918956 0x2fb4547851086b7 0x2eea1f3c1a50356 0x146a245c901002a) (w 0x162628281d1185a 0x7a433bc6bb0261 0x1dae2ab85b08dfb 0x2a2a498c4911165))) (q (q (w 0x2cf459d8ad1047a 0x12445cf88b292cb 0x2cee15088ad106e 0x2eee12b825303fd) (w 0x2f2e2a986631201 0x2fb60d881ad0509 0xc8a618c4911051 0x153c5e54c3d9776)) (q (w 0x191c24888fc9797 0x30f42a9854d187f 0x148a61ec21917da 0x310e2498c418922) (w 0x1042fd82a1187a 0x2aa65548698987b 0x2462622c49111dd 0x166433442eb85d6)))) (q (q (q (w 0x311e16e8a8b1232 0x22d462384911831 0x185c5e5853d106e 0x30662fd82a10c06) (w 0x16642f78ad703fd 0x311c33486670636 0x241460b8b4495af 0x305e248897d1052)) (q (w 0x305a624c34d08bd 0x8645f68ad70612 0x14f45e58c1900d6 0x30f415085fb0c2e) (w 0xa2256bc0410c06 0x6c400481ad01ce 0x2b5c16f8c470026 0x185c29e8bcb023e))) (q (q (w 0x10430185fb0542 0x269c4864ad7987a 0x1d2409984910182 0x1c3438282df0d46) (w 0xfe424983851016 0x2b5c48388e51342 0x1041508c1900d6 0x24442794ad7987a)) (q (w 0x1a8c0a64c178266 0x2d14507870d0956 0x23ec44d890507f2 0xf9c2448491091e) (w 0x24c4278806b067a 0x17ec56b8c430062 0x53661e80410542 0x2412498c33d141d)))))) (q (q (q (q (q (w 0xfe44984a0f8922 0xc2498c4f1141e 0x1ac4988ad785c2 0x30f40a6849f1676) (w 0x53602085fb0542 0x1eca498c2df0505 0x20dc456881712ca 0x1fac56a87a69677)) (q (w 0x2b56411880f1056 0xb7c5a2c25b0645 0x1ef260cc7eb0f4e 0x2fb41918b2904b6) (w 0x64c0cc8c191882 0x24044b24c19833a 0x2fb2445c88b0f8a 0x2b52620c7ef05be))) (q (q (w 0x2e7c618488b9116 0x1efa56ac1931046 0x2f0a618c8f512ca 0x2c0c27681cb0372) (w 0x255c56581eb183a 0x1c0c35f898b0e92 0x2f441f3870d0e0a 0x2c0e1fc806b067a)) (q (w 0x2f0e46e89650f71 0xc7412182f31605 0x2f0c24885230646 0x31044458ad51862) (w 0x6741508b3b1832 0x17ec0a681990326 0xdb4612414d8082 0x4439e436d86ca)))) (q (q (q (w 0x1152445c8f5002a 0xe4256ac36509b6 0x291a581c3b70696 0x2cee29685270472) (w 0xe2a284c5510a11 0xe2a015c3930056 0x12444864c198696 0x227644e8286983b)) (q (w 0x2844612c23d0b39 0x2544aa4c318d4e 0x310e092829a812b 0x143c5b381df0b55) (w 0x10c41994c4785d2 0x31361a5838c9897 0x1862627c6230cad 0x314e2fd8c518542))) (q (q (w 0x1040a684670c06 0x17062c885c0829b 0x185262ac08702e1 0x3dc40c4c578bfe) (w 0x186429c847698b3 0x31761ec845c98b7 0x23121b1c70106c5 0x534150849115ae)) (q (w 0x1152020c0410bf6 0x76414c4ad7869a 0x1b0c33d8ba118bf 0xf0c28b4c618d8e) (w 0xdf443c43c7878e 0x14a2631c329064e 0x17fc32885270a42 0x147c1ef83768a43))))) (q (q (q (q (w 0x319e05c816298cb 0x31a6301846b0c31 0x31ae0ce83fb09e5 0x133c636c40109fd) (w 0x31c6387879a98df 0x2b062bc86231581 0x31ce2ff859d0cc9 0x26ae2ab86231355)) (q (w 0x31d603c80e30291 0x1fa146c5fd0519 0x2df263bc0eb001a 0xdda63cc6050b16) (w 0x2c03f4c7b8092 0x31f620f84130022 0x26625a8c04716a1 0x164c5c5831b0b6e))) (q (q (w 0x27843234c7f9502 0x278652e82e7063a 0x198c1ef851f0b39 0x177c2ed84551732) (w 0x2e661ff85b08a3f 0x116a640c0730665 0xf741bb4c83870e 0x180c218845b08b2)) (q (w 0x321e0888146990b 0x32262bd83510a2d 0xc72645c5790cb9 0x522646ca1b1232) (w 0x145a647c145008a 0x2ee61a9890f1772 0xd1e33786f9068d 0x8561448215038d)))) (q (q (q (w 0x243a37cc62b0cb5 0xc2418e4b0b9616 0x149c0e085289923 0x325618686669927) (w 0x2972175c2eb18fd 0x195a64bc2d31142 0xf341e94c998afe 0x255c493857f069e)) (q (w 0xf4e23b861e879b 0xc8a64dc9870a2d 0x141410b4c9d9142 0x327e4c3851a842f) (w 0x2bd259ecc971679 0xc2418e86690466 0x17fc5ce4c9794ba 0x2c3e2338b0e9943))) (q (q (w 0xc62651c33d13b1 0x19c5ad4ca59142 0x249c4f18ace994f 0x32a63818382959f) (w 0x10ea655cae10cb1 0x19fc21d4b25964a 0x32be282850e995b 0x32c6230841909fd)) (q (w 0x32ce0d381a90529 0x271a65ac0ff0889 0x32de191831d056e 0x220265cc6231135) (w 0x11642318cbb8926 0x121421980b90fe6 0x10ce30184810906 0x1c7c5f3c70917cd))))))) (q (q (q (q (q (q (w 0x21e4068843b197b 0x32fe193832b08ce 0x664660c4fb1101 0x10ec39186a3025a) (w 0x1fcc06483270656 0x1164076811b02aa 0xa943e88433197e 0x10ce30184810906)) (q (w 0x10cc65fc2a110bd 0x1a7c3848a728867 0x204c07b81930262 0x2204193832902aa) (w 0x119c43c806b08c6 0x1fca661c46b0fa2 0x22046618cc58926 0x124c6604cc388c6))) (q (q (w 0x47c08d81550fe6 0x180c24084590172 0x120427d4cc78906 0x1ab417e81789993) (w 0x1ab649b84ad0f46 0x198c28f853918c9 0x147e30189eb0c3e 0x98403a89f110bd)) (q (w 0x63c38787af0fe6 0x188c356879b032a 0x226c28f889f126e 0x204c6648881131e) (w 0xc9466387d10226 0x116422a80ed0172 0x52c196832b1986 0x180c2408483090a)))) (q (q (q (w 0x248442f418f8866 0x19241508433857e 0x204a28fc5f9131e 0x64c0cc87f302aa) (w 0x32d45f3872a8d5b 0x27c6194832b126f 0x21e25f3c0d10875 0x13ea632c87d13e2)) (q (w 0x331e2408cc388da 0x332e25c894b0891 0x17e432489c30865 0x1244249889b0fe6) (w 0x220465a872f0d12 0xcac1948c65198e 0x2182219c87d090a 0x17e423986150a72))) (q (q (w 0x14cc595888898cb 0xca41be83f91126 0x1d64384832d064e 0x1cac1528617198f) (w 0x121463288790bf2 0x32544094c658736 0x111450e8107113e 0xad40ff8c65192b)) (q (w 0x17e43228649043a 0xcac44688310652 0x3252632c481090a 0x226a64ac32b0652) (w 0x21f46328ccd8922 0x333e0c784330fa2 0x10cc3e884711102 0x333c6604433831e))))) (q (q (q (q (w 0x32d2219c4810866 0x10ea667c32b0652 0x3346193832b0196 0x217c15080e514dd) (w 0x204c19282fd12a6 0x33443f9815502ae 0x1cbc3938a771316 0x11c427d4157999e)) (q (w 0x19241738cc494df 0x29bc44084911136 0x17fc44f81570fa2 0x21f421985d90bd2) (w 0x55e2408485031e 0x225a0c7c9cf04f5 0xca4542415782ae 0x107c27e4433864e))) (q (q (w 0xcac194895c950b 0x18142c5866292bb 0xb3e167872e998b 0x2c044c0891289) (w 0x2516446832502ba 0x332a636c4c718d9 0x332e083832b0652 0xcac19482cf0891)) (q (w 0x33462668668859f 0x334e00a800b0649 0x6f44424cd5880e 0xad416f816099af) (w 0x336e304845a99b3 0x3376196832705dd 0x192a66fc49f09f9 0x18244c64ce185ce)))) (q (q (q (w 0xcb41948b2a931b 0x33562098cd49657 0x220265bccb70505 0x13443344ce38922) (w 0x164426f866899cb 0x30660158c1899cf 0xb3a3e9c7d30e5d 0x2222167c1070952)) (q (w 0x18743a84ce98a6e 0xcac310877a8c3b 0x940a14ceb865a 0x167a676c0df02e2) (w 0x33be2fc85ef07a2 0x2712678c2a11139 0x58c52e831d045e 0x223441886490c66))) (q (q (w 0x10ea679c2e70bf2 0xcac0688ceb0e36 0x2a4a67ac261064e 0x10ec391868919ae) (w 0x33cc15287d101a2 0x33bc678885f04c2 0x55c193832b05ce 0x335e44b83250bf2)) (q (w 0x1d42677c40909fd 0x33de13e8cf38d12 0x58415a82bb0c91 0x225c2fc815719ae) (w 0x11641ee845a99af 0x33ee238814499f3 0xca42224cfd854a 0x17e43244cff8656)))))) (q (q (q (q (q (w 0x340e15182869a03 0x34163bd86cf04f5 0x1f42683c2a1050d 0x124c4408cfd19ea) (w 0x34262fc8d0710be 0x1fca4c8c4631321 0x2dc05d80b91a12 0x342e1308bb09a13)) (q (w 0x1b6a686c2a518d1 0x1f446858d0f8e1e 0x17e4196832b1a1a 0x1c3c3934d1184c2) (w 0x21f408384b90892 0x54440982fd1a22 0x341c42f82611a12 0x3404310862f113e))) (q (q (w 0x17e4196832b0652 0x1fa05dc0bb016e 0xc840a084731142 0xa940af8969028a) (w 0x223441882e705ca 0x180430a4d09856a 0x3422689c5371a23 0x2ec05c80b7000e)) (q (w 0x333c4f487269a13 0x32ea68ac0c9064e 0x345443e86031322 0xb843f9815f10be) (w 0xad468487d105ce 0x2f405c80bb057e 0x2ee44b815719ae 0x22220afc2610ef5)))) (q (q (q (w 0x17ec67849919656 0x1c3c130885e9977 0x33c6184816299af 0x342605d8ce31135) (w 0x260e44688311305 0x11ac68ac2a50289 0x340e2fd8d029a2f 0x199a66ac88d19a9)) (q (w 0x318a68cc2bb056e 0x25141f48015081a 0x1c2421d80c10a02 0x2574393872b1316) (w 0x1334264881310fa 0xcac4468a6f09a2 0x33f24a2c471064e 0x33b268dc0b70172))) (q (q (w 0x1c3c36d829701da 0xad4681885f04c2 0xc940b180df0572 0x11c4196832b1a36) (w 0x347640982fd0c46 0x57668e8d1b02b9 0xa9405b87750649 0x11c40ae817b19fa)) (q (w 0x226c4a2889f14de 0x2516570851682bb 0x101442f815f0e8d 0xcb419585fb02bf) (w 0x15e44a28ada9a37 0x2516311832d0652 0x2ec44b815702b9 0x2964539415d9a12))))) (q (q (q (q (w 0x21e45958d1d8eb6 0xc9c19485391a3f 0x348e130870e9a43 0xcac3aa82a119ad) (w 0x335e5958623065a 0x349639587591655 0x187c231887d0882 0xcac1948d2119ae)) (q (w 0x49c5ef4d21893e 0x262c384843b0702 0x1cbc393872b0d46 0x21f443c844101fe) (w 0xcac194846308da 0x1d1c66e4d27864e 0x217c44282610ef6 0x14cc69386150bf6))) (q (q (w 0x127c69088890c02 0x3486311832d0656 0x349e30085330c29 0x335666a8d2109f9) (w 0x32d439387490809 0xcac194846310fa 0x15e464d8cfe9a53 0x180443e888901fe)) (q (w 0xcb419486191362 0x34a444d86231a36 0x1dec3a3840499ff 0xcac150815e9a53) (w 0x57e44d8623065a 0x1f4466a889319fe 0x226c0ab8d0902ba 0x342a0abc8970176)))) (q (q (q (w 0x9842eb4cd585fa 0x33fe311832d0656 0x25da695ca25197e 0x118c43e8ccf01a2) (w 0x2caa4bbc3270656 0x33da696c40513ca 0x221467bccdd037a 0x217c1308d2f81a2)) (q (w 0x34ce0ae87d11a63 0x21e4202806b160d 0xca429985371126 0x29cc43c4d35864e) (w 0x101444985391a6f 0x1d543ad874914b2 0xca469a88891656 0x24dc43c4d35864e))) (q (q (w 0x1854231846d10fa 0x17fc19583291a6a 0x55c44f8d330bf6 0x2ec684815d0fa2) (w 0x33c433340bb912e 0x55e68c85ed085e 0x55c5b481190129 0x180c05d800d0992)) (q (w 0x116204ac463023e 0x420abc45500a6 0x223427b8413080e 0x5740af889282bb) (w 0x55c2ef842f1362 0x26c20aec4630c06 0x3484449815f1a36 0x227c44d862302ba)))))))) (q (q (q (q (q (q (q (w 0x226c67180bb012a 0x11ac2488cc0812b 0x1cc63e850082bb 0x335c4a281471126) (w 0x223426484c7113e 0x120424f846b022a 0x14e4696889282bf 0x5740af8ce2926f)) (q (w 0x2454409415f9136 0x255c26484cb113e 0x101424887471102 0x57c44485331126) (w 0x1f4444d815d093e 0x217a04ac0bb012a 0x4bc66e80c10516 0x1c3438286a30e92))) (q (q (w 0x1f44035815d8702 0xc9c19480ed022a 0x1ac07b815c82bf 0x7ea0aec3270652) (w 0x30468b41fb8546 0x7ec42f826119ee 0x71c0af815d0fa2 0x58c0f882b9056a)) (q (w 0x2ec002800d1026 0x14dc43c80950bf2 0xbb45fc415d910a 0x14443f9885f036a) (w 0x1d24060849319ba 0x1dcc38f87050876 0x132c44083f9198e 0xc9c195832902ba)))) (q (q (q (w 0x14cc4498095065a 0x576442853710f2 0x11ac440814d0fa1 0x71a0a6c43d08c6) (w 0x4640af816303e2 0x340ab84570bea 0x33da0afc885000a 0x1f4442f826101a2)) (q (w 0x536442846b029a 0x115c0af81191285 0x17e4301800d02ba 0x21e405d8373012a) (w 0x55a0aec14d0a6e 0x5340ae84830902 0x1f420aec6030176 0xa944c7415f854a))) (q (q (w 0x217a15cc60303f7 0x180c28f82a119ea 0x180c15c87d1131e 0x119c69b87d08573) (w 0x1a2452c82b908d6 0xca4595875d0eb6 0x2540ae8889064e 0x119c68f87d0812b)) (q (w 0xca42fc861508d6 0x118c671415d864e 0x147e2ef86148573 0x116a2fac6ab0dc1) (w 0x186c0a385df0092 0x180c08a846b054a 0x187c1508d308d57 0xae635587d10572))))) (q (q (q (q (w 0x2ec15c815d1135 0x420aec0950c06 0x116c22b83d7085e 0x180c2338393076e) (w 0x117a023c04700a2 0x53430a41198232 0xe4e2ee82b98c06 0x1440a6851f08b5)) (q (w 0x22241b983930a5a 0x180c05d809502ba 0x105412e831e812b 0xadc332858b0a02) (w 0x7c40fb82b50576 0x1204268883302c6 0x13ec300800d111a 0x24742d4415d8176))) (q (q (w 0x155c1fc82b58a1a 0x185429b888510f2 0x19a444d85db0aee 0xcb41938ca10cce) (w 0xe4e30080f51126 0xa9456943b78612 0x1f443d7859915ea 0x121435681950cc6)) (q (w 0x204c0b1815b059e 0x34641c983b705e6 0x340a5888d1062 0x180404a887d0176) (w 0x2c9a0adc15d1102 0xca429b8879198e 0x17e466642cf8656 0xb3c1dbc6150727)))) (q (q (q (w 0x574440815b093e 0x56e300809510fa 0x5761c089291969 0xca415187d100d6) (w 0x346a28fc3270656 0x1aae30c85f91972 0xcac44d86231a51 0x1922356c261065a)) (q (w 0x1a246758279057e 0x6f417787510e8e 0xcb419385f9110a 0x147c42f86ad04c2) (w 0x2c0a355c6010d56 0xdbc30a85dd16a2 0x1ab630080050a6e 0x22045128b891495))) (q (q (w 0x217c44d849119fe 0x14cc30a85fb0bf2 0x1ab443c86ab1126 0x2ec194815b113e) (w 0x56e300809510fa 0x220423889770fa1 0x217c44d86ab8922 0x852419c5fb0bf2)) (q (w 0x10ec12f80c10542 0x333c393898b0e1e 0xc9c19584710fa2 0x217c3118833065a) (w 0x1aae43e8ce30d56 0x129c23b82cf1561 0x21f4419860109d2 0xbb42f78d06923b)))))) (q (q (q (q (q (w 0x30406587f31386 0xcac4bb885f0876 0x1c9c4c5889b064e 0x220423887d1199e) (w 0x21f441986ab123a 0xc9c1958be68d57 0x262c4a1ccbf123b 0x185c3e88ccf0e4e)) (q (w 0x20cc355853708e6 0x1aae300887d000a 0x13a423b85371465 0x20ce08f85fb0c02) (w 0x1c24193846d1a6d 0xca41958cb50e56 0x25144198880928b 0xb5c0b0483390fa))) (q (q (w 0x319468c8c951612 0x127c38f872b0c5e 0x12441678cc71136 0xa8c43c88810c2e) (w 0x20cc3e8847308e2 0xcac44688310bf6 0x180443e800d064e 0xbba16bc6ab113e)) (q (w 0x224c4428433148a 0x1aae19683270a66 0x296452584eb06f9 0xbbc3a3874f124e) (w 0x20ce19683270652 0x220435583931561 0x1804239847110f2 0x19942f58520928b)))) (q (q (q (w 0x1c9c4c5891c92ef 0x217c4a287d1196a 0x21f4195832905ae 0x56e04a80bb02b6) (w 0x11c43e88d25199d 0x127c27b42d79102 0x28941be8a4b07d2 0xca4595875b14b2)) (q (w 0x13de44082d7064e 0x12041eb84130021 0x2222519c4fb0a02 0xadc63944f789ee) (w 0x58c27381f70576 0x1404519848107ae 0x21f215dc00d09f6 0x309433344f789ee))) (q (q (w 0x29162ff8a338cc6 0xb5c440888d0575 0x341a15dc87d1112 0xb845b74ab18bf6) (w 0x425b4c2a1164f 0x22346378abf1992 0xb5c27b88790576 0x21f40ad88891102)) (q (w 0x32d215dc0bb012a 0x57c19583291a56 0x227c2ff83b682bf 0x226c49b861f02be) (w 0x1f440e8899682bf 0xca415082a510be 0x15a16bc61f0656 0x5f452281dd06d2))))) (q (q (q (q (w 0x227c650862f061a 0xca42208a1d093e 0x444039815b0656 0x21f415d8ccf0fa2) (w 0x1d6c51280bb012a 0x57c16b85391656 0x56c444809510fa 0x3494224415f8576)) (q (w 0x41c194832b0952 0x25443e815f1026 0x57e15d815b1112 0x11cc3e88d251969) (w 0x21f4195832902be 0x57e0ad8889012a 0x2a468c82111305 0x224c2ff808d014a))) (q (q (w 0x127c409889f0f5e 0xfa41fd83f900b2 0xe04487895d143a 0x1d6c52c8a2506fa) (w 0xc9c19583291656 0x21f405d815f10f2 0xaec0ad8889012a 0x2ee0ce8a5e812b)) (q (w 0xc7a0adc5ed1395 0x17d414b415f8b6e 0x2d74325417982f2 0x846130827a83bb) (w 0x5b204ac095112d 0x134427e42bb85be 0x217c15d87f285af 0x10ec48e80c10196)))) (q (q (q (w 0x2fa186c3270656 0x43c06d826d0862 0x22340088cd2817f 0xede53b868286d3) (w 0xda20c7c18f0875 0x2642224c4c1098e 0x2f6444444f78a66 0xca42ff8601113e)) (q (w 0x25418645f5865a 0x24dc67440959316 0x204c17e8cca861b 0xda426184c5113e) (w 0x13ec22483d710fa 0xbbc65f43698a02 0x263c1968327110a 0x2cac4448601080a))) (q (q (w 0x1c14381874913c6 0xc9c194806906fe 0x103443c83e9112e 0x10543d784131126) (w 0x1c9a1b4c50106d2 0xca41958cb5012a 0x11c43e8846310fa 0x220204ac89706d2)) (q (w 0xda638480950866 0xda443c85371321 0x333c02043698eb2 0x25444082a30fa2) (w 0x180c23386188893 0x18641708b6c8f5f 0x21f466787d108e6 0x337442f84490f5e))))))) (q (q (q (q (q (q (w 0x2cac18687550e92 0x1cac29b8889110a 0xb644ba430d86d2 0x227c2028a110b32) (w 0xb3c50e8749093e 0x534631887d0e0a 0x14f422486010c32 0xcac44688310652)) (q (w 0xfe41b4872b0b42 0x254440830d10f2 0x1d6c52c8432829b 0x220418688791656) (w 0x1aac44442cf812a 0x21e40a6885f059e 0x53604a8881061a 0x185a167c4731411))) (q (q (w 0x262c3ac89430bea 0x1f4466787270e56 0x217a16cc14d059e 0x185c30a851f128a) (w 0x2cac2fa87d11112 0x1c0c49389e3199e 0xb6443c83f918c6 0xb660a680951102)) (q (w 0x53416c82b910f9 0x2541c98880829b 0x254671414d829a 0xb66218898c8573) (w 0x180c59d80470a59 0x186a023c53706d6 0x224c29c85fb0542 0xc362338603029a)))) (q (q (q (w 0x187c1528d2f0fa1 0x119c0a688930a72 0xc36186885f04c2 0x14e42fc89430c2d) (w 0x1c9c4c5814d1126 0xda6186887d199e 0x178c48e83d110bd 0xe4c15c889b06d2)) (q (w 0x220466787271316 0xae6186887d012a 0x14e415c82cf0fa1 0x243a15cc14d1126) (w 0x27ac43e889f094e 0xbbc42f85fb1a1a 0x1d543ad8749144a 0x14cc444888509ee))) (q (q (w 0xc9c19582a50c3e 0x224c04a8881065a 0xb3e15c8879029a 0xc3642f88331109) (w 0x21e404a88810bf6 0xb3c235887d0572 0x185c151830c86d3 0x11ac43e82b910f2)) (q (w 0xda416780951102 0x29642758c62861b 0x2224395875b121e 0xc342998cc709ee) (w 0x224c04a88810656 0x21f415c8879029a 0x2872186c2cf08d6 0x180444f88891a4a))))) (q (q (q (q (w 0x11ac43e830d0bfe 0x22041958329059e 0x21c05542cf812a 0xb3c4f887d0861b) (w 0x4ba1b4c2b910f2 0x32f448e439388a2 0x101461e885e880b 0x22041b4814d1126)) (q (w 0x21e416787d1012a 0x171a04ac8970572 0xf5c1c6414d8806 0xae608a845700e6) (w 0x1162167c1e10535 0x1cc0a34369885e 0x10ce1f484fc880b 0x1392224cc070a19))) (q (q (w 0x132433144f78736 0x5660ac82bc8a3f 0xe2c01583bb0695 0xaf6068893c8057) (w 0xe2e1cb84070b81 0x312a2e0c94f0531 0x182422b845906e6 0x1aae043816a8beb)) (q (w 0x2a0a3e8c23308b9 0x17e430d483386b2 0x149a30dc60108e6 0x7841c048858c0a) (w 0x14ba444cb7506a6 0x26ba48ec58b0c0a 0x1eba49bc2f705f6 0x35433e47af8bf6)))) (q (q (q (w 0x543a24943818e 0x25163f0800b0022 0x2576200840d0021 0x24bc07f894f052d) (w 0xacc0ff4983924e 0x1924322821d1323 0x23d4005888a932f 0xa5c53b87229117)) (q (w 0x1e263c4827a9397 0x19ec4f8c10917a5 0xf942ce4a098d8e 0x289448b459d847e) (w 0x254c0838a458dc2 0x1c9621287249657 0x146a5b7c46d13d5 0x2f4e0d581a706a6))) (q (q (w 0x27aa5ecc5570a1d 0xcf42884be788e2 0x6ac0d28749180f 0x30f62bc8518984b) (w 0x2fd60d281a717e9 0x312e0d581a5180d 0x4ca4c9c9930885 0xb844e04c6380ca)) (q (w 0x17f442481a3053e 0x31963ac85189383 0x15e441a8539109d 0x6ac0d3851917a6) (w 0x3256076814698e7 0x2da2650c5730c8d 0xa6265cc85308da 0x26c441c8cbd81fe)))))) (q (q (q (q (q (w 0x79c35a892f0542 0x69c65c883500d6 0x1f2c2fe81a50352 0x2a0a4e0c8531382) (w 0xd4c5e9875b144a 0x3fc52a89169507 0x2a0c41a84730f96 0x216c41c8845094e)) (q (w 0x185c2ff86030c02 0xa840d481a70c3e 0x2a0e4e0883d0bfa 0x14dc4228c731809) (w 0x1d640f3806b106a 0x3fc14c86df0d0a 0x18ec0d281a9034e 0x1e044b44a839506))) (q (q (w 0x21240d18323063a 0x8cc3364c0585c2 0x1e0431785ff0cca 0xbcc17e831b10b6) (w 0xb842fe88490346 0x1f2c1518c05101a 0x291414e466d9506 0x203408384a90cda)) (q (w 0x2a0c3e582a3180a 0x270441e81a9034e 0x31a402087ca853b 0x20e44e0883d0bfa) (w 0x2a0214ec2a1053a 0x27062c5866d8c0a 0x31a214ec29d10a5 0x1962541c5fb0546)))) (q (q (q (w 0x17b422c4c058dba 0x1dc614e877098d3 0xa843b889b11079 0x10943bd4cb98bf6) (w 0x143a65fc1ab0352 0x6942ab8cbf0e8e 0x19c5e34cbf8356 0x1ea43e5883507fa)) (q (w 0x27ac59f847108da 0x188c3a7885b14b2 0x21042ab8cbf0a1e 0x6ac0d288490346) (w 0x20e42fd829d10ae 0x90c190429d9972 0x1afc6598bbf05e6 0x2f4c3ae87a994ee))) (q (q (w 0x2e445718835108a 0x20e42fd829d109e 0x1094387429d9972 0xa7259fc1ab0352) (w 0x1dc441e429d8542 0x30943aa429d853a 0x1e663cc86b68ee3 0x2efe0d581a71879)) (q (w 0x214a5e3c5ff1469 0x155c5ee429d853a 0x24645904bd39082 0x2c866468a1b1516) (w 0x14a4612c3df06e9 0x5362c8814c987b 0x180442d8bbf1089 0x69c65e4c8d8bfe))))) (q (q (w 0x124441e4cb38352 0x148265ecac51973 0x1dc45ba4cbf8b16 0x14cc41a8841108a) (w 0x2f4a3b8c1a70a72 0x33063b8884f0e92 0xa9414c80591929 0x69c66086b703ce)) (w 0x11c465e81a50352 0x64ac8531972 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372529668),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(15,1333086381831946245),(20,9002839869819446263945),(21,8744801644813093511366),(24,1139544858761298101),(32,99512312578073),(35,9187532518028922773705),(38,792725353370058887),(59,7674750854955835465861),(68,65894021045722573658275973),(69,1720506457818873950),(74,67),(88,10404368998033204142103),(89,124824616366432827151122451),(93,12987016787982039588881),(95,968373436022988947),(119,119996218070689492190355481),(122,77078208586999332232478817),(139,1117010915759415428),(140,74357129229057803179778183),(146,2941239),(148,4685644149102332813320),(166,9408924972659309617328),(171,9076798002144061571207),(172,75564874335441879278280851),(173,16980271292),(174,26297162171447533184950280),(175,1085498917742166204),(188,28412044382406501225152534),(199,3025572305851933671444),(224,1121523314164293729),(226,828761848849604741),(227,11544076420),(230,2150190453584585897408795909439492),(237,631423777865834852740958331042),(238,1139534415280054460),(246,14794766160564486242338),(253,1139547611432943769),(264,169328817643540),(266,9002839869819446263940),(267,13134644792563942072388),(268,1098981675722277045),(272,122408425186410819356295234),(273,1612345298225864751),(275,153933775577093),(278,104465954103463),(283,1477255999693332550),(312,102266662445202),(321,846777897163456660),(326,1139511872942522516),(328,119688342092277903713206338),(334,1482787),(344,42041825443648048377525733480233140386),(346,34156213174253781957345348),(348,534855084371945943980223701127),(349,99516339667092),(350,1261055727976579097),(357,14314948152665208881180),(359,1396149971828523017),(363,140202833739935),(364,8523368657784314970259),(365,9335106447525364908189),(372,3481969),(373,5172640920948995363429477946663074),(375,1603336999258325045),(376,1135011022027219100),(390,7674768869354344947848),(402,80273342496835),(407,13423386756),(408,896305396087570564),(409,950348591616016516),(410,124804368744580),(419,2028429149014349121198275170451460),(420,1013428127551529110),(421,13691822212),(429,163281637883942),(431,1117025213370474697),(432,12027736546106405347334),(433,15053002578593220976646),(436,9076798003793396162710),(438,579421832775745762476176982148),(442,963883583378350214),(443,1035941177416278150),(453,77078319244941928129372367),(457,1535741218305245192),(458,15053020595190753755202),(460,923326993851793540),(463,932334193106534532),(466,986377388634980484),(468,119860593524899),(471,307042983687519094362476134449),(475,1950128460190179353),(483,1612345298024800335),(486,1022576860013884418400430186569),(488,139105000128693),(489,75264192569184845055852696),(499,55529900892168),(503,123314603042287727034376258),(514,7969898764532966408327),(517,8892371093253319286929),(537,15101313105),(538,119861130453138),(548,107603733124237347621978180),(549,1265540635704983572),(550,138546787033125),(552,2793753),(553,136905640345637),(555,999917878962077846),(558,1144046262788145326),(579,2287567419519688425480),(581,1144034165945630846),(624,9371954918370892693659),(632,16912253025),(635,9371954918370355814558),(643,1819510331262394434),(644,1884387),(655,9408965512754617917655),(656,9408961004756541432034),(657,103915996545052),(658,1013428677844271263),(690,13429788193594314162225),(691,13429788191944442740780),(696,138554573168812),(697,131957301805228),(698,138554371571884),(707,14610325770565971460142),(708,463926291654377480),(714,886458764565289331604370800662),(718,131957436235919),(719,12081062043),(736,12618969113984703447062),(747,1927607717301207090),(762,69823657410009289765077124),(781,76473745614136123290222745),(782,196266047094820),(783,136904768684216),(796,1144052860663316666),(805,16980476092),(807,1387141674136125465),(820,140203706269886),(821,1035914782559625239),(822,1148557009174192318),(823,14351864145614343290884),(824,2810165),(825,14499438098204019703812),(826,14647012050793696116740),(827,1337586683192983560),(828,14352044302795457003554),(829,14942159955973048942596),(830,15089733908562725355524),(831,1603340847750471748),(832,896264158159601689),(833,1396185706023608345),(834,3481897),(835,170427859386390),(836,3547445),(837,227052506890262),(838,124826092160020613624643610),(840,3514641),(841,307042983687519092713074475052),(846,1148557007630352543),(848,3514649),(849,3547417),(851,1148557008100319422),(852,3318043),(853,923324245609709713),(854,1121523315305422983),(857,3350817),(860,1337631218984419376),(861,2433305),(863,3547433),(864,14499618272979467206722),(865,14610298719827390726178),(866,14942340130748496445506),(867,14905446625006743552034),(868,15089914065743839068194),(869,277330607474187983474303189008),(872,391851652635893780),(875,13422338053),(876,2924855),(878,3137847),(881,38388006967746292265304095),(882,1787985133870800962),(883,1837524729771876418),(887,14020097521898996146236),(889,311992928758700115104102629406),(890,129202415255684),(891,3252551),(892,1720444882952634427),(893,2150183033198643116711202311913476),(894,1771058585455820980232),(895,80273342496875),(899,3023177),(900,3481929),(901,3210102802481169088534),(903,1878068121400131634),(904,1945622115810689074),(905,14610298737421724516418),(906,80273342496868),(907,900800198816596040),(908,1134987379439861884),(910,2941269),(912,3514709),(914,3800484190580187103254),(916,3137879),(918,31133049957880832490520598),(921,1143994578694602878),(924,16912711777),(925,170428463235091),(926,1080944183911415920),(928,963850593599782998),(929,1035908187637710950),(930,684627416702812184),(932,3416421),(933,3449189),(934,3481957),(937,2941225),(939,3449191),(940,3481959),(945,2515288693821595319438654726225964),(947,1396149423549333526),(948,1008886589873487968),(949,13577366650332836921392),(952,1121528814003478563),(953,1477236208484032582),(954,972878684850667653),(957,1860053722890649650),(958,810728206269186100),(959,657604719426961424),(960,1139511872942645421),(961,13135468948546837192724),(962,9408970012502665863330),(963,1878056574514593845),(964,419245489656327939787882393938688118669316),(966,3416445),(967,136354073264332),(971,1724940786938282032),(972,1337628469735735332),(980,29059645475),(981,89469698233523134475403281),(983,1121514518205628597),(984,563012082606768181),(1000,1144046262788145329),(1001,188570405322774),(1018,210560637878294),(1034,711649014467035166),(1049,12618144960201368461391),(1072,1139548161054736588),(1085,484578873986762150476164635482004518109218),(1087,8052963392049551181626759792738308),(1089,8855473082259450224692),(1090,9408911461862038323398),(1091,572008835561537558),(1092,886464203846024867000286216229),(1093,1080983771162443888),(1095,8744693536429454794888),(1096,140200082014383),(1098,170428463259667),(1100,136349240836228),(1102,9002857885867424759941),(1104,1053944579265675409),(1159,12618036868861838114889),(1160,2892057),(1161,1720444885033271358),(1162,1720444885033271327),(1163,188022797295638),(1164,1148546560659128482),(1165,1720444882952806462),(1166,9408924972660920205478),(1167,28412966809682178847457288),(1168,169328817643545),(1169,1098977826827378841),(1170,9408812373322977894601),(1171,3383639),(1172,2810185),(1173,1481735960290443286),(1174,463922444504735766),(1175,3383607),(1176,828761848245624980),(1177,2287634973514098982932),(1178,279252316102795286),(1179,2576128490155799620174094440693794),(1180,421971238626495623837598853285389619216388),(1181,1071984270166614182),(1182,1261055726567235604),(1183,14093884496544566927422),(1184,140203706269907),(1185,15089733919009159684102),(1186,981897982155882520),(1187,2810137),(1188,232759024547822918320613670929),(1189,1544804497485185046),(1190,8302039248048467902494),(1191,1540282755446104086),(1192,170428463489046),(1193,1396163717401845791),(1194,9408839395470833500310),(1195,3383679),(1196,3137917),(1197,689133764974657566),(1198,8634089656273023344775),(1199,8523538463),(1200,3121521),(1201,11363464594523139842073),(1202,8633904988344181579921),(1203,139104798802156),(1204,1053947327709200543),(1205,14094442945646938538046),(1206,1612349146651205702),(1207,1121515614495309896),(1208,119307280056392),(1209,119303454654488),(1210,140204713083068),(1211,77078208586997683032219838),(1212,75264635254997319425065032),(1213,12950091770787864870978),(1214,17114833077),(1215,1139547611433074904),(1216,140202833805471),(1217,1860038328989499417),(1218,1148555360443490463),(1219,2941271),(1220,2548021),(1221,3416405),(1222,8523368657784919367830),(1223,1139547611432943800),(1224,8633936517940425097378),(1225,115465033918161135642271766),(1226,16980590773),(1227,76473782561669114834043042),(1228,1148557009576886460),(1229,38388006967746293205008422),(1230,1121528812863561912),(1231,977380085454143540),(1232,139651399532613),(1233,132506252411081),(1234,169328347742233),(1235,881489779466085914585439445060),(1236,136905774579798),(1237,38388006967750141495722032),(1238,136905640345652),(1239,2150158270771006118241827568320546),(1240,1121530462735098040),(1241,9002983995453284728904),(1242,16980549684),(1243,134703596765236),(1244,9002857885867424587923),(1245,140200082014367),(1246,9076901584935490994326),(1247,1148541610709139598),(1248,1148557009375518910),(1249,139104999612573),(1250,76473561155678944338755746),(1251,1053947328648847525),(1252,3416373),(1253,187470893694998),(1254,139104395829436),(1255,2793781),(1256,3025572302003441532948),(1257,119307279974472),(1258,2924885),(1259,196268329041940),(1260,3726683700737352171540),(1261,1148554810553598136),(1262,138548666441752),(1263,16980082797),(1264,626473226745193384871384572061),(1265,3383655),(1266,2941285),(1267,1720444883154198590),(1268,1878038432035807252),(1269,1148554810553467064),(1270,7969700589106730524808),(1271,115465033918152339079282710),(1272,170430141186055),(1273,968358042658701342),(1274,139100570386589),(1275,41543425797410182436457300083856261254),(1276,38388006967745191814332452),(1277,7969898764532966408337),(1278,38388007008281438160666684),(1279,169328817643556),(1280,103366442475687),(1281,2531625),(1282,169877768028196),(1283,7969898764533234868357),(1284,421967749017640905964050751747907228155908),(1285,1724930340168548422),(1286,3449161),(1287,138554572144737),(1288,1148557009711120606),(1289,4686022485557972975654),(1290,684626313096658953),(1291,262468376417292007190525165572),(1292,2150098843603384418178676142686212),(1293,132503500660909),(1294,12618144956902162448454),(1295,2793801),(1296,9224371956382669463709),(1297,170428463489062),(1298,3514711),(1299,2810167),(1300,1333121018596032550),(1301,2531609),(1302,139099966333085),(1303,1540278906014556182),(1304,1121531007590998040),(1305,77078245480486929828659406),(1306,136905708339381),(1307,11879637126),(1308,77078097771412606093090966),(1309,4686022485557167570975),(1310,4686035998005518450719),(1311,85772108308504),(1312,1603340847750348853),(1313,98966516277300),(1314,170980367065110),(1315,11678310534),(1316,13356089511),(1317,188022797295686),(1318,1148555905367113890),(1319,169328347734041),(1320,69827377684511),(1321,1603340847750209572),(1322,188569599918102),(1323,1139514071965737108),(1324,3514697),(1325,2695465),(1326,8633904985595402510493),(1327,12987016787982039646225),(1328,98966515687445),(1329,117653515968549),(1330,12617900199),(1331,76171219038350535755694252),(1332,1855551773537509429),(1333,8191210155471250104470),(1334,1080973870121197640),(1335,136904298971289),(1336,1261025489527685137),(1337,1477220814650114073),(1338,109963242938420),(1339,3547447),(1340,153933775577095),(1341,12101573072442572193817),(1342,846779544954445964),(1343,1121530463204991160),(1344,1148557009711120574),(1345,136903627546777),(1346,132506252460177),(1347,170430946590758),(1348,114861087508179586625601596),(1349,1053946228801650850),(1350,900805692213108757),(1351,2924841),(1352,1337628469735489572),(1353,1387137825643986969),(1354,571986291881926681),(1355,198092471764557110219083251720),(1356,1144046262788087982),(1357,1396149971895705625),(1358,180875166253076),(1359,900799097895395409),(1360,846763051541733509),(1361,109961632555080),(1362,10330415389651463372805),(1363,1333121018595950600),(1364,1265538985632194585),(1365,7674638263315883761806),(1366,1481701871268839432),(1367,38386604875566957466009631),(1368,1121499673456427156),(1369,1085498367650930864),(1370,9076897086833086128283),(1371,14020088513050473963580),(1372,2548009),(1373,1134993975838171159),(1374,14020088513050473570349),(1375,123709555318985),(1376,38388006967749042118574128),(1377,4686022496006420807727),(1378,136904768757913),(1379,9372067513305284984928),(1380,8523404687681248616600),(1381,1333105625097617433),(1382,945894393560854486646461612094),(1383,15237506057473788264470),(1384,8633932011592488337553),(1385,9408893423271118389393),(1386,74356907868128919269482655),(1387,9076798002144061571143),(1388,846777897163399316),(1389,14093884496544566927454),(1390,1724940787072499760),(1391,38388006967750141026107440),(1392,3137895),(1393,1121530463808970936),(1394,846771848238760081),(1395,1080995314960629904),(1396,1121520016703291573),(1397,74357239914028594649227462),(1398,9076811514592278274246),(1399,2810153),(1400,109960826658825),(1401,103915996954748),(1402,1053946228331790493),(1403,9408965512753745215647),(1404,6641476447009623318580),(1405,33249260460539738727956502),(1406,508966136420270097),(1407,12544596665889076969492),(1408,9408956492909435797708),(1409,8560262138234951237764),(1410,2576140873485644109582156943425570),(1411,1607825203843858440),(1412,102768029566522674045927492),(1413,886468435086361993005006110758),(1414,1544774809060671496),(1415,75264709168100248326316216),(1416,12101573072442572177416),(1417,34156213174254881468710950),(1418,21104030014092485154287791127778426914),(1419,1855545176266244144),(1420,7969822193993452273799),(1421,38388006967746293204910118),(1422,1720444885033213983),(1423,314470019238996675755539480598),(1424,9408924973757277577378),(1425,1121525515468800072),(1426,3984951637365200814100),(1427,1139547609419415733),(1428,8892384589207250944159),(1429,423386197889818655),(1430,1085491219751690447),(1431,123709756735703),(1432,9076870067985174544455),(1433,28412966854740717995286536),(1434,1720480069539831902),(1435,9372081014208897974367),(1436,1121528813870317752),(1437,9076843046387410583686),(1438,8633904977898619773073),(1439,229256362385443),(1440,9261364506677715837076),(1441,9335151482972554043540),(1442,132503769120913),(1443,1062963875027189829),(1444,75564874335441879278280861),(1445,16644276349),(1446,846777897163235461),(1447,846779544954445972),(1448,9076843046387410083975),(1449,855771350442295391),(1450,38388006967746292735410224),(1451,9408911461310067622054),(1452,1022420481855627428),(1453,12101573059248096681992),(1454,130307229155533),(1455,1477224663142137873),(1456,12617973823),(1457,12348547133),(1458,7674750854955969683591),(1459,1612349146651205670),(1460,139104932790453),(1461,117658348609669),(1462,139104798802108),(1463,9408961008054606307512),(1464,846767450192248965),(1465,77078245480485829981446353),(1466,13208332683068834390054),(1467,170432557203494),(1468,314474553079809151437581451295),(1469,1080947483116707864),(1470,77078097884015242771832994),(1471,1135039057157390385),(1472,1080973871395962929),(1473,131951059828785),(1474,8633904985596073623711),(1475,12544155305428878786569),(1476,15101263967),(1477,1139539361270186146),(1478,1544778657552711688),(1479,1720444885033402430),(1480,1121528813467541688),(1481,77078097884006443725979810),(1482,138554572505200),(1483,138551887888453),(1484,13577312604388260708369),(1485,1139547061542682750),(1486,1148557009710989502),(1487,1139539360934699170),(1488,14647012050794166018052),(1489,1612358493171146853),(1490,12617908287),(1491,139104597016763),(1492,138552827191382),(1493,13577312605488041033805),(1494,9261373529272213880982),(1495,614081131044552415654418989201),(1496,1396149972701011993),(1497,196819964190821),(1498,140204712845471),(1499,11879620740),(1500,59489890026884421159262219338085187657),(1501,1085496165540438178),(1502,1117015317564457119),(1503,1612358493171146787),(1504,15053020599039044452418),(1505,6789217059728782032912),(1506,1139531116677685405),(1507,140204444549301),(1508,3023129),(1509,135255702618238),(1510,136351925542928),(1511,10469802081),(1512,1477236208484032537),(1513,195721459277859),(1514,12752224305),(1515,140200350449823),(1516,13134644792563807830052),(1517,6494033123002691993736),(1518,23891640355),(1519,1261048029985841174),(1520,16913465441),(1521,1603340847749963781),(1522,170432825614374),(1523,9408961008054606168217),(1524,195720251220004),(1525,1396143375564267558),(1526,1098981675520925859),(1527,1612345298024325127),(1528,9408924972660920287408),(1529,1603340847884836932),(1530,162732620144665),(1531,5132046387553528812584053972918417),(1532,1139514071965794452),(1533,1603372184301772868),(1534,210015244607582),(1535,99514259046507),(1536,1603336999258398788),(1537,1837526928593633346),(1538,1400689311288770622),(1539,1603336999258365988),(1540,1477224663142154265),(1541,14020088513049668231213),(1542,12101501004952929615880),(1543,1053962173398220900),(1544,1333121018260299781),(1545,1396143374758756361),(1546,1771049578256566222856),(1547,29319919473846178935898120),(1548,8560262142083645120710),(1549,1144011620587798544),(1550,139654889193569),(1551,1720444884026376251),(1552,1396143374825938969),(1553,24181209923189714016477192),(1554,1076477972109123718),(1555,77078097884006443591680159),(1556,981902380337037398),(1557,77078097884013042943230114),(1558,197365558722568),(1559,1265555480655724552),(1560,631425893670513640128258957518),(1561,463926291520061448),(1562,132503903371439),(1563,162734633418760),(1564,132503903371409),(1565,196819494412367),(1566,4990047236500344315685013342699654),(1567,9224471044921998409825),(1568,1098979476296196124),(1569,197366498246678),(1570,138553900974177),(1571,8620910554218655667772404028711010),(1572,9076798001593969721415),(1573,195719848337443),(1574,65289669023569476798447748),(1575,1720444885033402462),(1576,1121531563521802421),(1577,136905708208309),(1578,923341288241266833),(1579,1148554810553598168),(1580,963857187447447575),(1581,5050929131561961719255896442732696),(1582,1144046262788169902),(1583,1396172512689307655),(1584,3456759802610970293227335504126470134083764228),(1585,1261025489527668753),(1586,1914090321685004326),(1587,981886983952621719),(1588,9261373532570816012438),(1589,12986944728737324933137),(1590,1013428677844263113),(1591,1013428677307343007),(1592,1724945734069534770),(1593,108208048383466557571522595),(1594,7969898764534845481093),(1595,60452932511241459324756100),(1596,9408924973760431661218),(1597,1035941177416278153),(1598,596757829398017481108954349705),(1599,5172640920948995363429478349340834),(1600,63778253305456582278062212),(1601,609136927227361476624417734793),(1602,616563660768709041800950734982),(1603,7969822189595405648007),(1604,13208377720165357969481),(1605,14093884491596093440062),(1606,1612425572373110819),(1607,972878684850651271),(1608,140200350515359),(1609,75264709141079201391853665),(1610,1396200005513699363),(1611,77077655076559389176619165),(1612,14093884496544566853711),(1613,1544795152240623686),(1614,8633923005492946550929),(1615,1544791303614152742),(1616,76473782561672414241456300),(1617,3726683700737687715860),(1618,70729171056982813226320017),(1619,12101573059248096747537),(1620,1855527031841275912),(1621,1616862093402554430),(1622,13135613063734913171476),(1623,1603340847884836900),(1624,1085491220154343625),(1625,170430141063193),(1626,1540278906820018201),(1627,8633923004393233539220),(1629,1121499673456427141),(1631,9408961006405808873698),(1633,136904298971337),(1634,1148555360108077278),(1640,1148548761964372158),(1642,1396185707030241305),(1644,981888634763567250),(1645,8523368657784919343254),(1647,15101198431),(1648,16980476061),(1650,1148548761964232863),(1651,1148550410023714975),(1654,7969840202894403616901),(1655,1013431976446255249),(1657,2924853),(1660,9076770979996205965462),(1661,9187491959788853706900),(1662,1121520012542263444),(1664,139105000169660),(1665,9187325324955051303060),(1666,36875853429412795251048468),(1669,1396149972902338585),(1670,136905573982361),(1671,1400686560898859058),(1672,1121530463204991192),(1673,1121530463137759433),(1674,1121515064739938452),(1678,1616832403098599449),(1681,1878068121400131637),(1683,1121530463808970968)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755178,get4 s2755178 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755178 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6a413c863d17b9 0x272414e882d034a 0x1b6c59f86db0e92 0x26246594b3f992a) (w 0xa7441681a5134a 0x2cfe59f87cb192b 0x268a659c46d0c29 0xafc4ef4cb988de)) (q (w 0xef410f8572997b 0x192c663c1711983 0x20d462588409993 0x2efc42285371997) (w 0x1dec42d87550e8e 0x6a4310862f0e1e 0xb9c3f64bbf8356 0x1c8421d80d30c92))) (q (q (w 0x20b4625833d0e9e 0x2efc2fc8841053a 0x10944298771109e 0x2e2a666cb3f10ae) (w 0x15dc3238a81060e 0x1464646855510b6 0x1d443ae8bdd18e6 0x20d429b88450f52)) (q (w 0x1dc44278bbf199a 0x6ac42481a3034e 0x215c42985f9084a 0x27843f64771967e) (w 0xd4c5578493101a 0x11c4239883d106a 0x17fc300885b108a 0x1dc430b861f0bc6)))) (q (q (q (w 0x21240d181a9034e 0x215c42985f9084a 0xa9464a87cb167e 0x68e4298c950f96) (w 0x14023b8c5931715 0x18a438747ed87ae 0x185c2ee8520901b 0x32fa41ec5330b16)) (q (w 0x1ac1f3485b8a66 0x21043e58835067a 0x20e430f846b08ce 0x119c66543e78346) (w 0x1b4c3a681a31072 0x1f2c0d289a513c3 0x2cfe14e882d054a 0xcdc02c834d0721))) (q (q (w 0x211428881e70a36 0x21046258835008e 0x1d3459f86150bba 0x1b3c36989e30d0a) (w 0xf9c15287cb134a 0x6ac0d28849034e 0x20b40d188390c06 0x2fd43e543e7853a)) (q (w 0x312c3a886bf054a 0xf9c4208539106a 0xa74527882c9093 0x1d4442487a8949f) (w 0x14e442088351896 0x2f4c42b43e787ce 0x1d341f3884f0bf2 0x180c30a47a98da6))))) (q (q (q (q (w 0x1ea44f081a31072 0x21142d185189083 0x79441a853717ba 0x69c68687cb17ea) (w 0x68c41c81ab034a 0x1b3c4f183e7109e 0x1ea4369874d0d0a 0x90c19141ab9082)) (q (w 0x9e40f282bf0f53 0x215c5e987510d7e 0x69c23582a503f6 0x20e430181a50352) (w 0x20b41f3884f0346 0x1f2a0d1c1ab053a 0x68e0d581a3149e 0x214a0d2c4c909f5))) (q (q (w 0x43c16c41a38346 0x6a602c81e6834f 0x26320d5c24313e9 0xafc13c429d88d2) (w 0x27321f3c68905b3 0xafc19147cb85ce 0x55431c85f6905b 0x141a41acab50b3e)) (q (w 0xcb43724507865a 0xcb619686e68dcb 0x263a373c5f91331 0x181441e48398bfe) (w 0x69e23481a6907b 0x3d2420c25b17ad 0x180464940f58c0a 0x21263008b0e908b)))) (q (q (q (w 0x31b2427c5ff0ccd 0x17ec1e8485388c2 0x186e29b861a87a3 0x32121d7c5a7075d) (w 0xe8c1c545a7801a 0x215e2ec8b6c8717 0x76a3b1c5450ec5 0x101c63e41db8c0a)) (q (w 0x27863038c30939b 0xc2527c8431785 0x12d41e64ab58bfa 0x14ac2f2852e879b) (w 0x76e1ce81da8a57 0xf32297c4191399 0x17f417543cd87da 0xe440198b0285d7))) (q (q (w 0x17c4a18bc08bcb 0xdf41c083f307d6 0x141417743f38346 0x2bc450a87d485df) (w 0x176c2ec8bb8939b 0x286250ac7550e4e 0x89415480af17de 0xa640f2827d04f2)) (q (w 0x29dc35f86891446 0x8960d181d104c2 0x8940f2820504f1 0x74413086bf0d12) (w 0x8ac1ad81e4844b 0xd6e5d981d10446 0x845f780af0cf5 0x24bc13e85110532)))))) (q (q (q (q (q (w 0x1adc35a89c90e92 0x6f4282809504c2 0x9f2010c1a303a2 0x98434482250036) (w 0x10a438840af812a 0x168c2b2867b0c4a 0x143c43d801d0766 0xe405787510a22)) (q (w 0x1d7c01081e703ca 0x30ec04a86c70cf2 0xd6c28281d10a36 0x2ecc2a381bd04c2) (w 0x285c38842258346 0x68c1d986930c4e 0x18b421387108853 0x168c10382250852))) (q (q (w 0x2bc3a885110a1e 0x2ecc2a38c3b012a 0x146c0f3803903ca 0x1dea214c50503a2) (w 0x68c1a345a3865a 0x18b60e88298868f 0x2dd23afc6311385 0x2224288471d8e3a)) (q (w 0x24bc49385c090f7 0x4bc4a38cb48b83 0x222607f806b06a6 0x68c21d89431805) (w 0x10b407984449433 0x9f4679851081e7 0x13f420c847895e3 0x251c48b4b0389f6)))) (q (q (q (w 0xa52587c12d128f 0x146259fc2a90556 0xd4c28b4a87950e 0x4ba5b6c5050a2f) (w 0x23746074bb981fe 0x2f061738cc8977f 0x3ae006800501d5 0x12fe3608731097d)) (q (w 0x1432360c3530889 0x1cc62e8833b0ab2 0xa625e1c48d0729 0x35a5e9c10304d2) (w 0x35e0d1866f0d2a 0xd3c52583c50705 0x43c06d81448d2b 0x12b425488c697bb))) (q (q (w 0x2064253882a97eb 0xbf44f74bf597ea 0x22ba4f7c1070972 0x1dfa607c3ff07f6) (w 0x1ef4008800b002a 0x1fb63f684fa9863 0x3fc081810901ad 0x181c264845e81af)) (q (w 0x31b620984fc9897 0x2bda639c5cd1931 0x1d243c14af78612 0x16bc103876298fb) (w 0x86c4c847638b52 0x6140b5816d0476 0x12422b416b830e 0x2b7432e4991808a))))) (q (q (q (q (w 0xecc2ad89ae95bb 0xece0d185110a1e 0x3216304836b15d9 0x323617e81070535) (w 0x324e07c84b10885 0x26ba380c70106c1 0x32560d184af096a 0x25fa327c2630c9d)) (q (w 0x68c58a497f8c06 0x2c160d18b04962b 0x19ba0e6c1a30399 0x68c001466f8346) (w 0x19ce0d186728007 0x19f250bc1a3142d 0x68c33a467d8346 0x19ee0d1867a8ceb))) (q (q (w 0x1b22363c1a30d8d 0x68c36146c98346 0x19e60d186788d87 0x21fa0f6c1a303d9) (w 0x68c4d7487f8346 0x1b2e0d186ca935f 0x1bca077c1a301dd 0x68c5d046f38346)) (q (w 0x31860d18c609743 0x1e2249bc1a3126d 0x68c4a147898346 0x68e0d18a089287) (w 0x282606c80df1131 0x146a64cc67b0d8d 0x19bc3474cbf86ae 0x332e231898e8d1f)))) (q (q (q (w 0x328a666c4a70cb9 0x18044784ca38a0a 0x3fc5874ccf8bfe 0x2c008876899a7) (w 0xe5266bc8cf002a 0xd3c1be4cdd8cfa 0x2bd41914ce387d6 0xa642e9851899d3)) (q (w 0x33c653b8ceb93c6 0x161417d8c051445 0x6f413e4c0583ae 0x2a0267bc26119eb) (w 0x119428047718ee2 0x87c10e817099ff 0x2c1e583850c9a0f 0x58605e848302c1))) (q (q (w 0x1d445080830145 0x874109831e8107 0x34261e285a88147 0x345e25284a10e25) (w 0x10ea68cc33919b9 0x150c4c58497142e 0x7245984d1b911a 0x1b6c382829514e6)) (q (w 0x1bd401a833d1a36 0x3042a8854f01ca 0xcfc0df8a90806b 0x126c40180351822) (w 0x15fc2ab8537115a 0x23f417982431356 0x2efc2a685530c8e 0x23d41d1839d074e))))))) (q (q (q (q (q (q (w 0x97c3008a350a66 0xa0c2fd828504da 0x200a01ac3150626 0x2512548c0e10936) (w 0xe9c1418a91006a 0x23f418a83a3073a 0x154c18985fb0c8e 0x124466b40358a9a)) (q (w 0x14c41ba84631663 0x7cc0e38005148e 0x18042a881f90a9e 0x346e1d1839d074e) (w 0x109408389cb0875 0x335a4e5c823117e 0x118c68fc9450082 0xe8c1ce843d08d6))) (q (q (w 0xcf44e54d21874e 0x30448083091a42 0xa14141803504be 0x23f45df88ad1a36) (w 0x28d432386190a6e 0xe8c1ce85530bf6 0xc54179854d074e 0xa5a01ac6010626)) (q (w 0x110a4e5c26101fe 0x272a68dc4b901f2 0x3496179872314ee 0x349421d833d11b9) (w 0x11c4456894501a2 0xe9c1d1839d08da 0x183c61f4d29884a 0x15342a78553108a)))) (q (q (q (w 0x34a445f4c3f8aa2 0xc4c61f88cf08c6 0x1bd261fc03510de 0x51c06f80d900a6) (w 0x1ac29887e10292 0x7ac40181c900b2 0x1d4435f849b1452 0x155c19e81bd1482)) (q (w 0x14dc47e88f5115a 0x187c4c78bbf0a66 0x180401a886f187e 0xe8c1ce854f0486) (w 0xd618a8551074e 0x23f237aca470a61 0x335c2a684910c96 0x1ef412d88f4987f))) (q (q (w 0x34b60de81ea9a57 0x153c29480550a4d 0x1bdc1b04d2f8aa2 0xdcc08c4d318e26) (w 0xd601a88f88233 0x23e423987251159 0x17642f4889c8e4b 0x2efc0da8724913b)) (q (w 0xa0c1d1839d074e 0x198c187472581c6 0x1c946148113089e 0x5040a480ed113a) (w 0x153c2a98b4d01c6 0xe8c1ce81fd03f2 0x17f4323444f874e 0x138a392c54d0aa6))))) (q (q (q (q (w 0xe8c4808bcb0612 0x71c1414d33874e 0x23a422781f31522 0x1c9447e8315006a) (w 0x71c142444f8626 0x51c05a81489523 0x288c55c81e8816b 0x34d6121805903a2)) (q (w 0x34de14b898904f9 0x3b40608bbf037a 0x98469a81470292 0xbcc1d383a3073a) (w 0x113c437803511d2 0x17e4323444f862a 0x744502827c9a6b 0x7445114a0584c2))) (q (q (w 0x23e42388c3e9a73 0xc4c1d383a3073a 0x74454d444f889e 0x24fe311893e9537) (w 0x31f24d5c5791355 0x1b6c0688c3f9392 0x2f1c4378c7d9a16 0xc2441188f905e6)) (q (w 0xe8c1d3844f128a 0xbcc63e4d0b873a 0xe8c1d3844f128a 0x11b46994c7d873a) (w 0x24042ff853d1a42 0x31f443785fb0c32 0x23e42ff8035062a 0x240468583091046)))) (q (q (q (w 0x23a417982431356 0x31f62ab85a1006a 0x342e2a685531a69 0x97c4378cbb1521) (w 0x1ad449782951a72 0xbcc0f981d103d2 0x34450241f380ca 0x7cc2fd886f037a)) (q (w 0x31f447a825b1862 0x113c4a283150486 0x23a41ce83a3074e 0x23e468588fd006a) (w 0x4c201ac8dd0626 0x34409741f38322 0x113e351812e8627 0x19922afc55f135d))) (q (q (w 0xd447c8a058bfe 0x512548c5530a9e 0x7440f44c7d821e 0x82c16186c69a67) (w 0x9e4287802106b6 0x1ad44e4874913c6 0x23f40de81e50d6e 0x342c43781d104c2)) (q (w 0x150c12183170542 0x892010c8dd0a0a 0x34e413c82f70416 0x278c49789c904c2) (w 0x1adc3a4850f0d6a 0x24041adc505037a 0x79269ac8dd1522 0x90c0de8d3503a2)))))) (q (q (q (q (q (w 0x18742874d3591ba 0x2a0c4d88d1e8c3b 0xe8c1d38c290bf6 0x34d44374d1f873a) (w 0x8647c80211a3e 0xe8c1ce849319ad 0x140268fc803074e 0x2bcc4cd88f50b7e)) (q (w 0x248c68f831d057e 0x17ec30c85e90c3e 0x24040fc803503a2 0x342a2dfc8dd1522) (w 0x347e0fc88fd15e6 0x2c8c1a9806b0b11 0xe7430f85bf128a 0x2c6c01083a70746))) (q (q (w 0x74454889011a3e 0x17022c4c8dd0486 0x1ad449789e30b2a 0x74407f806503d2) (w 0x1f842388b308b2b 0x96c61885890b2a 0x74468f8b1b11ea 0xe9c1d1839d0486)) (q (w 0x84548890111ba 0xd6c0f2458991f2 0x21bc2dfc1bd03a2 0x240446e82430b12) (w 0x90c2df45899522 0x74458d8d2a9663 0x1c944a288fd0b2a 0xc5c69a886f053e)))) (q (q (q (w 0x2a4448080210b12 0xe8c1ce824311ba 0x28dc2944021874e 0x15442a786ad0a6e) (w 0x162601088e90c02 0x1c9635b89c91349 0x2a4643781bd03d6 0x2a42618c2430542)) (q (w 0x90c61886190bf6 0xe741d38bbf0c02 0x84474806b0746 0xafc18e4a91915a) (w 0x1e3401a8623156e 0x280c13c4c318d6e 0x34ae0de826103d6 0x347c685886f057e))) (q (q (w 0x255c4f74d3591fa 0x60c3c58823124e 0xe9c15f8cd9156e 0x13c18e8623006a) (w 0x22fc1ba800d00a6 0x6f4298886f1a42 0x30c40f481eb0392 0x1ac54886131a6a)) (q (w 0x90c29988f5177e 0x15441d383a3073a 0x240401088e90c02 0x154c2a78035140a) (w 0x34bc51b4053915a 0x15442a780530a52 0x14e01088e90c02 0x2114467846d0b11))))) (q (q (q (q (w 0x15442a780530a6e 0x1992029c02111d2 0x3fc2e045898c0a 0x2a4607f844693df) (w 0x1c02618c06503d1 0x14c47c47018cfa 0xe741d183a7128a 0x33666978a4680a7)) (q (w 0x3486562884519ad 0x15342a985f90c89 0x34d6238898e9a5f 0xafc2fd87b110dd) (w 0x263c18e861911fa 0x23f269dc2a508e2 0x34fe2488d3d9a5e 0x23d45df8d3b19ae))) (q (q (w 0x23e43008d210a66 0xe9c1d1839d0a9e 0x8447480350aa2 0x3364294402180a6) (w 0x14e29b8ac4806b 0x2bca1cec051148d 0x14458c43a38936 0x824105850e874f)) (q (w 0x154c303851e95e7 0xb40b6451f8a9e 0xcf4177402d82de 0x2c2e1a98b0a9633) (w 0xa12036c68f00d9 0x7aa347c5d90bd2 0x278c5854cd980d6 0x1d4c5b34b0b924e)))) (q (q (q (w 0xc4433247539452 0x154c685854f0bfe 0xd630080349a43 0x1b3c4f18ba311d2) (w 0x237406481bd0502 0xb9c43787e11006 0x15440fc8d1f054a 0x153c01085c311ea)) (q (w 0x240468582bf0a9a 0x89268fc8fd1a42 0x6f46578d2193ca 0x7e42a780349a77) (w 0xb0c69d40358aa2 0x15462ab87b1058e 0x237269dc9e31765 0x21bc01a88e90aa2))) (q (q (w 0x170c47a8d1f0542 0xd62a6854f0042 0x347e5628d3f119d 0xcf456787470a19) (w 0xd4c2bc85570a0a 0x276c474890111ba 0x842e188f514fe 0x11b4456854d0a9e)) (q (w 0xd430f8463117e 0x10ec692832093b7 0x21bc46e80d1067a 0x3fc21289db0bf6) (w 0x11b423188ad117e 0x1f8469e8d3f119e 0xd430f80211a3e 0x276e21e8476806b)))))))) (q (q (q (q (q (q (q (w 0x2cd41904acf8082 0xfa4604870312ae 0x23d459185c506a6 0xd4010854d0a9e) (w 0x77c28c4b35894e 0x1e743a48757195e 0x200a560cac10f36 0x1d2c623480385be)) (q (w 0x1e2c3c8879313c6 0x1b6469c474b8a0a 0x21bc24d88028db3 0x8419083231a52) (w 0x23f430c89b1117e 0x1e4669f88cf1a5e 0x1a2419182bf13fd 0xcf42ab85130ea2))) (q (q (w 0x14cc45688f5037a 0x23f401a80210a6e 0x1e442fd886f1a5e 0x200e0348c328f27) (w 0xcf420f81bd0f7a 0x153c47a8b230b8a 0x22b601a80210a9a 0x32ba604c0210641)) (q (w 0x302417981bd0db2 0x1e4c47488ad0aae 0x233c3c885fb10de 0x1b6669788fd1a7e) (w 0x3b43818237028d 0x74449687e11616 0x17141a983e9166a 0x15342a788f51646)))) (q (q (q (w 0x182c69788fd0042 0x129c30088e9006a 0x17fc4808603117e 0x1e743ab8bb2846f) (w 0x129c11b857915b6 0x180c45f860111d2 0x1b642ff89010c46 0xe0a11bcd2f11fa)) (q (w 0x146c034875b14b2 0xfa420f81d10f7a 0x23d459185c506a6 0xd4010854d0a9e) (w 0x20b44cd454d8a0a 0x233c2a681d10042 0x240447488bf046e 0x1b642ff86010c06))) (q (q (w 0x8de46e8d2f11fa 0x1fd22a6c9e31745 0x2b6a305c94b129e 0x1dd42fa46d99416) (w 0x1d5c28b47918226 0x2b6c36c879d0ba2 0x51a3c9c3530af2 0x124446747bd80de)) (q (w 0x19941888d0b11fa 0xd411b860d1202 0x272a456c54f0aa6 0x147c45f8a0b948a) (w 0x1f8441180f7115a 0xa84152830910de 0x19941798bcb093e 0xd411b860d1202))))) (q (q (q (q (w 0x9e228fc54f0aa6 0xd6c553454f837a 0x8dc150886f03a2 0x14cc47488dd00d6) (w 0x147c01a88f51646 0xf9c68545538fc2 0x15445d188fd0eba 0x21bc0de82610a3e)) (q (w 0x29a21f3c2370542 0x8dc150886f125e 0x19ec00c85f48c1b 0x3b445f86c70996) (w 0x22544e581cf0396 0xc3c3068a23052e 0xb0c163831f05e6 0x34bc47e87b1057e))) (q (q (w 0xf9c4748d3f119e 0x150c0fe81f9109a 0xd43098021111a 0x147c2a987e10ca2) (w 0x8dc150886f04c2 0x13c1bb401991ba 0x8dc15280188043 0x14140de8bd88033)) (q (w 0x13e17989ca806b 0x1b0a00cc01911f1 0x129c54841f99742 0x8de131827883fb) (w 0xf9e25585830cad 0x144228fc0c5025d 0x4b22a1c1bf068a 0x118429245539742)))) (q (q (q (w 0x1f860e7867c8c1b 0x13e2411c06b0709 0x73c33a484d8836 0x1604361486f8d86) (w 0x22b63118ada911b 0x11e245fc3550ce9 0x233e27e84fb0836 0x2b6c46ec5cb0a31)) (q (w 0x42433a48e98af2 0x8a4115851891eb 0xfce21c83f291f3 0x6f428280af03cd) (w 0x23f606a8674815f 0x16e02d80fd025d 0x300207ec1090cf9 0x151c66e49018686))) (q (q (w 0x2a460e88bb317a6 0x79a591c06503d5 0x1bc417f4b35807e 0x1bc61708ab485ff) (w 0xd1a5e5c6210cad 0x1bea5ecc01d06f6 0x4bc1e4801d06f6 0xec448b847b088a)) (q (w 0x1bb2600c4250876 0x2e4a0f6c2cd03da 0xaf2376cc2705c6 0x10344454b9389da) (w 0x309e13386c69813 0xa7c07082df15b1 0xd1c01181e6988f 0x2f665ec835303a2)))))) (q (q (q (q (q (w 0x342e19f834f19b9 0x1fa2156c2ad0ef5 0x347e3e787e712fa 0x300a692cc471011) (w 0x15545fd4d298cfa 0x7a5fcc64b17f2 0x15243bd401f8036 0xf2c2d44bfb8a96)) (q (w 0x9143614d2f8786 0x1e1c10582cc848b 0x197a3c3c7490a26 0x1be269ec2f70c56) (w 0x6dc49c4d3f85ee 0x1b142834d4184c2 0x92c12386c28a0f 0x125c24687129a87))) (q (q (w 0x91612482449a8b 0xd1a11bc2c3046d 0xc72124c43b0762 0x19d46a24d4785ce) (w 0xa54157877a9a93 0xabe5ff886c852b 0xa0a5ffc46f09f5 0xd546854d4b853e)) (q (w 0xe459a4d4d8672 0xec01b81e6966b 0x111201dcb35088a 0x195428e4b358206) (w 0x168a6a7c1d11a72 0xa6414b81d10ca6 0x194e126819e8b47 0x35461aa805f0701)))) (q (q (q (w 0x1cea6a9c1d10a39 0x7441b0473b8206 0x246600c89189aab 0x25a20ffc01903fd) (w 0x6452e49698032 0x299e00c8a6694bb 0x2a2a16dc01905b5 0x6457a4a8b8032)) (q (w 0x2ca600c8b2895eb 0x2e124e3c019138d 0x645c54b858032 0x2b4600c8ad09717) (w 0x2e7a005c0190015 0x645694b9f8032 0x271600c89c495a7 0x42450c0191141))) (q (q (w 0x6400a40118032 0x2fde00c8bf6802b 0x2df2158c0190561 0x646154b7d8032) (w 0x14be00c852e9857 0x31fa175c01905d5 0x644b24c7f8032 0x2eee00c8bba92cb)) (q (w 0x31e2590c0191641 0x641b64c798032 0x329600c8ca486db 0x2cf265bc019196d) (w 0x6464b4b3d8032 0x327600c8c9c992f 0x11a4cbc019132d 0x644ae40478032))))) (q (q (q (q (w 0x5ae00c816a92bb 0x20a674c01919d1 0x643b840838032 0x1dc6133877a8033) (w 0x1b40f18be50489 0xa520f1c0950cea 0x99c156429584ce 0x2f9616f831c855b)) (q (w 0x792313c6270ee1 0x2c3be47718486 0x219c62387fa9aaf 0x19e41654d598fb2) (w 0x26bc17a84be8597 0x5438c44bf926e 0x10044ae800b0cf3 0x443a14d5b881a))) (q (q (w 0x171a6aec00b002a 0xf141be4d5f8aee 0xb7448c4d618792 0x540088d569ac7) (w 0x17f4620828c9aaf 0x359e06b84449acb 0x19e600580110cf1 0x35a63ec80d110cd)) (q (w 0xa226b5c3550889 0x1f3a144c1b1035a 0x35b653087c701a6 0x144a6b5c1091ad5) (w 0x37c3b44d6f8aae 0x54c0ff4d7181b2 0xb6c0b8816d010a 0x35d6237884c9ae7)))) (q (q (q (w 0x5121efc3df0cc5 0x4400b4d7781b2 0x2d0a00bc00b002a 0x35e62fe8b4385c2) (w 0x19f268cc33f1a31 0x30026bdc0c5019e 0x20326bec43b067a 0x1414480480d865a)) (q (w 0x133c6ab4d7f8e92 0x3040a04d81898a 0x361620384fc9b07 0x326606380d51931) (w 0xcf468c867d1019 0x261c5ba480d867e 0x30f42964d198d82 0x2a6654c8528987b))) (q (q (w 0x361e40380cb0fc9 0x362640580cb0fd1 0x362e3fd80cb0fb1 0x23a228ecae10a39) (w 0x1cac51287590f42 0x21a438e8afe9b1b 0x25864b08ab68e3b 0x44608681111131)) (q (w 0x10ea6c7c58f0a51 0x10543c74d918726 0x114449e4d938812 0x32d26cac4250876) (w 0x107c2804c9f993e 0x3666267878e9b2f 0x13f26cdc4cf1b09 0x135c3c74d9d8772))))))) (q (q (q (q (q (q (w 0x1a845128c0089af 0x367e36d86e11316 0x32a61e6834f1951 0x368614b825f0509) (w 0x19126d1c6751a2d 0x2c225aec86116ba 0xe524d3c9a713aa 0xfc38049d59af6)) (q (w 0x113e227872e8e03 0x1fdc4e182ed1681 0x2c262fd80c10196 0x307a5a0c2030b55) (w 0x307e315826718e2 0x1462638c9271969 0x157a2bec57d03ae 0xc24427455d8aba))) (q (q (w 0x338a6d2c8110abf 0x1fc2671c3cd0e06 0x5543c74da785ce 0x36ae29588ec9b53) (w 0x2c326d6c01d0875 0x4c2586cd6b06aa 0x1e845664c2f985e 0x11043958a250eb2)) (q (w 0x2b361ac84b50b06 0x36be26184cd0f1d 0x1fea26bc4df09ad 0x164c53344df8936) (w 0x36926d8caf505c6 0x14426d2c49f0952 0x1d24387843b04ea 0xe469845119316)))) (q (q (q (w 0x4bc48b8445096a 0xe6212869b0e4e 0x14aa6d9c0c11649 0x10343c74db58aee) (w 0x36e61aa8cdc9b6f 0x249c35087211801 0x1c02600c6cf0daa 0x111448b82990792)) (q (w 0x32ac5b34701884a 0x125c24689ae9b77 0x243c2e58c9a9b7b 0x67a64dc79306a6) (w 0x1cdc58884f300c2 0x10ec38f898b0e12 0x342c35989430cfa 0x124c24784891806))) (q (q (w 0xd3c1fc8095084a 0x67e1858a6a80c3 0x1f02185c4130a01 0xafc4904d0b8322) (w 0x370620785c89b7f 0x1f1a6e1ca2b1241 0x2b143ed4dc58936 0xd6466e4dc79192)) (q (w 0xd346da4cdd86ba 0x2a7654e8b109b6b 0x9f412480230875 0x35326e4c9c91316) (w 0x1f4c48b4dcb8912 0x15dc28185288fa7 0x373e6d481869b9b 0x37464ec85d304fd))))) (q (q (q (q (w 0x374e469897309f5 0x374621d89cf1ba1 0x37560ec835d0e15 0x234c4588973157d) (w 0x31bc262878e9baf 0x37664a18c0298df 0x31ba6edc2bf02e1 0x22c44b98dd31bae)) (q (w 0x8240f64c6f91a6 0xdf26ebc2a903db 0x1845254ddd86aa 0x326a030c71b124e) (w 0x377450c4c9b8af2 0x1c9c395898b0e12 0xcb26eec33d084a 0xcfc19e8ddf8cfa))) (q (q (w 0x1122682c18f1a0a 0x11263a485110c42 0x2db424f85771421 0x112439387551496) (w 0x17e42128505067a 0x2f2a224c3530bfe 0xafc1048649160a 0x1a243d08921134a)) (q (w 0x1224247872f144a 0x129c3e9844305ee 0x36fa288c261084a 0x110c39786490d12) (w 0x13b449a4a11884a 0x127c33382f3160b 0x17e431785ff1422 0x22e045884496db)))) (q (q (q (w 0x278c2144bcb8f42 0x2bc436783451b7f 0x6f4282835b04fa 0x123c5ec4de184c2) (w 0x2f661308425031e 0x7946a0c1bb1a81 0x2f6415f831b0486 0x34e450e82f305ee)) (q (w 0x372436d86b70e4e 0x98421281030212 0x110a18dcde103a2 0x4940f14a5594aa) (w 0x16fc1ad81e70852 0x2f660e88261037a 0x35b43fb84730289 0x2ae469c4de38182))) (q (q (w 0x1646f2c2f303d2 0x27d40a08243063a 0x2f646f182e70fb6 0xc6c06080d301aa) (w 0x295407681030212 0x25421284a703a2 0x24e218dc26104e6 0x79c17b82030376)) (q (w 0x1adc02c8d3903d2 0x4246e481470db6 0x98421280ed0206 0x1bea101cde103a2) (w 0x372421d80010762 0x1b6c1ac84af1316 0x375414c870b14aa 0x10946f087db0406)))))) (q (q (q (q (q (w 0x7444b98261012a 0x80e0848dd48003 0x1fbc3f582e51709 0x7a412189f50646) (w 0x295436f84b90d0a 0x52407680590532 0x80c5ec87db028a 0x30406980d5018e)) (q (w 0xc6c4b981d10002 0x9f2000c261084a 0x80c17b8d4107e6 0x1c240e88d3917a6) (w 0x1cbc3958a770d12 0xd4c1308425143a 0x2e144508c768637 0xfce17282d505ce))) (q (q (w 0x249c4f18d4f0881 0x11c43e646fb925e 0x178c4e2898f107e 0xc8c18e8649045e) (w 0x24e62fc827b057e 0x1643fd81ab03d1 0x34c0608d8319fa 0xc7411789c48357)) (q (w 0x1f1c1738a5d18ef 0x34c0d587cd0f92 0x1bec35a86cf1272 0x7443858aaf01da) (w 0x109400083530636 0x613080950bf2 0x211c33583f30c91 0x178c30081470eea)))) (q (q (q (w 0x17e469a847119fa 0xcf44e841ab81da 0x2e24221431b837a 0xfce21286cf124e) (w 0x9cc23881ab1272 0xc6c46487db04c2 0x6ae1bc8261084a 0x1ffc335c2e70c91)) (q (w 0x17e469a85e30c02 0xb9c2998cc89273 0x232c3fd8aaf94fe 0x34c06085f91272) (w 0x35b455787dc9273 0x17e40d580c11272 0x353450e41ab84e6 0x34143678629124e))) (q (q (w 0x63e212827b031e 0x1c8450e8dcb0875 0x109436786d5124e 0x29dc1568d408c53) (w 0x1102156c7230e36 0x18ac6a685d7144a 0x124c21d82cd0912 0x19bc19686e9055a)) (q (w 0x9f410481bb0cfa 0x40c084818f0c52 0x1094130831b094e 0x9ec0f6827c831f) (w 0xbdc17d872f0d12 0x63c3e989170926 0x300a0c7c4a704c2 0x1b4c49387090d2a))))) (q (q (q (q (w 0x1102196c9430d9e 0x300c1a783eb171a 0x129c212814100b2 0x4244a180ed0182) (w 0x2862314c0950fb6 0x262c4938a590d2a 0x7ac35b86b50d7a 0x9e415f83230486)) (q (w 0x10940a08059065a 0xcf40de80c104c2 0x1a563008618865b 0x18a249cc4770fba) (w 0x2540768109065a 0x17e41bc84e91272 0x350416c432d887a 0x73c53b8689063a))) (q (q (w 0x295417982f70e5e 0x31c19687d3122e 0x10940d584a7031e 0x413080950c76) (w 0x2afc5c88860831f 0x178c30088cb1152 0x6ae2fc89730c32 0xab216cc2e7179d)) (q (w 0x9ec13e81bb1bbe 0xab613087230d12 0x8c191824303d5 0xab4124843b003a) (w 0x9846e486b705b2 0x1fdc30d87fe85b3 0x1924179896a865b 0xf2c19682e7063a)))) (q (q (q (w 0x124c244848f1a62 0x1b3c4938957143a 0x109416c81bd04fa 0x40c25382610bf2) (w 0x14dc53f42d98212 0xcb230dc7d50fba 0x1f4c24982f31a8e 0xb66253826105b2)) (q (w 0x345423988371389 0xbcc11787d301da 0xcb417389f5063a 0x186c16c80c101a6) (w 0x40c781ab094e 0x613080950bf2 0xac42aa8d2f0fc5 0x123c173864b1a62))) (q (q (w 0x124c1a687c70912 0x1b4c49382e9143a 0x1f3404a84250d9e 0x6ec124418f8fba) (w 0x63c67b827d055a 0x25421281030212 0x14dc30a897304c2 0x1f7430085f90faa)) (q (w 0x1f6a0c7c001054a 0x245c397868919ee 0x18544b984a7031e 0x18042fc87d50a6e) (w 0x63e00082a50fba 0xac42428ac91289 0x33240b686490f96 0x3046b682e70f9a))))))))) (q (q (q (q (q (q (q (q (w 0x14dc30a846d031e 0x180413985f90faa 0x63e00082a50fba 0x37746b580611431) (w 0xcf41fc895f19c6 0x185429987db0fc6 0x10f427484a708ee 0xde43008095084a)) (q (w 0x166c309852880c3 0x7fc4a28a650fda 0x17ac3188633077a 0x33843248d0702e2) (w 0x35b417380611ad2 0x9cc2fc80c1018e 0xa943ee86010f9a 0x1c2a030c18f0002))) (q (q (w 0x1c2a0d5c1cf06aa 0x14a429381c9069a 0xab618d87da8493 0x984212818f00c2) (w 0x5a2030c001054a 0x2f643ed402f805e 0x1094130820301aa 0x1c846d64169818e)) (q (w 0x7940f386d503c6 0x34e417b8d4104fa 0x2546e486db0d6e 0x63e6f081d104c2) (w 0x129c4b984fb0fb1 0x63c0818a55093e 0x1094130820302d2 0x2c643ed416983a2)))) (q (q (q (w 0x5a41a986fb0e8e 0x109400082a500c2 0x14dc23986148003 0x1ba43c340618c02) (w 0x245c33782f70e4e 0x98421281ab0fa6 0x6f406380d501a6 0x6f46514169867a)) (q (w 0x78e0348b5a831f 0x236216cc3fb16bd 0x1afc6df44858a66 0x6f428787510e8e) (w 0x25d22cdc2610a0a 0x17e46b6861b85ce 0x186c3e3462984e6 0x2afc2b9466f8926))) (q (q (w 0x191418882e50032 0x19bc3ec897312ea 0x17fc31787cd0bf2 0x19bc4b946e98faa) (w 0x1ba62fc86e913d6 0x1ba421282610559 0xab600087e90c52 0x22d448c82131331)) (q (w 0x27d4239831d106e 0x333c19681fb05ce 0x2df2196c2a50bf2 0x14f44fa85b98b72) (w 0x11cc41b88b50fee 0xa942fc81fb0c2e 0x202a196c32d0a2a 0xcb42f185ff0cd6))))) (q (q (q (q (w 0x31dc4fa432d8bf2 0x2174405862985ce 0x1ba615285f901a6 0x2e2c48c85990cc9) (w 0xb9c3ff87ef0f0f 0x25d249cc62f05ca 0x2abe49c896b8bf2 0x14f43fe85bd13e9)) (q (w 0xa942fc86171332 0x2df417387fc96fb 0x1ba455785150892 0x1126069832d06f2) (w 0x1c2c4b481071055 0x7443238213063a 0xd4c17389f504c2 0x17fc667885d1016))) (q (q (w 0x34c19684490bc6 0x112615285f9084a 0x25c2374c5550f05 0xcb619681fb0926) (w 0x19141a285550b35 0x239428281bd13b2 0xcb42f185ff199e 0xc6a196c5f9084a)) (q (w 0x6f4557c9d90ba6 0x2df61bc88e51342 0x2df20c7c18f11c9 0x37425bec32d084a) (w 0x1e1a5c6c33d037a 0xb9431788d91086 0x10944b582bf171a 0x210c48c8c7e8f0f)))) (q (q (q (w 0x185c2128b8d0a7a 0xb9415f82a50bf2 0x1e1c1bc851512d6 0x1e1e224832d16fa) (w 0x1e1c2ff818f199d 0x10941568449065a 0x24bc14a40018002 0xab61508d78831f)) (q (w 0x2d74433432d8f9e 0xb841508ab48893 0x2e7a5aec7cf0f0f 0x7ec239899f106e) (w 0x178c6804b7d854a 0x31de42b8b7c979f 0x187c29c84930891 0xb843f88863133e))) (q (q (w 0x2df42f18c7705ce 0x42fc8b5d054a 0x124c66487f08893 0x267e1528d7910ce) (w 0x21ac4d3c33d134d 0x21ea242c533090a 0x1cac3a487090eb2 0x287443dc5050e4e)) (q (w 0x1094433886914ea 0x2d0c50ec35306f2 0x185c212899f090a 0x12161528d350bf2) (w 0x121443b89a711c9 0x219a242c2a5084a 0xb9c17087f10926 0xa9469a8485133f)))))) (q (q (q (q (q (w 0x2d0e0768cfc890b 0x34625becbcf0909 0x10944348a1d1686 0xb8443b886b03a2) (w 0xcb4242860116fa 0x12163c08968865b 0xc42fc882f1389 0xc8c18e822f0bf2)) (q (w 0x1e061528d35133e 0x74438e4a1d979e 0x180450e82e110d6 0xcb40608b5d0f02) (w 0x25aa196c0010892 0x347c0fd8471133e 0x18ec19686510bfe 0x40c48b40018002))) (q (q (w 0x11266128b3a865b 0x2f2a38ec19d14e1 0x245c2f58621144a 0x129c2fc80ff1422) (w 0x9444e247818002 0xb9c521499f863e 0x1c743d6882f133e 0x221c39782f30d46)) (q (w 0x129c3c080ff122e 0x429b8a350bf2 0x4bc0f089a48f03 0x295439786a30d12) (w 0x3fc1308a1d922e 0x300a538c0d1084a 0x338c5868a9d1af6 0x21c44318a7500d6)))) (q (q (q (w 0xa84299809514e2 0x1e0423b898f0c2a 0x47c2fc8425087a 0x1e0625384e90002) (w 0x211c17388a1063d 0x18cc17987ff0f76 0x221c249819d0a22 0x3fc66980951422)) (q (w 0x318a288c0d1094e 0x297c4888a11833a 0x1e042884a5f833a 0x1ff254ec5f90002) (w 0x210c3dc881d167a 0xa8462d8a34961b 0x96c20e8d5e9687 0x1c7429c87ad0a32))) (q (q (w 0x24b434c85d310c6 0x3fc0e885c114aa 0x3fc48b872b0eb2 0x10f45a1886b125b) (w 0x2d0e274811f084a 0x245c2e98c650e55 0x220c0e880ff14aa 0x1e1c5aec42510d6)) (q (w 0x2a742fc84a71686 0x27623c0c0010f02 0xd0c21d4a9d8ba6 0x1b544e487210072) (w 0x6f44d24039934a 0x2d0e36d8d9f1392 0x2df606880ff1396 0x10940de831b0071))))) (q (q (q (q (w 0xe613080ff01a2 0x1a6218dc44f122d 0x784364812f0b46 0xbec14c89a5036e) (w 0x2df46cf8c0105ee 0x34421280ff04c2 0x168e29b8cb2889f 0x2abe0de833d155d)) (q (w 0x12bc2278de10071 0xe604a80d114e2 0x14dc2d18a3510cd 0x2f2e3c38866889f) (w 0x35fc5e9854319b9 0x1d743aa8a770e92 0x2ecc57d84af0a0a 0x2d7443481d101fe))) (q (q (w 0xa8429c886b1106 0x2f2c236898f0c2a 0xe42fc8425089e 0x29946c74afb812a) (w 0x18cc6648d0703fe 0xb9c3248ce10bd6 0xa84309882f14c2 0x29825e5c0c10bf2)) (q (w 0x3046b28bcf9782 0x17e45e58ae30196 0xa842998bce9797 0x17e45e5898f0c2a) (w 0xe4c57f4bcb8182 0x1e1c43180ff00d6 0x346257fcbcb0727 0x21ac43181d101fe)))) (q (q (q (w 0xb844d38b089797 0x3042128bcb0542 0x2c2415688689613 0x222443142ad8182) (w 0x2bfc156878710d6 0x1e0401c842515f6 0x17e428842ad8002 0x144615686010002)) (q (w 0x1094435892d16b9 0xb8442b4781894e 0x430087811113 0x2c3a288c511055a) (w 0x1e0607c84b9031a 0x13ea01cc0390001 0x20442368abf1b02 0x29843f88781125b))) (q (q (w 0x21a45e58d0105ce 0x178c212888910ce 0xbf43e94afb8c02 0x2bec0004aff8972) (w 0xe601c8511055a 0x269436a86a11725 0x29c45b688e5037a 0x1d343c142ad81fe)) (q (w 0x1446391871f0d12 0xab600080390559 0x2e7a57dc0ff16d9 0x2c2643b885d0542) (w 0x25ac17382e11485 0xab615680391612 0x23c2444c88910ed 0x1b3c2d1892f0c5a))))))) (q (q (q (q (q (q (w 0x6f455789a5116a 0x127c5ce88d711ca 0x3442fc842514e2 0x2df4179826101fe) (w 0x41568039012a 0x2d762fc866a961f 0x24bc4f1835d1521 0x12c41a1834510d6)) (q (w 0x365422786990792 0xe4c49e86d119a6 0x2d743f88a61031a 0x219c4348af71022) (w 0x1e1c31780950bf2 0xab401c80011612 0x2d0c14c42ad961e 0x22241c9c0ff04c2))) (q (q (w 0x7445ae880b0196 0x178c2ff8ccf113e 0x601c8001055a 0x192c34487490dd1) (w 0x1094221872f0e4e 0xa0465e87828073 0xe4e0688392855b 0x245c51287a117f9)) (q (w 0x84c48c46d1894e 0xb9c4fa8999063a 0x21b4170896a8dd3 0x1ba424988009113) (w 0x17e415286d111fe 0x1f7a44fc0011096 0x227c36888ff15f6 0x18ec36882af0002)))) (q (q (q (w 0x9d40f542af8002 0x1e8c3cd86bf0e1e 0x90c17980590cbe 0xb9c4fa831d0282) (w 0x152c06080d31002 0x2c9213ac5490a8e 0x9d4368c8db067a 0xa940fd84731156)) (q (w 0x129c2a48545084a 0x227e07f87de84eb 0xabc076800104ea 0x269c19e8db284eb) (w 0x15242a2842511b6 0x22ac239889e934f 0xa84170898f134e 0xabc000827510da))) (q (q (w 0x200406986d084eb 0x7ec23986e91156 0x15142fc8425054a 0x222400085491096) (w 0x9d447f80ff0fbe 0x7ea13ac001055e 0x304c4d242af88e2 0x1a6436786db025e)) (q (w 0x152c1308bfb0e1e 0x1f7c21280d10a92 0xabc44f4889855e 0x1b440608d78913f) (w 0xa844c7846d1156 0x23342a48545084a 0x1b44444886c8da3 0x413a88cd113e))))) (q (q (q (q (w 0x1464149865e84eb 0x1c9c3aa879b0886 0x348c4ca886c8da3 0x152c21284a70da2) (w 0x23fc2f185490a8e 0x222630088e70bfe 0x145c24f8cc31155 0x109469187550da2)) (q (w 0x145e2a485470a96 0x233428b878710d9 0x180447f88e71112 0x600082750bfe) (w 0x246213ac34b071d 0x28ac09745178ad6 0x21c45c888628a8f 0x16dc12446d190ce))) (q (q (w 0x2bcc31985030c8e 0x19ec13c8bbb0d8e 0x31c3448749063e 0xbdc17d81cf01aa) (w 0xe4397872705e6 0x129c48b87d314aa 0xe60de8261084a 0x145e4e085171331)) (q (w 0xd7c5dd858d0b8d 0x215431886330f1e 0xb9c3e5864906bf 0x234a2dbc493100e) (w 0x22c42db88899972 0x24a452545b78fca 0xd34158489f8702 0x3b40a18059113e)))) (q (q (q (w 0x13a4253803908ea 0x30419e8379087a 0x201c17385171216 0x21cc2128aaf01a6) (w 0x361201cc855053e 0xac4318878f07ba 0x1f2c01c88d30c92 0x2abc069880705ce)) (q (w 0x215404a84250b6e 0xe63f2829f10e6 0x1f4c67082f302bd 0x9242c5890b094e) (w 0x2eea1eec2e7084a 0x25a428bc31f1692 0x41c4138ce10ad6 0x124c40382e707ba))) (q (q (w 0xa7c439826110aa 0x22242f085dd0bb6 0xe0450f8a188b6f 0x2cec1ba834d0782) (w 0x4240a1805916a2 0x13a41ee847501da 0x30419e8261087a 0x22c455780d3100e)) (q (w 0xdd614f8873084a 0x92422185b519bd 0x209c6cd8da887bb 0x1d1c49383dd020e) (w 0x33840b685551482 0xb9c3e5837511a6 0xcf406080d3100e 0x17742db88b1155e)))))) (q (q (q (q (q (w 0x98404a84250072 0xe63f2829f10e6 0x16444f834f1805 0x3b408481431286) (w 0x13a4253847502d2 0x2abc060833d087a 0x209a0b4c4251162 0x25a41bac49f1656)) (q (w 0x16ec18f84fd05e6 0x215467085bd0ad6 0xc241ba43dd85ce 0x18bc4e08cc505e6) (w 0xf7446981691216 0x22c455780d3100e 0x18ec21280390a6a 0x1f9414f8873012a))) (q (q (w 0xdbc44c40398002 0x37c09e80d90bca 0x5a61738cc90272 0x2abc1bac0c11991) (w 0x201c17381691162 0xa7c43984250926 0xfce1f9827c87bb 0x209c403810701a6)) (q (w 0x22c44b98c6f02d2 0xa7c43981bd04c2 0x5a63f283dd11a6 0x3040698bc1100d) (w 0x10940b48aaf07bb 0x5a63f2829f10e6 0x724413817d00ad 0x5bc1798a2312a6)))) (q (q (q (w 0xee42b9821f0146 0x10ec4978337071a 0x226428886cf06de 0x4d406c855504fa) (w 0x30409c80df027a 0x201c1738cc90c96 0x98447684250926 0x1f9414f8873037a)) (q (w 0xf741f940a38002 0x25cc6378827020e 0x15041bc80a311a6 0x984476803902d2) (w 0x1f9414f8873037a 0x25c0ff40398002 0x28e0838afe812f 0xe6000803911c1))) (q (q (w 0x124c09cc66b100d 0x401c85e30bb2 0x2abc069813882d3 0x1764212816918de) (w 0x242c05188270bc6 0x98447680390c0a 0x43f2829f10e6 0x295201cc00111c2)) (q (w 0x192a09cc109039e 0x28c41389690426 0xb9c18e89f510aa 0x41308493100e) (w 0x24641098ce082d3 0x27d418e81691216 0x2154249880705ce 0x21ca0b4c0390002))))) (q (q (q (q (w 0xe400081690de2 0x201c65c8cc882d3 0x30406986051272 0x41c05183f31216) (w 0x31bc41388ed04c2 0x1f9446988b112e6 0xadc5dd43dd837a 0x27d418e8cc902da)) (q (w 0x304069880705ce 0x2e7c43983dd155e 0x442a842502d2 0x98405140398072) (w 0x401c88e082d3 0xade028852c8073 0x23da1eec5990cd9 0x2f6201cc0390002))) (q (q (w 0x3784101801f018e 0x21cc1ad826103a2 0x23dc3f28425053e 0x11d659889f487e7) (w 0x11d440380d31bc1 0x2ad4439447587e6 0xfce47083f308ea 0x2f5c26b819f1775)) (q (w 0x21540768107104e 0x1d642a18428833f 0x1b6c36f87490d0a 0x11d613081bd0a0a) (w 0x124c40387cb033d 0xa64083882718de 0x21cc13081d108ea 0x242c47087e5053e)))) (q (q (q (w 0x2d8469c419f87e6 0x215c17544d788ea 0x242c0cf84d710e6 0x67e42a88e107e6) (w 0x892175c4d711c1 0x1ad42ad89e3052a 0xc7c1218a290c3a 0x6f423a8d3905e6)) (q (w 0xa7c43984250a0a 0x12a46e9422583a2 0xa560838a55093e 0x240c3f2822511c1) (w 0x2e6a0cfc2eb033e 0xe40cf89b507e6 0x255c474419f8002 0x124c637422593c6))) (q (q (w 0x7441308295104e 0xb9c4038039084a 0x40cf82e110e6 0x1d1c58c88e0833f) (w 0xa561a984250df6 0x2c644ba87491429 0x242c47084250a0a 0x40cf8039052a)) (q (w 0x21cc14f8ab48073 0xe600087e50072 0x34c2128b8d11c1 0xb9c170880710e6) (w 0x40cf8039057e 0x1d244ef87828073 0x2a64296419f9392 0xbae13982a6852b)))))))) (q (q (q (q (q (q (q (w 0xfce01c811f0002 0x67c36d804f0639 0xe41f988e101a2 0xd7c4e1404f8002) (w 0x221a0cfc5350f96 0x67c664435f894e 0xfce08f80c11b0e 0x19418d849f1605)) (q (w 0x209c4698bf70f82 0x67c40387810926 0x215408f843d0a6a 0x401c83f301fe) (w 0x135e0e78d30833f 0x10ec65a81e90686 0x1a7c4c589270d0a 0x12d4257869b0d32))) (q (q (w 0x1f04032831b025e 0x109418f899f0486 0x3fc42a889711ee 0x29dc167850e8ae7) (w 0x1f4c39787470ba6 0x127c48b831b1306 0x37444c895d09fa 0x33842aa8cc901ca)) (q (w 0x223a167c0ff0ebe 0x1643e0864b0836 0x3fc669831b032e 0x19446787c08b6b) (w 0x126426b45b7823e 0x24bc493829b196a 0x12bc2db812f0d32 0x25a42da849f096a)))) (q (q (q (w 0xb3c4038781104e 0xbcc18a835f11a6 0x10f41f9819f0ae6 0x215444b88f7084a) (w 0x3fc4da88ed1162 0xe4000804f10e6 0x67c00088e0833f 0x13c43989b50062)) (q (w 0x25f448540318002 0x13c4398031033f 0xb8415340318002 0x370c099404f823e) (w 0xc845e68065032e 0x1e044138969009e 0x215416a82e5057e 0x21cc173880714c2))) (q (q (w 0xe4000803105c2 0xb9448c83dc809f 0x13c48542a79716 0x23b442a8031054e) (w 0x7441c940318002 0x23dc01c8873009f 0x2712167c001112e 0x15e4481831f04a6)) (q (w 0x1d6414d851905e6 0x1cbc39585d314ee 0x2154212891714aa 0xe407f85fd0002) (w 0x9342ca435f83a2 0x233c58187c11206 0x234c24f811f087a 0xe41af88e1094e))))) (q (q (q (q (w 0xb3c0cf82cf0002 0x13a0cfc0310002 0xe4018889711ee 0x40cf82e110e6) (w 0x2c00887168063 0x348c436404f802a 0xcf43a48bf8833f 0x127c27f88d2859f)) (q (w 0x2f4448b83e909de 0x1a6c38287270262 0xcf46c880c1059e 0x10f41bc8479084a) (w 0x238407f806b023e 0x2abc47042cf85c2 0xb3c43980d1084a 0x601880390002))) (q (q (w 0x7fa018c5690b91 0x11d469c40398ad6 0xd7e318864c859f 0x22a1c9c1c91b69) (w 0x16aa045c5eb0c42 0x18042d143dd8ede 0x1adc393803a87e7 0x34e436e8c8a8077)) (q (w 0x135e6a082788933 0x1402277ca270885 0x15bc325451988e2 0x53e23e814e8adf) (w 0xfb41e6857f162d 0x11f652d8b10879b 0x2a822b9c1b704f1 0x120c21a459581be)))) (q (q (q (w 0x4240d540bd817a 0x6ae2308c848213 0x285a21ac6031995 0x10ac64944838656) (w 0xd1e19383468b47 0x20a036c09500d9 0x132c3c840838012 0x16de1948d308b6b)) (q (w 0x113a2ddc3291a99 0x15142ae444f8c02 0x16f618486ec8abb 0x307a2f2c3ed1951) (w 0x6f4214466d85ee 0xece5f483b28853 0x1c02193c3271019 0x11942da46ed812a))) (q (q (w 0x1bee1738db08b6b 0x2ee2380c5f907e5 0xcf421d478180d6 0x1e46239861e8f07) (w 0xe2193c3270875 0xe6324864b0c66 0xbcc69c42db85b6 0x278c34284288fa7)) (q (w 0x215e2628d98901b 0x146a444c20b0b55 0x1a2c34c488f824a 0x227e0dd827c8d17) (w 0x3fc64f85d30e15 0x7446218ba29253 0x11f623e81ea9273 0x32324ccca8d0fa9)))))) (q (q (q (q (q (w 0x13be25c810709de 0x354a396c1d10e59 0x218a4d3c3530af2 0x295a4e0c7f701a6) (w 0x104c42b49c585da 0x1bc250ac50109f6 0x215c27e4a17853e 0x287e2fc8c569433)) (q (w 0x295e3ee80cb0ffd 0x1922530c4c509f5 0x222a546c5eb0bba 0x1d241564a918986) (w 0xf72156c1bd1392 0x18c443043dd987e 0x2a8615389749533 0x2abe03583f9182d))) (q (q (w 0x2bee1738c3505b5 0x24c0c583d70151 0x8be11781fe95ff 0x1b1a581c3f50b51) (w 0x1c4a160c2c1058a 0x110c43f842b0e62 0x1cc6131827a858b 0x7f42e083931325)) (q (w 0x129c07f892712ae 0xe4e55f894483fb 0x36e2584c25b0b8d 0xe161c283830676) (w 0x264c43f83cb0b0d 0x8ac48d43cb888e 0x8ae1e589930886 0x8aa0d1c1b70345)))) (q (q (q (w 0x68a115c92712ae 0x110a0d1c09504c2 0x161e25783cb8856 0x264e16d830515f5) (w 0x16c42d785611119 0x15863898d4307ea 0x223617d81cb1445 0x153a052c08d0149)) (q (w 0x272467a4afb84c2 0x2c5e15287e8961f 0x8460968a2b0421 0x2724493894f04f5) (w 0x253e096869b0d32 0x62a515c6a11421 0x24457f818309c2 0x138607f871c8123))) (q (q (w 0x19e3e080671161 0x2bfe0f781f1061d 0x6617289190031 0x6448c856b0dcd) (w 0x41c3964b258bfe 0x41c07f87c88e5b 0x1a2400f8cf49663 0x166c65787510d7e)) (q (w 0x7e0e88261037a 0x223a2cdcaad0705 0x1c2e38582990ba2 0x223e0d9885b108d) (w 0x2ab649485d50e15 0x2dd25a1c4c31989 0x2e2c01c4b5d83a2 0x2d861848ce68073))))) (q (q (q (q (w 0x2ab24a7c0f9129d 0x2db60e88aad81fe 0x2df60e883531559 0x17fc4ba801910c1) (w 0x112c3c048618c5e 0x25d62e086988897 0x2ba5c6c2fd1271 0x2e2a057c6bf03a2)) (q (w 0x41c4434b9384a6 0xbdc26b4b9b85fa 0x135e13089f1065a 0x9e44f886f91a81) (w 0x2ff4130832d09ae 0xca4195844089af 0x1be61708da68657 0x17363c985cd1935))) (q (q (w 0x8923c9c2431749 0x2fb4417422583a2 0xcac19680fc973b 0x2a960318aa481fb) (w 0x25b62bd835912d9 0x1104221803d0b6d 0xb161a782c4807b 0x19f247ac10311e9)) (q (w 0x25125cfc0cd0186 0x13345484bb98826 0x2c8e1268b229523 0x29a162c2c5088d) (w 0x2c9463f4bcb877a 0x2bc42ea89d8979f 0x11525f4c1bd067a 0x3440964bf98bbe)))) (q (q (q (w 0x300629b852697fb 0x3522437c1cb10dd 0x155c2d54c13812a 0x21bc5d08298982f) (w 0x307e13080c3019a 0x309617d81d71b75 0x29262948a490a4d 0x2e1461ac2d11775)) (q (w 0x24225c2ca1b1652 0x310e413800114a2 0x1a843908a251af9 0x134464b4c57884a) (w 0x6ec19f89d098b7 0x8b611a822c98c7 0x21a2632c15706ed 0x2bf2637ca75195a))) (q (q (w 0xb943254c77867a 0x44324c7f8ad6 0x324e00088c2990b 0x2fca583c33d160d) (w 0x2dc0b14bf3867a 0x155433f40b782de 0x262c3a4864b0876 0x7ce03281f282c7)) (q (w 0x30a264dc0011075 0x6f46194c9f8002 0x32a62fc8d0c9947 0x934656cd2b11c1) (w 0x104c03482bf1206 0x1e3c3e088b103ba 0x13043f68cff1952 0x21cc0eec46509f6))))))) (q (q (q (q (w 0x33fc6ab84151952 0x119427d84c10fda 0x32bc6c981dc995f 0x119467f84fb0982) (w 0x131c67741dd9952 0x77650b81dc995f 0x2fe24b3c5d912cd 0x32a43c74bf98bb2)) (q (w 0x214c2328b2f157e 0x132c08d41dd83ba 0x18244c684551967 0x32cc22d498d88c2) (w 0x1e3c30184551967 0x2cbc1b681dd073e 0x26446264cbd88c2 0x31364ae8011098e))) (q (q (w 0x1184597836d197a 0xea642983a8997b 0xdb465e8c4d0665 0xdb62308b2f0752) (w 0xea666a82ad0db5 0x19125d6c5e31759 0x19165d68967137a 0xdb62308abf06d9)) (q (w 0x46a4b3c0150016 0x11fc2724c4d800a 0x197223fc45708b6 0x221265ec4ab0afe) (w 0x2ab2442c59706e2 0x2aa665c1d906ba 0x2b0266ec41d04b2 0x155c28288ad0af2)))) (q (q (q (w 0x339e15288729583 0x562677c2e512d1 0x15ca0acc63305aa 0xccc22a4573858e) (w 0xfdc5d54d018662 0x2eae25385cc87ef 0x2432682c4711671 0x208c4314d0781ea)) (q (w 0x17443c14d1994ea 0x6cc2964d3197d2 0x18241b58d35835e 0x10d464d4d479076) (w 0x1e4629c8790886b 0x2d72073c2df01cd 0x3c61e4125824a 0x12f20d7c1b3035e))) (q (q (w 0xd441be44bd92f6 0x31c47e43c7878e 0x26c6ba837691fb 0x132c0c5845707c2) (w 0x26e0fa800f08ca 0x263c4bdc49110b1 0x2154152860308d6 0x1454179809b107e)) (w 0x3c0098741101e 0x34e43e6800912b6 0x137 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2072663),(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,981897982155915292),(12,9408979023553701060770),(15,59380540940341),(16,1035941177416278159),(20,9002839869819446263945),(21,8744801644813093511366),(22,103364630364293),(23,6936718951975306297477),(24,9335137996364538552496),(26,13134644792563942072373),(28,1139544862317985954),(29,1873545279245156359),(30,56826647007791321735487001621160362056),(32,99512312578073),(35,1121523315976626377),(38,792725353370058887),(39,981897982156275784),(41,1121523315909402777),(45,1261055726097432583),(48,1121530463137636505),(51,1117002668414541833),(54,21761550277852453192908804),(59,7674750854955835465861),(65,6862968002277859770501),(68,65894021045722573658275973),(69,945862059296734858826667008094),(72,42207532655818064223487422192606650504),(74,67),(75,6862963503626974257287),(77,93697765122619834529726488),(81,69824827244575),(82,7674561686727914750087),(87,15976492714780099649589),(88,10404368998033204142103),(89,124824616366432827151122451),(90,972878684850643080),(91,65893393982525407459713164),(93,12987016787982039588881),(94,14363025563),(95,968373436022988947),(107,26296571781038489540403204),(115,6973684494967648698500),(117,98966516703367),(119,14647975838707079176217),(121,1540278906014343187),(122,9408961006405741690977),(126,15090976935049859096580),(132,391858252457328647),(136,1116980129031184516),(139,1117010915759415428),(140,74357461301979076927676551),(146,1400676115739762761),(148,4685644149102332813320),(156,423386199231971335),(166,9408924972659309617328),(167,10404391531424638009371),(171,9076798002144061571207),(172,9334908288042517389459),(173,16980271292),(174,26297162171447533184950280),(175,1085498917742166204),(176,116010960257179),(177,15385724071540362346516),(180,69824827269151),(181,67101360449850463841599636),(188,28412044382406501225152534),(199,1860040527677186086),(207,15385395272484083482706),(209,6287809446716622969688732872097796),(210,140202833805527),(211,1040449724912705683),(212,162736915136548),(213,1040455223679312073),(215,9076843046386605293731),(224,1121523314164293729),(226,828761848849604741),(227,11544076420),(230,262474420603587145679784525828),(237,9408924972109419585698),(238,139103322169497),(241,1477242805083996177),(246,37480611392548597034950684),(249,1261024939771871249),(252,262463237744553761984097738756),(253,1139547611432943769),(254,124830151204862002941583385),(255,102266259734690),(257,463918595878305799),(264,2213847997219260776468),(266,9002839869819446263940),(267,13134644792563942072388),(268,1098981675722277045),(272,122408425186410819356295234),(273,1612345298225864751),(274,1860056472676524126),(275,153933775577093),(277,68623971425745345577507974570825662468),(278,12349464743),(279,860289795288826018),(283,1387177408666705956),(290,1783483730447704081),(292,4990062092083231716573771790172182),(312,102266662445202),(314,70125372302027993497272452),(321,846777897163456660),(324,1098979476296196244),(326,1139511872942522516),(328,119688342092277903713206338),(330,628947897750361596845895303334),(334,8523364151435908554902),(339,1148557008704086178),(342,1878140139612839956),(343,1139547611433017497),(344,5132058769976568396451933037494434),(346,34156213174253781957345348),(347,74357498236005667501695111),(348,534855084371945943980223701127),(349,99516339667092),(350,1261055727976579097),(352,14905446626656480772125),(354,484618917284410936155224662267531169546244),(357,32038784983802034472189980),(359,56631627333685),(363,140202833739935),(364,1477234008990973969),(365,9335151512108940935325),(372,3481969),(373,136351858229301),(375,1603338098971279413),(376,1135011022027219100),(383,14462814841979846115358),(389,132506252411085),(390,7674768869354344947848),(393,1261037034399776776),(397,3468379712770348843016),(402,80273342496835),(403,4650168179016292022388587880266707807475220486),(405,188022797295683),(406,188022797295635),(407,13423386756),(408,896305396087570564),(409,950348591616016516),(410,124804368744580),(419,30225949719762040749342724),(420,1013428127551529110),(421,13691822212),(429,1337638915230441525),(431,1139544861982810300),(432,12027736546106405347334),(433,15053002578593220976646),(436,9076798003793396162710),(438,9335065929424181543044),(442,1139542659737821205),(443,1035941177416278150),(450,3657466509065925752195006043365936717879115780),(453,9408974517204690936015),(457,68010121106629811141541912),(458,15053020595190753755202),(460,923326993851793540),(462,11678310551),(463,932334193106534532),(465,103915996954653),(466,986377388634980484),(467,972878685790216327),(468,76469244018512719029411860),(471,37480722203630075017445425),(473,59152937974807478921969944492704645156),(475,1950128460190179353),(483,108210962383546307593183300),(485,1540282755714834454),(486,4685981949314176983088),(488,139105000169653),(489,75264192569184845055852696),(494,34156213174253778937184276),(495,9408965512753544028359),(499,14093884496543895789647),(503,123314603042287727034376258),(505,1121530463137833161),(507,13577312605488041173069),(514,7969898764532966408327),(517,8892371093253319286929),(532,108209781791927237704302596),(537,15101313105),(538,1139547610023395491),(548,609138741206458775317889220742),(549,26296830039971216601849876),(550,138546787033125),(551,9187577554023517782068),(552,2793753),(553,136905640345637),(555,999917878962077846),(558,1144046262788145326),(570,170980971159605),(574,34155733401263733253373960),(575,5152341173534668555024111376777366),(577,3911083585281550499844),(578,76471605575623301466964127),(579,2287567419519688425480),(581,1144034165945630846),(588,4685981958111276548149),(606,2150173131189928875084353894891550),(607,17614218290707897049534109230584676396),(619,63477574150430098133384254892620087349),(623,123155772317792),(624,1261061227816362001),(631,572004986935099423),(632,16912253025),(635,9371954918370355814558),(643,262474119626695511910847709250),(644,1884387),(648,1535786853339668500),(651,619042864433931441464321237149),(652,136904298856601),(654,1724939137335214118),(655,1261021641035636744),(656,9408961004756541432034),(657,103915996545052),(658,1013428677844271263),(661,1071984270166769830),(663,1085491219885858953),(673,195719848542213),(675,1391626030229389320),(678,1860056472676524133),(679,1387164214594281522),(680,563012082741321781),(681,119996218070688392208875524),(686,309519165997544756919495245870),(687,1148555360644874399),(688,65804250032558405567460275649654571066),(690,13429788193594314162225),(691,13429788191944442740780),(695,139101979771053),(696,138554573168812),(697,1387177408264028205),(698,138554371571884),(702,1612350795918622767),(707,1540300897656692758),(708,1148555359906750654),(714,846763051877277829),(717,24181209932196912868540424),(718,131957436235919),(719,12081062043),(721,1540281106178498585),(723,75264118746180302954217619),(730,69823768085953089964859545),(731,262474119257666047147497807878),(732,9408947495606993428642),(733,32039855025574245369946130),(734,77078097884006441846825117),(735,572013784303312944),(736,1860038328989302806),(742,4685981958111276752969),(747,1927607717301207090),(754,4685981949314176983048),(762,69823657410009289765077124),(773,14130777969297078075414),(774,1013428127618637983),(781,140204713083037),(782,3984951637362918866980),(783,136904768684216),(787,1860055372158091323),(788,1139544858492682397),(790,170431214927894),(796,1144052860663316666),(802,9335115469570778382486),(805,16980476092),(807,1387141674538803225),(809,87046828197108484634017816),(820,140203706269886),(821,139105000128669),(822,572017632392921147),(823,9408979022448215990296),(824,2810165),(825,1769950938648330244),(826,1787965337157812228),(827,1337586683192983560),(828,1135026966690889852),(829,1823994134176776196),(830,1842008532686258180),(831,1603340847750471748),(832,896264158159601689),(833,1396185706023608345),(834,3481897),(835,170427859386390),(836,3547445),(837,154484739457046),(838,124826092160020613624643610),(839,1112492474403037348),(840,3514641),(841,307042983687519092713074475052),(842,1121530463137759416),(846,1148557007630352543),(848,3514649),(849,3547417),(851,1148557008100319422),(852,3318043),(853,923324245609709713),(854,1121523315305422983),(857,3350817),(860,1337631218984419376),(861,2433305),(863,3547433),(864,12618036865013211799574),(865,1783483730447679532),(866,14942340130748496445506),(867,1819512527466643500),(868,1842030525603495980),(869,33853833920188962826453008),(872,75262421483539303261339700),(875,13422338053),(876,314473646385412919117069566022),(878,3137847),(881,38388006967746292265304095),(882,218259904036963),(883,1148557009912430780),(884,9408979022450364006557),(886,6937351638104046678688929251737604),(887,14020097521898996146236),(888,16980050101),(889,38085074311364760144543774),(890,74357719596934552016502918),(891,3252551),(892,139100904914972),(893,77077913376015167102664861),(894,1771058585455820980232),(895,80273342496875),(896,1139547610426384585),(899,3023177),(900,3481929),(901,3800421130838011592726),(903,1878068121400131634),(904,1945622115810689074),(905,14610298737421724516418),(906,80273342496868),(907,900800198816596040),(908,1134987379439861884),(910,1261061223655587857),(912,3514709),(914,163281033789465),(916,3137879),(918,3800421137436625059871),(920,1387141674538803220),(921,1143994578694602878),(924,16912711777),(925,170430141284371),(926,1080944183911415920),(928,963850593599782998),(929,1035908187637710950),(930,684627416702812184),(932,3416421),(933,14056927951404959326309),(934,3481957),(937,4058747622506614882342),(939,3449191),(940,3481959),(943,139102919237789),(945,61147003104704680988997221355635703874),(947,1396149423549333526),(948,1008886589873487968),(949,13577366650332836921392),(952,162739599491108),(953,1477236208484032582),(954,972878684850667653),(957,1860053722890649650),(958,810728206269186100),(959,657604719426961424),(960,1261055729318699028),(961,1531279404146696212),(962,9408970012502665863330),(963,16980582581),(964,51177427936563469212387987540404125700),(966,3416445),(967,136354073264332),(968,1121528811856789657),(969,12616982577),(971,1724940786938282032),(972,1337628469735735332),(980,12617973809),(981,89469698233523134475403281),(983,1121514518205628597),(984,563012082606768181),(990,7969822186296669511815),(997,139104395829405),(1000,1144046262788145329),(1001,170437120942133),(1008,1842008534095642628),(1014,15101264079),(1018,210560637878294),(1025,3800484182883270164497),(1030,128463605808585524415709188),(1034,711649014467035166),(1041,1477224663142137881),(1046,12349472829),(1049,12618144960201368461391),(1050,42208100642531451327920472706434441371),(1052,1148557009912266936),(1054,1148554810352263352),(1056,1148550408748392593),(1058,9187550532977523703905),(1060,9187577554024458166456),(1062,1013431976446206097),(1063,1148555360644874430),(1065,123709488226505),(1067,1117016417612955807),(1069,1148554810352263394),(1072,9408979025203169951906),(1079,32038969451238373051219972),(1085,12654930360857547841604),(1087,983027757818548728225922727940),(1089,8855473082259450224692),(1090,9408884439714182652111),(1091,572008835561537558),(1092,13577312605485356417069),(1093,1080983771162443888),(1094,170432825565231),(1095,1148554810351706214),(1096,140200082014383),(1098,170428463259667),(1100,136349240836228),(1102,1112492474403037317),(1103,1387137825643855877),(1104,102266460979345),(1110,14093884498193834369118),(1119,119989097659022580941733892),(1127,9150598492536249188497),(1134,1612356293946564646),(1140,115465624213973144219402278),(1146,1787976885251268612),(1148,1612345298024652847),(1150,1787965339506745350),(1152,195719848542285),(1159,12618036868861838114889),(1160,2892057),(1161,1720444885033271358),(1162,1720444885033271327),(1163,188022797295638),(1164,140200551743650),(1165,1720444882952806462),(1166,9408924972660920205478),(1167,28412966809682178847457288),(1168,169328817643545),(1169,1098977826827378841),(1170,9408812373322977894601),(1171,3383639),(1172,3800421137436423536665),(1173,1481735960290443286),(1174,9187491969136513679390),(1175,3383607),(1176,828761848245624980),(1177,2287634973514098982932),(1178,279252316102795286),(1179,314468809833471633322033012780),(1180,4685981958111746310166),(1181,1071984270166614182),(1182,1261055726567235604),(1183,14093884498193834369086),(1184,140203706269907),(1185,1842008535035191302),(1186,981897982155882520),(1187,154487692648470),(1188,232759024547822918320613670929),(1189,1544804497485185046),(1190,8302039248048467902494),(1191,232759023736076107085248667668),(1192,170428463489046),(1193,1396163717401845791),(1194,9408839395470833500310),(1195,3383679),(1196,3137917),(1197,689133764974657566),(1198,1013429776953188487),(1199,8523538463),(1200,13614260143428863828028),(1201,11363464594523139842073),(1202,828761848111423633),(1203,76472860107361394691244233),(1204,105014904504479),(1205,140204713124028),(1206,13208377720165559361615),(1207,1121515614495309896),(1208,119307280056392),(1209,119303454654488),(1210,1265563178176397334),(1211,77078208586997683032219838),(1212,75264635254997319425065032),(1213,16912769121),(1214,17114833077),(1215,1139547610493419735),(1216,140202833805471),(1217,1860038328989499417),(1218,1148555360443490463),(1219,2941271),(1220,2548021),(1221,3416405),(1222,4685793756448725631185182759469190),(1223,1139547611432943800),(1224,999917878961578119),(1225,9335151512108135604381),(1226,16980590773),(1227,9335178535357113548962),(1228,900805697582202901),(1229,38388006967746293205008422),(1230,1121528812863561912),(1231,9335151484072333951121),(1232,139651399532613),(1233,132506252411081),(1234,169328347742233),(1235,13208440776058034905161),(1236,136905774579798),(1237,38388006967746293205024816),(1238,136905640345652),(1239,262470492037476332793191841836),(1240,1121530462735098040),(1241,9002983995453284728904),(1242,16980549684),(1243,134703596765236),(1244,9002857885867424587923),(1245,140200082014367),(1246,9076901584935490994326),(1247,1148541610709139598),(1248,900818891990171669),(1249,139104999612573),(1250,139100368904340),(1251,105015844151461),(1252,3416373),(1253,1396163717401845785),(1254,109961364504585),(1255,2793781),(1256,3025572302003441532948),(1257,119307279974472),(1258,262470492037476332790977044486),(1259,196268329041940),(1260,3726683700737352171540),(1261,1008925626965622871),(1262,138548666441752),(1263,16980082797),(1264,77078356133924276226678990),(1265,3383655),(1266,2941285),(1267,1720444883154198590),(1268,1878038432035807252),(1269,1148554810553467064),(1270,7969700589106730524808),(1271,1860038328989302809),(1272,170430141186055),(1273,968358042658701342),(1274,139100570386589),(1275,41543425797410182436457300083856261254),(1276,38388006967745191814332452),(1277,7969898764532966408337),(1278,38388007008281438160666684),(1279,169328817643556),(1280,103366442475687),(1281,2531625),(1282,1148555360645005502),(1283,7969898764533234868357),(1284,1116979029519540358),(1285,3468379733113394372630),(1286,3449161),(1287,138554572144737),(1288,1261061223655571473),(1289,4686022485557972975654),(1290,1117025213840294047),(1291,16980025497),(1292,1117016416606322847),(1293,132503500660909),(1294,232759024547732856223670910996),(1295,1148557009912398040),(1296,9224371956382669463709),(1297,170428463489062),(1298,3514711),(1299,2810167),(1300,1333121018596032550),(1301,1932097568133775377),(1302,139099966333085),(1303,1540278906014556182),(1304,1121531007590998040),(1305,77078245480486929828659406),(1306,136905708339381),(1307,11879637126),(1308,77078097771412606093090966),(1309,4686022485557167570975),(1310,4686035998005518450719),(1311,85772108308504),(1312,1603340847750348853),(1313,98966516277300),(1314,170980367065110),(1315,11678310534),(1316,9076870068535266394286),(1317,188022797295686),(1318,1148555905367113890),(1319,828761847909613584),(1320,69827377684511),(1321,1603340847750209572),(1322,3468379744108309430294),(1323,1035913686403563541),(1324,3514697),(1325,2695465),(1326,828759099332354205),(1327,4169401061500937994257),(1328,123709756735647),(1329,117653515968549),(1330,12617900199),(1331,9298244511517264707756),(1332,1855551773537509429),(1333,8191210155471250104470),(1334,1080973870121197640),(1335,136904298971289),(1336,51682885410841),(1337,1477220814650114073),(1338,109963242938420),(1339,3547447),(1340,153933775577095),(1341,12101573072442572193817),(1342,846779544954445964),(1343,1121530463204991160),(1344,1148557009711120574),(1345,136903627546777),(1346,132506252460177),(1347,13209264933140576059430),(1348,114861087508179586625601596),(1349,103915996954786),(1350,16980402364),(1351,2924841),(1352,9408920465212465315952),(1353,1387137825643986969),(1354,571986291881926681),(1355,198092471764557110219083251720),(1356,1139544862251245772),(1357,1396172513494687769),(1358,3726611635445591998484),(1359,900799097895395409),(1360,1148557009576845474),(1361,109961632555080),(1362,1261037034869563397),(1363,1333121018595950600),(1364,1265538985632194585),(1365,7674638263315883761806),(1366,463918595072901145),(1367,34155733495842073133391892),(1368,1121499673456427156),(1369,1085498367650930864),(1370,139100838887605),(1371,14020088513050473963580),(1372,2548009),(1373,1134993975838171159),(1374,14020088513050473570349),(1375,123709555318985),(1376,4686036006804967432286),(1377,4686022496006420807727),(1378,136904768757913),(1379,9372067513305284984928),(1380,8523404687681248616600),(1381,1333105625097617433),(1382,4685936913318104653886),(1383,67707852686166665206702105),(1384,855785096418181265),(1385,1148521271421845649),(1386,74356907868128919269482655),(1387,9076798002144061571143),(1388,846777897163399316),(1389,14093884496544566927454),(1390,38387564232372776082063408),(1391,38388006967750141026107440),(1392,3137895),(1393,1121530463808970936),(1394,846771848238760081),(1395,1080995314960629904),(1396,1121520016703291573),(1397,74357239914028594649227462),(1398,9076811514592278274246),(1399,2810153),(1400,30528992813381748808515604),(1401,1603336999258267693),(1402,103915527094429),(1403,1148555360443572383),(1404,6641476447009623318580),(1405,169331569164341),(1406,508966136420270097),(1407,139650795937950),(1408,9408956492909435797708),(1409,13577312605488510771273),(1410,3579096226352670646294),(1411,3984951637364596850696),(1412,1085498367650955409),(1413,15237474527328594370598),(1414,828717309031055376),(1415,1878056573507878932),(1416,12101573072442572177416),(1417,34156213174254881468710950),(1418,2576175538829649066685521377902640),(1419,1144051206965936152),(1420,1603338098971320373),(1421,38388006967746293204910118),(1422,1720444885033213983),(1423,314470019238996675755539480598),(1424,1148550408480137378),(1425,1333127614524760081),(1426,9408979025202968518818),(1427,1139547609419415733),(1428,1085470876638658719),(1429,423386197889818655),(1430,1085491219751690447),(1431,123709756735703),(1432,86871619854359),(1433,28412966854740717995286536),(1434,1540278906820018195),(1435,9372081014208897974367),(1436,1121528813870317752),(1437,9076843046387410583686),(1438,828751402549616785),(1439,170428396429350),(1440,13577312605488510509093),(1441,9408965510005369086171),(1442,132503769120913),(1443,1062963875027189829),(1444,75564874335441879278280861),(1445,16644276349),(1446,846777897163235461),(1447,846779544954445972),(1448,9076843046387410083975),(1449,855771350442295391),(1450,38388006967746292735410224),(1451,9408911461310067622054),(1452,1022420481855627428),(1453,12101573059248096681992),(1454,1612345298226176073),(1455,1477224663142137873),(1456,140203907473567),(1457,12348547133),(1458,7674750854955969683591),(1459,1612349146651205670),(1460,139104932790453),(1461,117658348609669),(1462,56630687875097),(1463,9408961008054606307512),(1464,846767450192248965),(1465,77078245480485829981446353),(1466,13208332683068834390054),(1467,170432557203494),(1468,314474553079809151437581451295),(1469,1080947483116707864),(1470,56630687899673),(1471,1135039057157390385),(1472,1080973871395962929),(1473,131951059828785),(1474,1085468677414076575),(1475,12544155305428878786569),(1476,15101263967),(1477,139100905914530),(1478,4685981958111746056214),(1479,1720444885033402430),(1480,1121528813467541688),(1481,1139543209560907938),(1482,138554572505200),(1483,138551887888453),(1484,13577312604388260708369),(1485,69825297309727),(1486,1098981675520778292),(1487,15089733919008555704326),(1488,1787965337627713540),(1489,1612358493171146853),(1490,12617908287),(1491,139104597016763),(1492,138552827191382),(1493,4685981958111478079561),(1494,1130522268155822230),(1495,614081131044552415654418989201),(1496,1396149972701011993),(1497,196819964190821),(1498,140204712845471),(1499,11879620740),(1500,72846082648514208631816216),(1501,132503634845858),(1502,1117015317564457119),(1503,119860593524836),(1504,139104328327316),(1505,15053106172379766816834),(1506,1139531116677685405),(1507,140204444549301),(1508,3023129),(1509,8744693552372574724238),(1510,136351925542928),(1511,631425893781221133866136699042),(1512,1477236208484032537),(1513,170430141087763),(1514,12752224305),(1515,140200350449823),(1516,21103644623549702685716332096241319940),(1517,6494033123002691993736),(1518,7969961814929628668051),(1519,1261048029985841174),(1520,16913465441),(1521,1603340847749963781),(1522,104465954152605),(1523,9408961008054606168217),(1524,454917443333562388),(1525,1396143375564267558),(1526,1098981675520925859),(1527,1612345298024325127),(1528,9408924972660920287408),(1529,1603340847884836937),(1530,1144031963700273247),(1531,626470506219228777598032273553),(1532,1103503968993730758),(1533,227056332455986),(1534,1261037034869563414),(1535,123709957939353),(1536,75264709141078651300290758),(1537,1837526928593633346),(1538,572024229797994543),(1539,1603336999258365988),(1540,72543851193610551338541168),(1541,14020088513049668231213),(1542,12101501004952929615880),(1543,1080973868241920017),(1544,1333121018260299781),(1545,4612163442870050668548),(1546,1771049578256566222856),(1547,13577366650333441073200),(1548,8560262142083645120710),(1549,1144011620587798544),(1550,139654889193569),(1551,8052884167513039545320817406713877),(1552,1396143374825938969),(1553,24181209923189714016477192),(1554,4686022494356817879087),(1555,1819512526996881452),(1556,981902380337037398),(1557,9408947495606255190178),(1558,197365558722568),(1559,24181209923189713613799432),(1560,1333091880531075089),(1561,463926291520061448),(1562,1085471426193268898),(1563,162734633418760),(1564,132503903371409),(1565,196819494412367),(1567,1878060425019826196),(1568,1098979476296196124),(1569,136350046085207),(1570,138553900974177),(1571,12147990681),(1572,9076798001593969721415),(1573,9408852905719624155286),(1574,711652314142883973),(1575,1720444885033402462),(1576,1121531563521802421),(1577,136905708208309),(1578,923341288241266833),(1579,1062184593451138331420399943700),(1580,963857187447447575),(1581,9408852888673972379805),(1582,1144046262788169902),(1583,1396172512689307655),(1584,421967749342159459622477478531062644752388),(1585,3025594820001578254341),(1586,4990042282019735149658621567631559),(1587,981886983952621719),(1588,9261373532570816012438),(1589,12986944728737324933137),(1590,132506252460237),(1591,107606942632491007812730900),(1592,1860034480363323417),(1593,14093884491595489370191),(1594,7969898764534845481093),(1595,508966138299359249),(1596,1148550411634221218),(1597,1035941177416278153),(1598,7969961814927749578899),(1599,16980517037),(1600,63778253305456582278062212),(1601,609136927227361476624417734793),(1602,139102583685172),(1603,7969822189595405648007),(1604,13208377720165357969481),(1605,14093884491596093440062),(1606,1396185709312000031),(1607,972878684850651271),(1608,140200350515359),(1609,16980574422),(1610,2576128491667288936085707345477676),(1611,9408839377875090268317),(1612,262463237744585288282276012038),(1614,846778996876394641),(1615,1139530566855147724),(1616,76473782561672414241456300),(1617,463926291520200712),(1618,7010609527006506008721),(1619,12101573059248096747537),(1620,139104932782233),(1621,1616862093402554430),(1622,1116925696493879304),(1623,1013428677844263057),(1624,1085491220154343625),(1625,40878324964733532166222064294311379078),(1626,1540278906820018201),(1627,846777897163382932),(1628,132506252288153),(1629,1121499673456427141),(1630,14093884491595690663998),(1631,13208332681418627137543),(1632,16108069005),(1633,136904298971337),(1634,1148555360108077278),(1635,1080994215314563220),(1636,1139542659737821332),(1637,56630687506439),(1638,14093884489946423287870),(1639,136905774579814),(1640,1148548761964372158),(1641,423386195876323348),(1642,1396185707030241305),(1643,1008926177124515936),(1644,1333105625097601049),(1645,8523368657784919343254),(1646,8892235962170593083528),(1647,15101198431),(1648,16980476061),(1649,38387564173822132568531012),(1650,1148548761964232863),(1651,101716906418228),(1652,828759100137685149),(1653,15238406781248626540566),(1654,7969840202894403616901),(1655,1139515721770090655),(1656,15976740414958627766294),(1657,2924853),(1658,1387164214124494868),(1659,169331569106964),(1660,9076770979996205965462),(1661,9187491959788853706900),(1662,1121520012542263444),(1663,123709488234649),(1664,609133602681357510002217107588),(1665,9187325324955051303060),(1666,9187564043226247004313),(1667,623997044324473766311457947745),(1668,13577312605488510918735),(1669,1116971874639929369),(1670,136905573982361),(1671,1400686560898859058),(1672,1121530463204991192),(1673,1121530463137759433),(1674,1121515064739938452),(1675,119687567288493311217205314),(1676,12101964931240355594265),(1677,12618144951404268347417),(1678,1616832403098599449),(1679,684616420914790424),(1680,13171439194919468965932),(1681,1878068121400131637),(1682,1135006622168350748),(1683,1121530463808970968),(1684,32040113239455028809351172),(1685,454896551270416392),(1686,1333121018596032520),(1687,1657386792527716423),(1688,1531279403542552596),(1689,162734633517064),(1690,1108013067185733795),(1691,2287634983410441830420),(1692,170431215026229),(1693,227056533954661),(1694,1720444884026638395),(1695,210015244501051),(1696,6287861445940965769256792995545094),(1697,1783487581959700529),(1698,1783494179029631042),(1699,1044962120633180246),(1700,37782842924017844161134596),(1701,846776246755074196),(1704,1477228511432835079),(1705,196819964190790),(1706,12027628456416746201094),(1707,981897982156111924),(1708,1008859096579014680),(1709,9298172442926567202940),(1710,1035947774888738918),(1712,1477232909882040388),(1713,1148522921024987298),(1715,6936799510801269084694174394130436),(1716,1008905282778824725),(1717,1540278906820042759),(1718,98966516727829),(1719,13134644792563807584292),(1720,8264848494286016135264),(1721,76470978287233507569860753),(1723,7969822188495894134931),(1725,1842008533156143110),(1727,229255087431757),(1731,136349912072213),(1732,1144000077460652053),(1733,1008892088639291413),(1734,12655038453846748413990),(1735,74357830281905344559308966),(1737,1117016417277452433),(1739,132506252411025),(1742,130307229204685),(1743,770030744659466982855438155796),(1744,767596575768736796380150349846),(1745,2150175607069896720337864199553028),(1746,631424987086559104494945886260),(1749,9150657044827889516646),(1751,1148554259522642124),(1755,9150598490336890831049),(1758,37782842924017846845816876),(1760,8892393620597171101872),(1762,85772108537880),(1763,1121523857275748376),(1766,9076843046383383339107),(1767,614085362469514625425756889238),(1771,37480611401557445557133340),(1772,32040113239455031158284294),(1773,86321596039229),(1776,572013784303312916),(1778,7047120136058947551240)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755178 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26c407c4751085 0x98440782988137 0x124441f480f83a2 0x442c87cd158a) (w 0x326e000897a987b 0x33f40608c631a91 0x442c884b1062 0x40c21282610406)) (q (w 0x1c5c3e6880f01da 0x26c009800f0012 0x353464d883e9a9b 0x15444284d4d8136) (w 0x30f46a685390e2a 0x216400780090026 0x26e42a809b0002 0x3482407c107101d))) (q (q (w 0x30f61678b1905ea 0x1cf461e8791106d 0x1c5400f85570ac6 0x180c235898f10b2) (w 0x24009880f0e82 0x1f34152809b001e 0x203e24f8ad68137 0x4c004809b1131)) (q (w 0x6f40d4409b801e 0x27cc38a814706b6 0x74400780090026 0x27ce15287908353) (w 0x20bc17085fd1739 0x216424d8c4095af 0xa7c56b88550bf6 0x26e3e6809b105e)))) (q (q (q (w 0x2e7261ecc9b1075 0x20bc2fd8c410746 0x20cc41d41f583ea 0x74417e8d8d0352) (w 0x27cc42881f50932 0x12ac41b87cd08e6 0x2400988990136 0x2b5c4bd41a9801e)) (q (w 0x1c542a8877c83eb 0x27ac42888590bf6 0x215423989f31072 0x4c41b81a90e66) (w 0x6a63e6800f0012 0xe8e61d89e51631 0x7d40d4809b1086 0x7a4034877e8353))) (q (q (w 0xc84121825b03a2 0x22b432f873d05e6 0x1d743ac86bf0f3e 0x160c00780090026) (w 0x10d442c86230136 0x115a0fac1a9107e 0x12d425d874112b6 0x3c0048013093e)) (q (w 0xd440fa8d529067 0xde41bb88330b06 0x11c428a800f0782 0x1f3404d81a9107e) (w 0x1c541d1877c83eb 0x7d43998be70bf6 0x26c00780090026 0x26e0d4883f0f9a))))) (q (q (q (q (w 0x27ac15f899b10b9 0x7c41785fb173a 0x214438a855703a2 0x216404d88371722) (w 0x24009843508e2 0x6a441f87cd001e 0x3c00480131132 0x26c15288988137)) (q (w 0x2400780130f9a 0x6a616487b08137 0x21620fac55519c1 0xa8456b8c41092a) (w 0xe8e42a882f0bf6 0x2162419c2e712f5 0x1fbc41984911992 0x9cc2d080e90926))) (q (q (w 0x47c1d180090026 0x11ac0fd897a8747 0x215430183a30f9a 0x240098c9b0e82) (w 0x34469841fb801e 0x1fbe29b861e8747 0x1f3404d82a5108e 0x9cc1508ad69067)) (q (w 0x280e50181e692f7 0x984367880d0da5 0x14dc0008d46901b 0x6f440689a495af) (w 0x1df456b87431086 0x3c004801312f6 0x1f3423988329087 0x25ee3388cb49067)))) (q (q (q (w 0x18046a386811675 0x79a0d9c00f0366 0x287c031885d06b6 0x15440e888591086) (w 0x11b441981b30e86 0x20fc150877d037a 0x4c007800903f6 0x26940318a028367)) (q (w 0x15440e888591086 0x6f40d985370e86 0x2441982a10efa 0x21620d9c013001e) (w 0x14dc3a184350aa2 0x20fc23681b30c3e 0x3c004801303f6 0x21740e8899a8d03))) (q (q (w 0x17ec1428b6f057e 0x14dc3a18681105e 0x6cc21a861f10b2 0x240d8801308da) (w 0x7ec41f81ad001e 0x20ec1a98b06835b 0x14f4035861f08c6 0x1c5c28a809b0a0a)) (q (w 0x3c00480130e2a 0x6bc231861e8363 0x12344ea41b38c02 0x1a8c24b812f0d03) (w 0x20ce42588310e1a 0x35ec3be85110f05 0x123424d83951882 0xd54419882307ea)))))) (q (q (q (q (q (w 0x109407f815d069e 0x183c3a2883b00d6 0x212c418847108c6 0xcf421a88590aae) (w 0x6b438b81fb107e 0xfd6009800f0012 0x31c191886f0ee1 0x15cc15f82c301aa)) (q (w 0x1a2413089ff04fa 0x6f452087510d7e 0xfd430c85fb0efa 0x211c300833d0366) (w 0x212c41885a10362 0x21642ab81ad0e2e 0x1c540fd883f086a 0x6c600780090026))) (q (q (w 0x6f41d189cf1349 0xa943be87450367 0x6b438b81b10542 0x3c00480130e2a) (w 0x6c617e8498835b 0x15e431189610b55 0x11840d241fb8aae 0xfd620d85008747)) (q (w 0x4c00481ad1131 0x118c22a41ad801e 0x12b466b44358c06 0x117c680895b08ca) (w 0xe641cf8331074a 0x226224cc43d0666 0xbf44ad451188d6 0x180c44c45ab887a)))) (q (q (q (w 0xccc198845b0c1f 0x144628885ab035a 0x16ae06280cf0cf5 0x14b4293823908b9) (w 0x132c21a85408473 0x6cc38b4771931a 0x1df444c8335008e 0x20543b88cd70082)) (q (w 0xccc1cc83a505fa 0x1c542888745087a 0xe7c328860f0472 0x168419a81ad0662) (w 0x205621e80408ee3 0x26c2418c5fb0a75 0x168441888990542 0x28d43c748318ee2))) (q (q (w 0xe641d2839f1062 0x1d12418c60f035a 0x335c2888833902a 0xe941cc839f1062) (w 0x124438c4831835a 0x1e3c425c5f91087 0x6b41cc839f074a 0x10d42318cb290bb)) (q (w 0x183c28883330662 0xe641cf885d19ae 0x217644c81ad074a 0x9c40f882d51941) (w 0x1c6456d86210bee 0xcd42d0849f115a 0x1dc43a1860f0666 0x6b41cc885d1062))))) (q (q (q (q (w 0x3b4316427192ae 0xcc4497827108be 0x1dc43a1860f0666 0x20c43be8261035a) (w 0x1d643d188e884e3 0x2a4a316c6df14ee 0xa6407d80f11a82 0x217613083250dfe)) (q (w 0x1c5c189c06b0625 0x117c68080ed08ce 0x18b2474c3330662 0x74442e88e9093e) (w 0xbdc13886990d9e 0x1d0c30785110e8a 0x1e3c418877d0ee2 0x6b41cc83a5073e))) (q (q (w 0x244c13087f484e3 0x32a454187190efa 0x132c22d80ed0236 0xcc421a8463093e) (w 0x180c13881ad0666 0x17e44fb898e8237 0x15dc38c86210a62 0x1974489865b0e86)) (q (w 0xccc19883351916 0x9843be4511835a 0x210a307c2a1052e 0x1e8c53b860f131e) (w 0xcc422d80ed0a22 0x335c30182710666 0xe941cc839f0236 0x11ac4194511835a)))) (q (q (q (w 0xe7c08d8cd70a22 0x183e0d683a50732 0x322c48d8cbd064d 0x1cdc39a898b12ae) (w 0x5fc2fc899e864f 0x1dfc248816d0e32 0x3ec15f832718d6 0x1a244a88921112a)) (q (w 0x34413086ff14ee 0xe941cc8493002e 0x2efa193c1ad073e 0x1c8c3d1891b0f06) (w 0x1df407480d1064e 0x119c3a287170c1e 0x1944272851108d6 0xe7c08d8cd704e2))) (q (q (w 0xc9e0d683a50732 0x254437086a111d1 0x11ac3a2860f0efa 0xc9c22f8d0101da) (w 0x180c13883330662 0xb4431c4327835a 0x271c19142d185c2 0xa144218633063a)) (q (w 0xccc19a85f705a2 0xe9415085fb0c06 0xf444214285835a 0xe941cc839f19ae) (w 0x1df414285ef035a 0x12640768745160a 0x335c193849f08be 0xccc19886030236))))))) (q (q (q (q (q (q (w 0x6b41cc83a5073e 0x46e44c82710ca2 0x1cca138c19317f9 0x6b41cc811b10c2) (w 0x10d2142c84b1086 0xa1466b42d18992 0xe7c199833105a2 0x1ccc0d68399074a)) (q (w 0xc7208dc8990236 0xa1633483210f0a 0x33f2168c5371675 0x1c8408e87830182) (w 0x176c57b8a410e9e 0xcf42ff82a517ce 0x1d0c2a88714864f 0xe943c78ac50a6e))) (q (q (w 0xcc60d68399073e 0x2c8c280841b0efd 0x11b40688c3f0d6e 0x1c542ab81bd0f1e) (w 0xe641cf83310e8a 0x1c62198c1ad074a 0x46c1988333993e 0x6b41d28399073e)) (q (w 0x46c64f88428663 0xe641cf833119ae 0x16c2198c1ad074a 0x13a19ac3ff049a) (w 0xe641cf83a50662 0x18041684331835a 0xcc4628877c85a3 0x13c2488cd708da)))) (q (q (q (w 0x6b41d28399073e 0x92c33682ca87a3 0x2c6c4cd8579048e 0x1d0c399850503a2) (w 0x1bfc1e886010bfe 0x30a421287150662 0xe7c1d2849b0236 0xccc44c81ad0732)) (q (w 0xe641cf83a50236 0x17ec44c4333835a 0xcc6198877d0666 0x1e0a199c557177d) (w 0xf46212878108a2 0xa5c1ffc1cb097d 0x351447a84430532 0x123424b8491084a))) (q (q (w 0xd3c6b08a4a886b 0x6e42e9843508a3 0x1d346b7850d037e 0x1c7c53b89270e12) (w 0x10d619e87230e36 0x1d244938be31acd 0xfb43b987050e06 0x251224cc425069e)) (q (w 0x249c6b58d7b188e 0x2512272c425064a 0xafc6bd8ad90546 0x1e2c3818ab71aa2) (w 0x30424c839509ca 0x123400b84350876 0xc9437f849b092e 0x1c5419e842504e6))))) (q (q (q (q (w 0x30a464f87190666 0xe941cc839f0236 0xe52288c331035a 0x125c24c801709ca) (w 0x1d3c390843b0936 0x172c312850d0e8e 0xccc38a833d0a22 0x109413983250dfe)) (q (w 0x327c38c83311852 0xe7c1cc83a50236 0x9dc5444325835a 0x1d243c687830a26) (w 0x2512272c33d1316 0x144606080d119fa 0x1d3c28887210f05 0xcf42488a4119ae))) (q (q (w 0xcc421283250efa 0x438c833301da 0xe7c1cc811b1852 0xe7c5df81ad074a) (w 0xcce0d683a50732 0xa9427d8b3d09cd 0x1dfc4a28471064e 0x2bf41898cd7002e)) (q (w 0xcf419984910936 0x1c542ab84e50d36 0x30a421280010e32 0xe941cc839f0236) (w 0xcc4192877d035a 0x55a08dc899002f 0x15fc69e41578982 0x19d460186c70522)))) (q (q (q (w 0xc96247867d0cf6 0x21bc1ca842b0c4d 0x1c72193c1cf0cfa 0x17c4422433181ee) (w 0x222c00580168667 0x130c206895d002a 0x11b427d87ed0a02 0x29603880a4802f)) (q (w 0xe7e212897b1241 0x30621d2c0d1129d 0x171a215c53706ce 0x460e44e78a66) (w 0x17be33b81ea8a23 0x183e0e885050c39 0x18864d48b7d199d 0x112a312c1d10d0d))) (q (q (w 0xd4c385444b84c2 0x1a2c098463983a2 0x115202ec05d03b2 0x1ac61b41d987c6) (w 0xade15b8b3a87c7 0x1156304837115d5 0x21ba32ec50515e1 0xf242db46778586)) (q (w 0x19760de865c8d0f 0x25fa1b4c4c106d1 0x2382345c4670a72 0x15b46e046ff8bf2) (w 0x1c8e087845a8e3f 0x8e41cb83d90855 0x24445ef43d99802 0x2d8c4d5442b89e6)))))) (q (q (q (q (q (w 0x256449f41fb83f6 0xc8415f82f30c86 0x155c0fd82430646 0x104c4a641fb8c46) (w 0x11c4321c4fb0a02 0x10246ab417382e6 0x32a46424733882a 0xe6c044473790ea)) (q (w 0x1dc606f81428113 0x2eca3b9c23f0139 0x11c4185477d9956 0x1e1639985008eff) (w 0x29d41f480691665 0x11c400b850110c6 0x11c43bf87850f5a 0x1992418c86510ee))) (q (q (w 0x20c46ab483395ce 0x130c26484cd1022 0x20c624f887709a2 0x2b0464681250da1) (w 0x196a092c4e903a2 0xc8c17982430f2e 0x15fc6de465b863a 0x255c69f8c4f0da3)) (q (w 0x2adc4fc878b0372 0x218c1f4865b057e 0x21ac56285370a02 0x188c2388ac31582) (w 0x127c41882a50aae 0x196e42f886d10d2 0x339c682812510d5 0x104c6ab84c110ca)))) (q (q (q (w 0x127c43485010fda 0x21c40b988111062 0x29bc39b84710cb6 0x5ce06c8cfa824b) (w 0x9a45e9842d1a1d 0x1cde11e81fe8cb7 0x26b44178307132d 0x1a623cbc8750c5e)) (q (w 0x63407b812d1a76 0x1be43e7886b1ada 0x20bc65482a705ce 0x17fc540857710d2) (w 0x1e5c4b5869d1022 0x21aa096c875190a 0x14dc07b8869171a 0x26b468686150f9e))) (q (q (w 0x119c301812d10ee 0x1a7643a868b10e2 0x29dc0e88b770ef9 0x2c4a3becbb30eba) (w 0x2e846308d430ab6 0x744282829901e2 0x1e5e5d9875d14ee 0x128c4d781b90765)) (q (w 0x1e5c2e783e715b6 0xfdc3be82fb05ee 0x1d243b6879f0a86 0x2ecc3aa89e30eb2) (w 0x21a443588830a0a 0x343430a87cf0a6e 0x21dc4d6886d10be 0x21c42338603025a))))) (q (q (q (q (w 0x218c43a8c850d16 0x219c34e892c8767 0x218c43a8c850766 0x21d421e8c848767) (w 0xc620b803087cf 0xfde417858f05b5 0x21122e7c3e91a31 0x14cc1fb869d951a)) (q (w 0x21d452181650df2 0xdd463743f7935a 0x277c3a4898b06f2 0x59437c8b110e0a) (w 0x21c468687cf00d6 0xf9c4328a4307ee 0x29d443a89ad0766 0xa621fbc3b306f2))) (q (q (w 0x1d5c54341218242 0x26b430a477d94ee 0x14f41f388650c06 0x1e5e1d9837907ee) (w 0x1f3c5e8854d0e05 0x21c41fc879708d6 0xf9c432812d10ee 0x21a41fb886b0766)) (q (w 0xfa458487ac8a9b 0xde453a8d1905b2 0x123c3498bf28f2f 0x1e5c38287490912) (w 0x217c5d98c3b0aee 0x1ac61981b90b42 0x1a4e434837914ea 0x2fcc68c83eb075d)))) (q (q (q (w 0x1d2452c81e90912 0x1d743aa875b0d7e 0x217c30981d10d26 0xde42a683f710d6) (w 0x11ac3e7806b10d2 0xebe1d983e710ca 0x1c143a489df17e5 0xebc5a287ad05b2)) (q (w 0x21ac52181650df2 0x29d443a854d07ee 0xebe43483b306f2 0x1a4e3c1848f0905) (w 0x136c6ab85690c89 0x146a2b4cbc508ae 0x93a322c5051a3a 0x15a436680ed0e3a))) (q (q (w 0x1a4c40882230b56 0x262c4f1868303d2 0x1c0c53b86a30d7e 0x21b442f870d0e0a) (w 0x30cc0dc81bf0b42 0xd441ab834d00d6 0x2042111c1d10c8a 0x14344b48751076e)) (q (w 0x93e41785550ad6 0x17142f681d91aad 0xc7c127864706be 0xb641f487ad04b6) (w 0x19141a682231a32 0x1f2c3e781d114ea 0xebc4c786f919ce 0x21ac43485050a9a)))))))) (q (q (q (q (q (q (q (w 0x180c521816507ee 0x26b443a83e710ca 0xecc1bc812d10ee 0x2cb41858d56825b) (w 0x33c60a41d9965e 0x6443d64223837e 0x140426587331022 0x2042127cb2f09f6)) (q (w 0x140426583e91846 0xde453a824f09f6 0x21941d9846300d6 0x219c09287cf0002) (w 0x1cca096c875025a 0x93e27d85010982 0x4b21abc6350e65 0xd5c27f43af8936))) (q (q (w 0x130c3c243578cc6 0x1f3c310887706ae 0xc9c4f74357824a 0xd0428581b9085a) (w 0x17bc4a48699069e 0x7cc1d5859b185e 0x130c4088d570322 0x217c24f84cd09a2)) (q (w 0xc9e07f806b10da 0xd0669385dd10b5 0xece1fe8191185d 0xdac1ec85dd0c29) (w 0x218c23685a10a6e 0x93c3d643b78c06 0x155c1bc8a7515fa 0x4b432883b710d2)))) (q (q (q (w 0x2e24560424f88c6 0x21ac434812d08c6 0x69623181a4876f 0xbcc1848a9b1021) (w 0xedc0ec887087b3 0x118c0ec43b788c6 0x744277864283b3 0x218a1f3c42508da)) (q (w 0x4943e783e716fa 0xbcc15f8bd487cf 0x74449c899b1636 0x21c41f3886487ef) (w 0x219407f886907ee 0x4b409287cf076e 0x87439b43b790d6 0x87615985c90b8e))) (q (q (w 0x4b21f3c0691a65 0x8cc19043f78922 0x176c2ff83070cca 0x142e248886689df) (w 0x7cc3d6454d825a 0x153462d8ad31022 0x2bd448b872f0d46 0x3fc439882f09de)) (q (w 0x19f22a6c8650f9e 0x24bc0e783950e76 0x1a642438223092e 0x1eb40c881f300ca) (w 0x327425b84b10486 0xbcc181881119d2 0x153424f8667192e 0x21b442f87cf01fe))))) (q (q (q (q (w 0x21a42ed85ff025a 0x21cc43284ef15ea 0x4942854223905e 0x88e439812d0446) (w 0xeca1fbc3f710e5 0x16e407c887114ea 0x204403583b38f5a 0x1f3c4318ad30646)) (q (w 0x219c0928b6f18b6 0x17fc30b882f07ee 0x22841d944ef90e6 0x218c190881100d6) (w 0x4945b78c5b0f9e 0xb4c43985ff0c2e 0x20bc2778af5060e 0x21cc09682230a16))) (q (q (w 0x2bd418f422390ca 0x1e54678878a8767 0x5c4019832e89df 0x1ccc04383bf002e) (w 0x15c433384c31aae 0x18ec4178a4d04ba 0x16b2019c5ff025a 0x29d41fe8ca70e0e)) (q (w 0x9543d6801710c6 0x1f3c2bb85970066 0x21a42ab85a1054a 0x25dc18f8243025a) (w 0x22fc6a240338bfe 0x33c062849904bb 0x109453a83d102ba 0x21940b2886d10be)))) (q (q (q (w 0x1ac09688690aae 0x219c019853710c6 0x88c15287cf07ee 0x64448f403390e6) (w 0x127c268834d1022 0x1eb43348b5700ca 0xcc128859914ca 0xa943e780ff063e)) (q (w 0x219c439822310ca 0x934193403387ee 0xd5c28087ad07d2 0x113c29088630c26) (w 0x199433485db0bd6 0x20bc0198af50b32 0x1f3c4328651025a 0x21cc2ff8223054a))) (q (q (w 0xce1fb886710d2 0x1cec193c26710dd 0x1a640df892f1762 0x6440f985ef090e) (w 0xcbe07f824d00ca 0xd5e14d83271761 0x174c0df87991821 0x3fc5d8873b06ae)) (q (w 0x2ac20d886286af 0x294a1dfc05900d6 0xa6c5d8835703be 0x1a6c34c8749125e) (w 0xefc0b880c1025e 0x80419787ad010a 0xc5418489191022 0x21b442f82f30622)))))) (q (q (q (q (q (w 0xa943e780ff105e 0x21a42ab822310ca 0x21cc09683f710ce 0x2df400b8862865f) (w 0x219c197803310d6 0xa943e7886507ee 0xce2d088730446 0x139a197c46d1345)) (q (w 0x31e41a085eb16e6 0x2df4435885b0b16 0x17fc417832f10c6 0x88c15287cf10ca) (w 0xd5e019887110e6 0x138c10f848102dd 0x1bec5eb85c307ae 0x31e42998a6709ce))) (q (q (w 0x18ec417858b01ea 0x25d207ac867025a 0x1eb431a871d1b4a 0x100c20e840f1aae) (w 0xeca1dfc0ff10e6 0x1eb4332825b0b26 0x1a6453b871d07b2 0x369448b85c10e5e)) (q (w 0x219c2ff80ff105e 0xd5c07a886b03a2 0x1f3c432803310e2 0xece4398223054a) (w 0x355c2c9871f1499 0x18d45dd814d0b8e 0xefc1d9882f0c6e 0x2df40e888630a72)))) (q (q (q (w 0xd5c43380f510d6 0xa943e7803310e2 0xce43988650446 0x33a207ac4dd0b79) (w 0x694285414d9122 0xce439812d0066 0xcc3f883af10e5 0x88e1268c308067)) (q (w 0xd5e17b82fb0595 0x19643d1877d0f39 0xb8c2c78a66875f 0x182c48943b395ea) (w 0xf660aa8188877f 0x2974594825315e9 0x129c07f83be8807 0x2adc1298870877f))) (q (q (w 0x1e3418e82bf15ea 0x204439382f314ba 0x3fc5cd8917110e 0x21dc311882f10d2) (w 0x1fc409287cf0066 0x219c439812d0936 0x14cc1d9449987ee 0x18ec4178ab710e2)) (q (w 0x219c1db812d0c46 0xcc43b887307ee 0x138e18b8869057e 0x149c2948055146d) (w 0x346457c887080ab 0x113c5dd88a110c6 0x17ac2ee85f31692 0xcc43b83b7105e))))) (q (q (q (q (w 0x219c18f81250f9e 0x1402227c87307ee 0x15430985370b9e 0x15dc271831f089e) (w 0x1e3438487a1189e 0x1c9c3958a2505e6 0x2e6c48b88871022 0x126c3f8849901fe)) (q (w 0x180409287cf025a 0x21cc1fb8867076e 0xc9a02ac03310ee 0x25a414b829b0402) (w 0x764433444f85e6 0x21c20ecc87307ee 0x219c1db81d9049e 0x21cc019887707ee))) (q (q (w 0x93e23687ee83b3 0x31406788bf02b9 0x1ac1e8833d1a8a 0x2f441a43b7884a) (w 0x217c1db8868817b 0x12d409287cf10da 0x4b40ec886500aa 0xcc43b83f710ce)) (q (w 0x330c431403390e6 0x15424f88730066 0xfdc43381d910ca 0x1561f287728067) (w 0x2782092cbef18bd 0x1e464041d98992 0xfde172856e876f 0x30aa24cc39709ed)))) (q (q (q (w 0xdcc66d44e38c0e 0x13de12d80aa89cf 0x29f2285cba10e25 0x148612888a115ea) (w 0x272293c6351465 0x1e34544454d8476 0x8f422e45698e92 0x1c06f80888ad7)) (q (w 0x155c33f87828113 0x15be3a4898b067a 0x8ba2c7c113028d 0x169a107c2b3041e) (w 0x8be30184311906 0x33e422d838718f5 0x29620880a4870f 0x1fe2208c9cd025d))) (q (q (w 0xd1a2c9c7d70192 0x2bc21a3c43b0762 0x10ec2ea859b8ba2 0x182e08d873c8b9f) (w 0x33620d6c1ad10a1 0x43eb46178d7e 0x190e24d87f88c43 0x622322c49b1009)) (q (w 0x98451d418982a6 0x199644781ac8c8f 0x349a33fc5f91925 0xa8457446938bf2) (w 0x20e0f880828d9b 0x55a0acc30102b1 0x10c43914157885e 0x83e107821c8863))))))) (q (q (q (q (q (q (w 0x2f3a10ec2610851 0xcac43f44298bf2 0x104608f84108df3 0x318a158cd350561) (w 0x3ec02e46fb81aa 0xb1619582c480bb 0x67e2a58549033d 0xcae3f380d110e9)) (q (w 0x152e1308d9f0531 0x2fc2383c6351685 0x2c305471f98f2 0x2fec283870e8e47) (w 0x104c2038bbe8a0f 0x1cde00088b88e67 0x14043f68415177d 0x1d6e5f581e48e7b))) (q (q (w 0x1da23aec2c912c5 0x1d9a3b9c10f022a 0x21c05242ab8556 0x7400d8af0814b) (w 0xd6c4ff81e7101a 0x6f4282826103a2 0x22a415f88a70037 0x20dc1528b391652)) (q (w 0xa8c5c2476788e2 0x1d9e41b876710c6 0x150c28d835d1a91 0x1b7c2c187490eb2) (w 0x12e46468b1f0db6 0x196c40b82fd020e 0x445986230ece 0x26cc45381d10a0a)))) (q (q (q (w 0x22d423888791156 0x14f415185fb17ce 0x186430f86011152 0x218c2fd84710546) (w 0x110c1e483fe86bb 0x249c65a89cb0532 0xffe07f8261125e 0x125c24681d10d0d)) (q (w 0x27c414c8cb50886 0x109434c892f124e 0x351228dc26101fe 0x7441e483610dee) (w 0x249c14c8cb50886 0x9842128879125e 0x4459851b00b6 0xd8606880ff1156))) (q (q (w 0xd1c0f08d9f17a5 0x1b3c38d89a519ea 0x16c097806306c2 0x22ac13080d10a36) (w 0x22cc07f842510f2 0x1a1c22141e18002 0x2f921b0c0ff196a 0x218c17985838542)) (q (w 0x126c3fb88b103c2 0x3fc14b80011166 0x18c067812e8cb7 0x160c4cc84108d0f) (w 0xa8408f883715a2 0x22923b3c8b10e37 0x1d9a3bec8b30922 0x218c35180ff05e6))))) (q (q (q (q (w 0x196e53b865b04c2 0x1a1c38d873b089d 0x20dc53b86a30cb6 0x218c07f88791156) (w 0x16c232dc8b103c2 0x127c4578a6d0866 0x196c39787790886 0x20dc5c289651702)) (q (w 0x218c15080ff084a 0x445988b103c2 0x196c4af88168cb7 0x1c6e41b8b208cb7) (w 0x289407785a30e25 0x3be37084970d42 0xa840f0871b10c5 0x22d445881e110c6))) (q (q (w 0x1c6e26584fa8b47 0x1cee46f82cf11d5 0x26b4151c2a30c31 0x31945fc4767825a) (w 0x1e5621287828f0b 0x1f0c5af8a5b0f55 0x10544598b9716fe 0x14641f48d5b0826)) (q (w 0x130c33c82a513d6 0x13365378471099a 0x7a23cbc4710e35 0x1e660e8890f15de) (w 0x2e5c3d58a5b16b5 0x1e6447786010c32 0x1f0c27d8069093e 0x104c20a890516fe)))) (q (q (q (w 0x22cc152842508e2 0x19e23cbc797118a 0x11c46ad87970fda 0x23ba3cbc47114c2) (w 0x14023ccc8e31bc2 0xfd23cbc4710f2e 0x3b45c643f588e2 0x11c43cb8829028e)) (q (w 0x1334486890511c6 0x1eae5c8824f11de 0x3b4083822f1189 0x1cc38c88ef171a) (w 0x238c48287ab00f2 0x1334486824f1722 0x11c430f87971052 0x24340b488c4845f))) (q (q (w 0x1eae3cb8829099a 0x19e43d6c4150a01 0x1eac3018caf06d2 0x1fc0a280db10ea) (w 0x8bc2388007001a 0xdcc3ba87188cf3 0x26c42ef838708b6 0x19e4238861f0c06)) (q (w 0x2aec17e88868cf3 0x1eae4628b371052 0x1e5c266890d0cf2 0x13343d5890c8cf3) (w 0x2dfc0f547cf8f2e 0x1b7c29986850fdf 0x984619829711de 0x238c5cb807505fa)))))) (q (q (q (q (q (w 0x43c3b384530e32 0x1143e786031362 0x243402c867901da 0x187c3cb8829099a) (w 0x34da022c22f08e2 0x51c0a480ed0182 0x1d9c22982fd04c2 0x133448686031362)) (q (w 0x11423887971052 0x1e5c266890d0f56 0x1e43b84045854a 0x8be0d988e280f3) (w 0x15e41d744cd935a 0x2ae414d467983a2 0x1c6c41447679596 0x1a84189477181ee))) (q (q (w 0x1eae14c87978dc2 0x1b3443a82610ee2 0x1f9c5be88c508c6 0x8723b8c1d1008a) (w 0x79c36f80630eb2 0x9840de835b0532 0x1b34486887511c6 0x74402287e7034a)) (q (w 0x33d4066821c8f9f 0x1d6434286db1392 0x26b462847f18dbe 0x1fc414c4811825a) (w 0x238c4088261105f 0x11b40e880450fce 0x2e8a418c7711166 0x2dfc4718065185a)))) (q (q (q (w 0x2b445c287c3120a 0x20a4130812d0542 0xa6c646829905e6 0x74402287e710b2) (w 0x17fc48687cf118a 0x2e8c47147c39062 0x1dc44598b91120a 0x1d6441885ff121a)) (q (w 0x238a3e7c7c30dbe 0xa8443a82610fe2 0x1143f387c30f9e 0xda46ad85248f87) (w 0x3dc46288290c06 0x11b43e180ed01fe 0x1143f387711166 0x1b3c2128c7086d3))) (q (q (w 0x11c4d2834d118a 0x20442ee845305a2 0x1f9c23683f30d5a 0xda44778601008a) (w 0x1804117881085a3 0xb44459836911de 0xa0a1b4c0450fce 0x160c1918219138e)) (q (w 0x32c40485230507 0xa8447183d10182 0x2314266822f025a 0xb44459836908c6) (w 0x2742022c0450fce 0x7443a9412d953a 0xda60428cdc85a3 0x152a229c0451211))))) (q (q (q (q (w 0x33d2266c0ff03a2 0x338c60145238ce2 0x22cc5cb89d11286 0x2354212889b11f6) (w 0x194c2d7454b88a6 0x13ce39a876d09e6 0xa4c2e5855b0c39 0x32f432b83251a86)) (q (w 0x255c44686ed1a7e 0x1ac4279892f124e 0x5a406a80c70cea 0x98421284a70272) (w 0x12241f78493037a 0x350a192cc030afe 0x245c69f85af11ea 0xd14493895705d2))) (q (q (w 0x33d44e886cf0da6 0xfbc601857f064a 0x6f42538261084a 0x3f448b43258912) (w 0x27443678345124e 0x109409c894319ea 0xde419281bd04c2 0x47c47181bd0a96)) (q (w 0x129c09c889b11f6 0x984212845311aa 0xcac07f8a1c81fb 0x109425380fd0fce) (w 0x21d4130845311aa 0xc244a9882881fb 0xafc152831d05e6 0x1cbc53b868904f2)))) (q (q (q (w 0x29c43f382611212 0x3242192c90d089a 0xfbe48682bf054a 0x50412180591a55) (w 0x21641f782a5029a 0x34c40480ed121a 0x1ec3f744f38182 0x11cc1c8868500b2)) (q (w 0xcdc5cb86d30a6e 0x98427989d104fa 0xd3455d88e30b42 0x11341928a4b122e) (w 0x23bc2128a710fce 0xfbc3f343259212 0x98448489a50a9e 0x114c46a84a91052))) (q (q (w 0xfbe19288e3037a 0x2cd22a5cdd91a61 0xd141a1867d0b6e 0x984212894313a2) (w 0x1c8401d854b1806 0x1b3c36a89c9124e 0x128447181bd07de 0x23ec07e8325094a)) (q (w 0x114c46a84251136 0x2f64279403b90ea 0x11d414c88fb01aa 0x3f63f3826103a2) (w 0x9f4192c3451019 0x3fc55d80fd13a2 0x242423a8bd30532 0x1094130820303a2))))))))) (q (q (q (q (q (q (q (q (w 0x79c00e834681fb 0x24bc342872117a6 0x9f436786d30daa 0x98410181d113a2) (w 0x3b468a4347884a 0x1b21f7c90908e6 0x1b60f381e5049a 0x1ad449783ef0531)) (q (w 0x34406a80c700da 0x3f41a380c10656 0xec10181d11166 0x1b6212887504c2) (w 0x1ad4585848f1a2d 0x90c15289ba81fb 0x2aec33a80fd03ca 0x1bec3f3890d0206))) (q (q (w 0x1b45be8bab0c72 0x744484889b11f6 0x21d4130803b0406 0x1134212845311aa) (w 0x113443a403b90ea 0x21d423a88e280db 0xafc1528b2881fb 0x502279c85907df)) (q (w 0x1a140f38059054a 0x30427989ff0da6 0xce46d18b0a8283 0x7410e44f3867e) (w 0x1a1427981e7068e 0x9f436786d313c6 0x2aec3f3814113a2 0x3f414c80ed01fe)))) (q (q (q (w 0x2414484889b11f6 0x98410181d10076 0x109422988d510ea 0x11d41a3401d80da) (w 0x40c5e980c70c72 0x9840e8806d003a 0x2474486401d90ea 0x11140e484a7069a)) (q (w 0x24bc4938bd3065a 0x40c063827d0d9e 0x98422988d5084a 0x16da036c9090a66) (w 0x111448b85bb094a 0x129c68340fd884a 0x242422988d5093e 0x22cc2ee8060868f))) (q (q (w 0x292c1a685bb0a5a 0x123c07e80ff0fce 0x9f436789270912 0x235421288fb13a2) (w 0x14cc300826108a6 0x23bc03683471212 0x24342bb8ccc80c3 0x292c1a6891d0a56)) (q (w 0x114c46a892712ae 0x1b61a389090a66 0x1b436783ef04f1 0x242442c8abb0526) (w 0xc72036c1c904c2 0x9e417982bf054a 0x1cbc53b8689052e 0x184195806d122e))))) (q (q (q (q (w 0x98448481c9039e 0x1b643a88ef068e 0xdec45984730721 0x1a1452581e700b2) (w 0x1b3c36981c1124e 0x274413e8061066e 0x29540768abb0282 0x4e4484853300da)) (q (w 0x29c43f38261084a 0x241400e88ef068e 0x114c46a88750076 0x349200ec875089a) (w 0x14dc23b803b8926 0x235421e8a351022 0x180400e827308a6 0x19f2030c90911de))) (q (q (w 0x24bc2a1839517a6 0x1a6c34c87491afe 0x183a036c50503a2 0x23e417f40fd8372) (w 0x63c5e9829b0ce6 0x14140e8892f13c6 0x35ec276893c8273 0x4e43a38901072a)) (q (w 0x129c250806d0d0e 0xd6466580ff0952 0x14140e884251252 0x7942ad856480db) (w 0x1d9436381b90a1e 0xa6c33e867b11f2 0x29dc6bf87590d0e 0x99c34c86b50e8e)))) (q (q (q (w 0x1cbc393872b04d2 0x1b448b8a550b82 0x3fc66588e30a0a 0x2354212889b11f6) (w 0x18603081d108a6 0xee229803b11a9 0x7600e80610fce 0x18603a806f0e31)) (q (w 0x1b608a84690809 0x197209cc2fd1761 0x120a0a0c0d304c2 0x2d6a0c7c783076a) (w 0x1ed4460856f0e0a 0x8641918c9d1776 0xbfe19e883b05be 0x6cc43285fb00d6))) (q (q (w 0xcae1bc811f08f2 0xcac46282ed1569 0x2192176c1b310ca 0x231415081b30de2) (w 0x47c23c81b310ca 0xbb4321432b86f2 0x219423c832b0542 0xbb61bc811f0366)) (q (w 0xb7c2fd82a10505 0x219406088c30507 0x32e06587f901a2 0x6cc4328b691185) (w 0xbb646280cb05da 0x230c15085fb05fd 0xbb4035849b0ff2 0xd8a176c1b310ca)))))) (q (q (q (q (q (w 0x32c17642ff9af6 0x87c1de85748197 0xbb61a78c0c843f 0x24bc4938a2f052d) (w 0xd1e2ef87848657 0xd8e12d841d16c9 0x821bdc3a10a4d 0x36c558402187c2)) (q (w 0xb8418e439184da 0xc7461a8320877b 0x17f410c8bba87c3 0x1afc3ad43ef85c2) (w 0x2062202c1cb14ee 0x113617983091536 0x114e20c85350e3d 0x22e4234c0cb1145))) (q (q (w 0x120e170803288e7 0xb7616e8255063d 0x122630286350ccd 0x12a63a489270589) (w 0x133e26284cf177d 0x135626d84d5177d 0x13ce48d8c73126d 0x228412a89690311)) (q (w 0x14b626c8b008a4f 0x139a2a5c957189d 0x9a419344e7822a 0x241c3c888b484d3) (w 0x124400e4327854a 0x25c44e985658002 0x90c416801a8aeb 0xa941ae85af8b7e)))) (q (q (q (w 0xcc5b4877c8b77 0x2ce445485bb0b5e 0x20322ddc2a5114e 0xb240a0827f0dae) (w 0x9840de87f71382 0x17ec4db814d1166 0x25e42ff85b91072 0x22a445385bb064e)) (q (w 0x22bc41b8b390c3e 0x20ca0a0c575054a 0xa6417980ed13f6 0x9840e884750e76) (w 0x237c29b803311d6 0x27ac30f85db0bf6 0x27cc2ba82a50bfe 0x16bc475427f8282))) (q (q (w 0xa9430f853711be 0x15d413f832713e6 0x1cc643427f8282 0xb24086860a8593) (w 0x8644e3868e821b 0xc9e30c8323063a 0x27cc2ddc2df0c89 0x38464745cb8066)) (q (w 0xe4424d860b100a 0xcc63a89f30b96 0xcc5938905054a 0x27cc152857504fe) (w 0x2b3c45241418282 0x196c451427f8faa 0x1f5413f86cd0723 0x9fe1508b21116a))))) (q (q (q (q (w 0x15d625c8a451535 0x205c07b827f1366 0x2b8c3ea88a9116a 0x25a41798b210bf6) (w 0x9fe1508a1b07c2 0x232c40d81070ae9 0x744624575916e 0x15d42fec4910b97)) (q (w 0xb841f783228aeb 0x183e28888d687df 0x17ec5718575118e 0xf844b482f31642) (w 0x15d615083ef1436 0x1fa43eb8a510f91 0x119c1f785cb0aea 0x25a413f899d08da))) (q (q (w 0xa8450d83e11642 0x2fb4073828884ff 0xa8413f80130012 0x159446040e78bf6) (w 0x11b423388d104ff 0xa842fd83268513 0xa2459389050b76 0x39c45780330542)) (q (w 0x2e52073c1410066 0x2e2453842898002 0x5043f180e7064f 0x2cea2bac8af08da) (w 0xfcc2ddc36b0bba 0x180c23685370d5a 0x14042608c088c3b 0x15d4460885309f6)))) (q (q (q (w 0xdea2bac8af08da 0xc9432e464589a6 0x157a192c26119ea 0x209407684dd18d2) (w 0x7443f88c210532 0x1b2a2afc60304c2 0x79c446865380ca 0x16fc3f88b3f0416)) (q (w 0x74400f801b06b6 0x23cc2af890704c2 0x16ec689420b837a 0x82c47585370d5a) (w 0x1f8c13f860311be 0x82c233827e8417 0x5042ba88af11a2 0x67454a420b81ce))) (q (q (w 0x157e3da8819118e 0xe922bac62313f9 0x172a1d2c82b0326 0x157c1d285750002) (w 0x8f45fa85c30aaa 0xbcc48c81ff12d2 0x17f211ec2bf0566 0x83c20e823d05ca)) (q (w 0x119c29c83210646 0x2fd4505420f933a 0xc0c180855f01fe 0xc9445c423d85e6) (w 0xc7416a85fc85cb 0x83c5dd825b047a 0x119c61e899d08ce 0x298c4d2420f933a))))))) (q (q (q (q (q (q (w 0x2a040af86e6847b 0x26a400ccb250032 0x1ed20afc83b118e 0x3354508881917ee) (w 0x1b3c36a892f0d42 0x20ec0688a63134a 0x2443da43018002 0x2844076881900b2)) (q (w 0x1a845fe8a950266 0x9ec3fc86d50332 0xc5c1888b8b05ce 0x57c3288301057e) (w 0x172c00082611076 0x14e427480d10922 0x57e0e8882e8123 0x83a00cc5ff0031))) (q (q (w 0x246073820b0122 0x81c4468b3f0ca5 0x1fc400d81e70a8a 0x6f400f85bf06b6) (w 0x145a00dc1d104c2 0x13c2103c5e10bb6 0x34419243018036 0xb421d2c8e50607)) (q (w 0x2aa419842d18486 0x1ee440e826103a2 0x2efa168c25b05a2 0xb442e4840f0606) (w 0x281426984dd0aee 0x177c49285db0cce 0x119c30185390c2a 0x9843f88d3885a3)))) (q (q (q (w 0x1ee40ce89348663 0x10744aa80ed0662 0xc542e185c90cc2 0x18542ef82d105e6) (w 0xb4623386030a72 0x30840768a391039 0x12402a43318532 0x29c2e3802b0156)) (q (w 0x1ee412d841d1082 0x1a844908a11057e 0xcc436d86e11392 0x7c13081d101a2) (w 0xe941688555043e 0x18542ef868b0602 0x83c301853908ce 0x1774023868b188a))) (q (q (w 0x180c29c84670c2a 0xae10580e70122 0x156454801b114d 0x2a8a048c3170765) (w 0xc4205804f178a 0x335450888170f66 0x1b3c36a892f0d42 0x229c00d8cf51152)) (q (w 0x6445a826101a2 0x22cc0f088a3106e 0xac073820b0922 0x15629980548063) (w 0x33d43d98a2b0da9 0xc4453825b01a2 0x22cc00c88b500aa 0xac41b82610922))))) (q (q (q (q (w 0x1f6c015c20b01ce 0x1d5410e40318282 0xd6c3118d2301aa 0x10942e58505064a) (w 0x1f5c31087dd162e 0x15630186010bfe 0x267402a8a310c29 0x1c4202ac7d50a72)) (q (w 0x153c379863d080a 0x35414c880d020e 0xc9423a82cf0ac6 0x6f40e88505003e) (w 0x17f2107c261084a 0xc402a84670c42 0x39c0a0802b0faa 0x25cc4d1402b8416))) (q (q (w 0x2322018c7d90faa 0xd0406888cb064a 0x1eda02ac9a311ae 0x206c0c8805906d2) (w 0x16f461582bd025e 0x126c24f851b0ff6 0x34407f8a7111aa 0x235c45b85ff0032)) (q (w 0x11b4233883f119a 0x168c451401980aa 0xc94453405588c6 0x34402a83411152) (w 0xc400c88a5116a 0x504073820b0056 0x6c02388ca8033 0x180c30a88c90bba)))) (q (q (q (w 0x1fc4464401b8a72 0x3fc13081d10532 0xd344bd8cf480ab 0x232459d80d1084a) (w 0x180469386ad0bba 0x6c45b80551196 0x19ca00dc2610a72 0x1dc3578769015a)) (q (w 0x68412d841d06c6 0x16c09780650f6e 0x146c3fd8687057a 0x440d88d50936) (w 0x22dc07f816901a2 0xcbc466801b08ce 0x82c0158031012a 0x6e00c814101ce))) (q (q (w 0x229202ac4630721 0xc400d80190cb6 0x16e10581410056 0x24bc66a871b102d) (w 0x3444538cf50d9e 0x98402a805b1146 0x504073820b0062 0xac00d88a50032)) (q (w 0x2ff4156869a8033 0x1774023401b81a2 0xc6130815e8057 0x11c02ac5dd1a25) (w 0x1314510404788ce 0x335436e891480b7 0xaac11481ec815b 0xb32073c299052e)))))) (q (q (q (q (q (w 0x2e8437582911a7e 0x10ec1d8802301ce 0x82413b82610926 0x50c039860a8047) (w 0x64481407380f2 0x50e2608cb080f3 0x94c5dd8af5169d 0x82e00088ba82bf)) (q (w 0x2aaa114c001116d 0x7bc62e845d07ca 0xaf62318b2e84ef 0x1222168c04511a9) (w 0x1ae459143018986 0x58c34d4317849a 0x17c415b41638266 0xdc4263845508ae))) (q (q (w 0xae0158848856f 0xcc64e68b7b1a59 0x228a1b1c0010ff1 0xe4645c86210366) (w 0xe963fb81b30ff9 0x22cc414819317bd 0x6c0c988168767 0x1640a4401b8366)) (q (w 0x2fa42e8812c87cb 0x102e1d287c6825b 0x239445a81b30fd1 0x162c2f58588881f) (w 0x6cc40b441d90b6 0xcf40de812c88af 0x22cc00088a2825b 0x16341b8852a88bb)))) (q (q (q (w 0xa842fd86948913 0x1314238860e898b 0x14cc51a44dd918e 0x17ec53f44f18c02) (w 0xa0c6c445178542 0x22d447283d10182 0x13743f485170a6e 0x12341ff44dd918e)) (q (w 0x112c34c81b7092e 0x7421280950626 0xffe06880ff0002 0x4bc032884d0f89) (w 0xffc45a851b08da 0x159453888d7093e 0x23fc3f480ff01a2 0xcc4638001003a))) (q (q (w 0x1594563451789ba 0x146e28b88c70a6e 0x146c45a812d11c9 0x231a28dc4dd0066) (w 0x15cc363452b8a22 0x1d1c34484050c4e 0x6f41308c070ea2 0x1d446b789068a73)) (q (w 0x1b0c58b84051672 0x98447f8573046e 0x11443894545837a 0x249c3848497091a) (w 0x23f42a286cf0da6 0x22d408488e51342 0x14ac46b847100a6 0x98428b811f0a36))))) (q (q (q (q (w 0x7421284dd0066 0x23fc04a88c70002 0x2cbc3bf848a80a7 0x35bc4838533056e) (w 0x1b4c248874d11ae 0x14c235833d0c02 0x35bc5478aa6856f 0x2ce40a4890700b2)) (q (w 0x31c06a886f162e 0x33d42b982370182 0x6cc207846b056e 0x23fc04a833d037a) (w 0x239413088b500a6 0x2434654840e856f 0x14a15bc053056e 0x103e15b80330d9a))) (q (q (w 0xadc0198a8300a5 0xcc40a805288a3 0x1fa420788d7056e 0x11e029804708a2) (w 0x24c2029c4a10795 0x33cc6b742b78542 0x1db21e5c1bd19ea 0x1392207c76f0952)) (q (w 0x10de2ab856f086e 0x16415f87a91a59 0x1afc34481490a9e 0x35bc1e587510182) (w 0x3544374451837a 0x33d42b982370202 0x29dc3448a23052e 0x122e0de8261012a)))) (q (q (q (w 0x116c250c1150c15 0x1c341bf834d0862 0x1efc17e80690916 0x13241f48415008e) (w 0x222c0448a6f19fe 0x23cc4028825165e 0x180419e849b08a2 0x98459c81ad0b6a)) (q (w 0x177c22a86cd0066 0x2452044c2a51362 0x1e440b8a6912ae 0x2ce40d685b50112) (w 0x2263668033054a 0x6ec1ca81010cf9 0x1afc0f5857f052e 0x1a456f81cf14ee))) (q (q (w 0x1ee45c186470f46 0x207439e82fd122a 0x22446f88db114e 0xfa413080470c46) (w 0xcc24f84c90982 0x1b342da8a6f19fe 0x2ce40d6802b012a 0x1d43db4089854a)) (q (w 0x34540a48afd0ee6 0x155c13083cb0182 0x22944688d59067a 0x125c24680891192) (w 0xa940158b390936 0x17c47e8d428113 0x8dc4378aa71452 0x1d4435f86890ae6)))))))) (q (q (q (q (q (w 0xf2c28980c701aa 0xcf413080950aae 0x2ee42804101837a 0x2cbc08087e3165a) (w 0x187401987d50fb6 0x2243ef87d90d9a 0x11ac23187d88113 0x100c40d40898112)) (q (w 0x11c24d81690ff6 0x14cc51a883d0066 0x7ae152883f0c02 0x2344080849b1ab1) (w 0x22dc46687d903d6 0x7ae46489730112 0x14dc01981011149 0x234430c861f0bf6))) (q (q (w 0xa940f58b391192 0x7ae30087d9119a 0x32621bfc33d08a1 0x10144f88573046e) (w 0xf2c3a88a770d12 0x9842ab80951482 0x22ac21c8237837a 0xcc130837f1146)) (q (w 0x93c30086190bf6 0x1104697803c8797 0x14542468a6f093e 0x1c9c3b784251156) (w 0x8dc1a183cb187e 0x155c1bf88a31156 0x17ec0198261049e 0x1f5201ec6010c32)))) (q (q (q (w 0xcc01e87df0202 0x180412786190bf6 0x11a01ec1eb0112 0x16c3e4801714a2) (w 0x1f1c280840d128a 0x177c2ed85a10936 0x14dc3568b3b06ce 0x1f541f985dd0c02)) (q (w 0x1f7c3eb80330202 0x22401e82a50542 0xc2c008403d83d6 0xc1452484490b1a) (w 0x5a43e4805b040e 0x176c2ee85df0122 0xd0469387c7008e 0x1f5c3f1849b0a66))) (q (q (w 0x18ec30082a50f9a 0x376a11bc01906f2 0x90c03f8d2b004a 0x3041bc8a5d167a) (w 0x13ea012c059025a 0x5a435580471522 0x474412807f0172 0x323c0a4802516d6)) (q (w 0x4b45ca80c119fa 0x2ce40d688c10fc6 0x641bc863b046e 0x946298032804b) (w 0x7ac0448601007a 0x24405e816c804b 0x5a43e484030c22 0x14e4281885b008e))))) (q (q (q (w 0x3040638d6d0cf6 0x98409686fb0212 0x18042998a350066 0x1f343ef863b012a) (w 0xf623887d7084a 0xa0c06084350f29 0x4040198557012a 0xf46e287df0fc6)) (q (w 0x9423889730fae 0x1f6a012c1eb0112 0x2464502403d88e2 0x12bc26b407f8b32) (w 0x125c49389570a0e 0x1c143818a770d12 0x14c41a683830e1a 0x1a41fe8233079a))) (q (w 0x20745868a5d049a 0x1fc023862314a2 0xafc1718af5045a 0x6b404a86010a2a) (w 0x98424d87fd0b42 0x7f884a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2072663),(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,1148554810285105353),(12,16711024712),(13,626458111999009194742145818646),(14,16912449623),(15,59380540940341),(16,126457260597391),(17,34897143139930296369725080147886790609913633873945),(18,9187518948947534807064),(20,9002839869819446263945),(21,1121523315238314168),(22,103364630364293),(23,6936718951975306297477),(24,463926290513338390),(25,1474612),(26,13134644792563942072373),(28,1139544862317985954),(29,138550613057660),(30,1121520016836821016),(32,99512312578073),(34,138555177050236),(35,139654688727166),(38,792725353370058887),(39,981897982156275784),(41,1540284404982276118),(42,1121523316043743433),(45,9224385467181551575197),(46,3800358069446904061959),(48,9297848144166682435708),(51,1117002668414541833),(54,968384433152532615),(57,594276508267539988822457745554),(59,7674750854955835465861),(60,16107044936),(63,2787932109439823818258395462574285194378420277),(65,779206857906569349),(68,9187518998427168669720),(69,945862059296734858826667008094),(72,623994626140793125588354482333),(74,67),(75,6862963503626974257287),(77,10939588632),(81,69824827244575),(82,7564070381167729320071),(86,4686035996356250951705),(87,15976492714780099649589),(88,10404368998033204142103),(89,124824616366432827151122451),(90,972878684850643080),(91,65893393982525407459713164),(93,12987016787982039588881),(95,968373436022988947),(101,963825851366449177),(107,26296571781038489540403204),(115,767560304968328314635841404950),(117,98966516703367),(119,6308138903785235151489875489054745),(121,1540278906014343187),(122,77078097884002593556127901),(126,486445391383232557),(128,4612194983466175635509),(132,391858252457328647),(134,594276508267661589311132983428),(136,1116980129031184516),(139,1117010915759415428),(140,74357461301979076927676551),(141,80273342496881),(144,11437206526574226251797),(146,13209264929291949719559),(148,4685644149102332813320),(150,55530236583956),(156,1396185706828914713),(160,136899466231880),(161,1085491219953017033),(166,1148519071861719197),(167,10404391531424638009371),(171,9076811514592278274183),(172,1139513522008613011),(173,16980271292),(174,26297162171447533184950280),(175,8892127869733161902228),(176,116010960257179),(177,626454483118472871928022597640),(180,69824827269151),(181,67101360449850463841599636),(185,75263934134592488791523475),(188,28412044382406501225152534),(196,8191210155471250104462),(199,6896289168210392970453460357005316),(207,229260254863442),(209,6287809446716622969688732872097796),(210,140204444491991),(211,1040449724912705683),(212,563012082606710813),(213,1040455223679312073),(214,1966243),(215,9076843046386605293731),(216,4685981958111276474399),(217,55530236583961),(224,1121523314164293729),(226,828761848849604741),(227,11544076420),(230,262474420603587145679784525828),(236,77078356133924276428005582),(237,9408924972109419585698),(238,139103322169497),(240,900767759062179865),(241,1477242805083996177),(245,9187519003374970994712),(246,37480611392548597034950684),(249,1261024939771871249),(250,16979828845),(252,262463237744553761984097738756),(253,6788973845004851929189),(254,124830151204862002941583385),(255,102266259734690),(257,463918595878305799),(259,74055598637826859120976029),(261,139103657705574),(263,38085775481317438519959605),(264,2213847997219260776468),(266,9002839869819446263940),(267,13134644792563942072388),(268,1098981675722277045),(270,13209201878897367883780),(271,16913375373),(272,122408425186410819356295234),(273,1333127614658977809),(274,1860056472676524126),(275,153933775577093),(276,139103255052384),(277,68623971425745345577507974570825662468),(279,1134975280717668377),(284,628947897750361596845895565510),(286,1387226338746081305),(290,1783483730447704081),(292,4990062092083231716573771790172182),(302,2535563670041801901107178155163652),(308,3911007009242331013124),(312,10330613559580342558742),(314,70125372302027993497272452),(315,76775645059141412754530449),(319,131955757547617),(321,136901345648788),(322,9408970003156884193442),(324,131951865233495),(326,1139511872942522516),(328,119688342092277903713206338),(330,628947897750361596845895303334),(334,8523364151435908554902),(337,9187586568370605432985),(339,1148557008704086178),(341,170428396429334),(342,1878140139612839956),(343,1139547611433017497),(344,626472017819405321832511357116),(346,34156213174253781957345348),(347,1121495824024707220),(348,534855084371945943980223701127),(349,99516339667092),(350,136904298946775),(352,14905446626656480772125),(354,59157582676319694354885823030704128004),(356,7969898764533369086087),(357,32038784983802034472189980),(359,56631627333685),(360,138555176222816),(363,140202833739935),(364,1477234008990973969),(365,9335151512108940935325),(366,104465752760465),(370,963826950877913108),(372,3481969),(373,136351858229301),(374,12101501009351378804744),(375,1603338098971279413),(376,1135011022027219100),(383,252565762797351157964472492038),(384,1148544913673773246),(385,56631627259929),(389,132506252411085),(390,7674768869354344947848),(393,1261048031395127318),(395,4169450593400995913745),(397,3468379712770348843016),(402,56631627259924),(403,1013428669253066777),(405,1860034479557951510),(406,188022797295635),(407,136905372737737),(408,732933046185504256289560502296),(409,9187550532977523581025),(410,1657386792527863825),(416,1148554810352263384),(419,609140554521360683072675758280),(420,1013428127551529110),(421,13691822212),(427,38387305766268417840873500),(429,1337638915230441525),(430,9187491968584946090036),(431,1139544861982810300),(432,56826647007790112698964401252653539334),(433,139102583488540),(436,8892235962171398430856),(438,9335065929424181543044),(442,1139542659737821205),(443,1035941177416278150),(445,9408947495057036656859),(450,3657466509065925752195006043365936717879115780),(451,609136927743874817037295599753),(453,9408974517204690936015),(456,9335016381578654433333),(457,68010121106629811141541912),(458,15053020595190753755202),(460,923326993851793540),(462,11678310551),(463,391851654515171353),(465,140202833797321),(466,900805690938064921),(467,972878685790216327),(468,76469244018512719029411860),(471,4686022494356817559590),(473,693322591705857941982691926038),(475,7785431311701242953865),(478,139100973105333),(479,4686035998007800348697),(483,108210962383546307593183300),(486,4685981949314176983088),(488,454911396019380244),(489,75264192569184845055852696),(492,8191340761509711290510),(494,34156213174253778937184276),(495,9408965512753544028359),(496,1085471976150442146),(497,1333122119449739289),(498,972878684850651145),(499,1333122119449837585),(503,1139543209225396386),(506,1121520015763513489),(507,16980222125),(511,3911142137024307699737),(513,1085468676138983581),(517,900805697582047260),(519,7484488950236605767855424013516804),(520,10331077480369338105876),(526,1148554810352263358),(532,77078356174465470240850082),(533,29319919473868719394070550),(537,15101313105),(539,15385147569556372922421),(549,3210062260737734287380),(550,93701159823486683441709081),(551,6288019919194387083114426438664196),(553,9408924972110761762978),(555,7379409253753839403033),(558,117661166960712),(564,963880278198763545),(569,117661166649369),(570,170980971159605),(574,34155733401263733253373960),(575,5152341173534668555024111376777366),(577,16980090932),(578,76471605575623301466964127),(579,2287567419519688425480),(580,8892375605649576943782),(588,1144037465621373086),(592,8855405513423243591812),(606,2150173131189928875084353894891550),(607,17614218290707897049534109230584676396),(610,136904701575349),(614,262474421858096359176795267092),(615,1013432525396369508),(618,1004420928095117412),(623,123155772317792),(624,1261061227816362001),(625,9408924967162288111778),(627,8523368657784918974599),(631,1715931938080210966),(632,136905372786869),(633,63473212944555885574409613688323981356),(635,1085481869137510536),(644,1884387),(645,262470492037476332790977060868),(648,139646433239127),(652,136904298856601),(654,1724939137335214118),(655,1261021641035636744),(656,6530877072654526980236),(657,1544790201082462228),(658,1013428677844271263),(659,67101913865684573723173006),(662,1148554259388358860),(663,1085491219885858953),(673,195719848542213),(675,1391626030229389320),(677,1860056473481887838),(678,927846537203146886),(679,1387164214594281522),(680,563012082741321781),(681,119996218070688392208875524),(686,309519165997544756919495245870),(688,65804250032558405567460275649654571066),(690,794711),(691,13429788191944442740780),(692,15385147566807593812028),(693,1144046262788145343),(695,15385147569556372922388),(696,138554573168812),(697,1387177408264028205),(702,1612350795918622767),(705,136901949825181),(707,1540300897656692758),(711,7969961814928152273032),(713,7895909108658213396501),(714,846763051877277829),(717,30528439411059537521967124),(718,131957436235919),(719,12081062043),(723,75264118746180302954217619),(725,1823994134646661126),(727,828732157337575477),(731,262474119257666047147497807878),(732,9408947495606993428642),(735,572013784303312944),(736,1860038328989302806),(741,16913186940),(742,4685981958111276752969),(743,12544240871071811928084),(747,1927607717301207090),(754,4685981949314176983048),(759,1771049578256566239240),(762,69823657410009289765077124),(773,131951194325124),(774,1013428127618637983),(779,1950098774047359001),(781,140204713083037),(782,1121523315909517513),(783,136904768684216),(784,139102583455768),(786,170431214952470),(788,1139544858492682397),(790,11474446833129337110566),(796,463918595274326038),(801,117658214178902),(802,9408947495057036632279),(805,16980476092),(807,1387141674538803225),(813,8301935622919599751193),(818,140204443983974),(820,140203706269886),(821,139105000128669),(822,572017632392921147),(823,9408979022448215990296),(826,1787965337157812228),(827,2535563663694314068745031096877060),(828,572024230469492798),(829,1823994134176776196),(831,16980549846),(832,309517049233599241753842589702),(833,1396185706023608345),(834,3481897),(835,153933305790469),(836,3547445),(837,1139547611097391305),(838,124826092160020613624643610),(839,1112492474403037348),(840,3514641),(841,1139547611097522392),(846,76473745641158272823558241),(848,3514649),(849,3547417),(851,1148557008100319422),(852,3318043),(854,1121523315305422983),(857,3350817),(861,2433305),(863,3547433),(864,12618036865013211799574),(865,1783483730447679532),(866,14942340130748496445506),(867,1819512527466643500),(868,1842030525603495980),(870,136904298913973),(872,2576175538829833547625511677968428),(875,13422338053),(876,314473646385412919117069566022),(881,38388006967746292265304095),(882,218259904036963),(884,9408979022450364006557),(887,14020097521898996146236),(888,16980050101),(890,74357719596934552016502918),(891,3252551),(892,119998505593084561550655492),(893,369335305175973893),(894,1771058585455820980232),(895,16980549732),(896,1139547610426384585),(899,1148550411634614491),(900,3481929),(901,3800421130838011592726),(903,1878068121400131634),(904,1945622115810689074),(905,14610298737421724516418),(906,80273342496868),(907,900800198816596040),(909,123709555400863),(910,1261061223655587857),(912,3514709),(913,8855419053362740609158),(914,163281033789465),(916,3137879),(918,3800421137436625059871),(920,1387141674538803220),(921,1085491219885858916),(923,16980295780),(924,16912711777),(928,963850593599782998),(929,1035908187637710950),(930,684627416702812184),(932,3416421),(933,14056927951404959326309),(934,3481957),(939,3449191),(940,3481959),(942,11363757328498918924313),(943,139102919237789),(945,61147003104704680988997221355635703874),(947,2693503884329320914966),(948,1008886589873487968),(949,13577366650332836921392),(954,972878684850667653),(957,1860053722890649650),(960,1261055729318699028),(961,1531279404146696212),(963,16980582581),(964,51177427936563469212387987540404125700),(966,3416445),(967,136354073264332),(969,12616982577),(970,1531279404482240532),(971,1400659619843612694),(972,9298194910891219525652),(981,2693463353032186208278),(982,123709555318929),(983,1121514518205628597),(984,563012082606768181),(990,7969822186296669511815),(997,139104395829405),(1000,1144046262788145329),(1001,170437120942133),(1008,1842008534095642628),(1014,15101264079),(1016,11474338740137854648345),(1018,210560637878294),(1025,3800484182883270164497),(1030,1391668916484743172),(1031,9076770979996205047879),(1041,1477224663142137881),(1052,1148557009912266936),(1062,1013431976446206097),(1063,1148555360644874430),(1065,123709488226505),(1067,1117016417612955807),(1069,1148554810352263394),(1079,32038969451238373051219972),(1085,12654930360857547841604),(1090,9408884439714182652111),(1092,13577312605485356417069),(1094,170432825565231),(1098,170428463259667),(1100,136349240836228),(1102,1112492474403037317),(1103,1387137825643855877),(1104,102266460979345),(1110,14093884498193834369118),(1127,9150598492536249188497),(1134,1612356293946564646),(1146,1787976885251268612),(1150,1787965339506745350),(1159,12618036868861838114889),(1161,1720444885033271358),(1162,1720444885033271327),(1163,188022797295638),(1164,140200551743650),(1166,9408924972660920205478),(1168,169328817643545),(1169,1098977826827378841),(1170,9408812373322977894601),(1171,3383639),(1173,1481735960290443286),(1175,3383607),(1177,2287634973514098982932),(1178,279252316102795286),(1181,1071984270166614182),(1183,14093884498193834369086),(1184,140203706269907),(1185,1842008535035191302),(1186,981897982155882520),(1187,154487692648470),(1189,1544804497485185046),(1192,170428463489046),(1195,3383679),(1199,8523538463),(1202,828761848111423633),(1203,76472860107361394691244233),(1204,105014904504479),(1205,140204713124028),(1206,13208377720165559361615),(1207,1121515614495309896),(1214,17114833077),(1215,1139547610493419735),(1216,140202833805471),(1217,1860038328989499417),(1218,1148555360443490463),(1219,2941271),(1220,2548021),(1221,3416405),(1223,1139547611432943800),(1224,999917878961578119),(1225,9335151512108135604381),(1226,16980590773),(1231,9335151484072333951121),(1232,139651399532613),(1233,132506252411081),(1234,169328347742233),(1235,13208440776058034905161),(1236,136905774579798),(1239,262470492037476332793191841836),(1240,1121530462735098040),(1242,16980549684),(1244,9002857885867424587923),(1246,9076901584935490994326),(1247,1148541610709139598),(1249,139104999612573),(1250,139100368904340),(1251,105015844151461),(1252,3416373),(1253,1396163717401845785),(1254,109961364504585),(1256,3025572302003441532948),(1257,119307279974472),(1259,196268329041940),(1260,3726683700737352171540),(1261,1008925626965622871),(1262,138548666441752),(1265,3383655),(1266,2941285),(1267,1720444883154198590),(1268,1878038432035807252),(1269,1148554810553467064),(1270,7969700589106730524808),(1272,170430141186055),(1274,139100570386589),(1280,103366442475687),(1283,7969898764533234868357),(1284,1116979029519540358),(1286,3449161),(1287,138554572144737),(1288,1261061223655571473),(1289,4686022485557972975654),(1290,1117025213840294047),(1291,16980025497),(1292,1117016416606322847),(1293,132503500660909),(1297,170428463489062),(1298,3514711),(1299,2810167),(1302,139099966333085),(1306,136905708339381),(1310,4686035998005518450719),(1311,85772108308504),(1315,11678310534),(1316,9076870068535266394286),(1318,1148555905367113890),(1319,828761847909613584),(1320,69827377684511),(1322,3468379744108309430294),(1323,1035913686403563541),(1324,3514697),(1326,828759099332354205),(1327,4169401061500937994257),(1329,117653515968549),(1332,1855551773537509429),(1333,8191210155471250104470),(1334,1080973870121197640),(1335,136904298971289),(1336,51682885410841),(1337,1477220814650114073),(1339,3547447),(1340,153933775577095),(1341,12101573072442572193817),(1344,1148557009711120574),(1345,136903627546777),(1346,132506252460177),(1349,103915996954786),(1350,16980402364),(1353,1387137825643986969),(1354,571986291881926681),(1355,198092471764557110219083251720),(1356,1139544862251245772),(1357,1396172513494687769),(1359,900799097895395409),(1360,1148557009576845474),(1362,1261037034869563397),(1363,1333121018595950600),(1365,7674638263315883761806),(1366,463918595072901145),(1367,34155733495842073133391892),(1368,1121499673456427156),(1369,1085498367650930864),(1374,14020088513050473570349),(1375,123709555318985),(1376,4686036006804967432286),(1377,4686022496006420807727),(1378,136904768757913),(1380,8523404687681248616600),(1381,1333105625097617433),(1382,4685936913318104653886),(1384,855785096418181265),(1385,1148521271421845649),(1386,74356907868128919269482655),(1388,846777897163399316),(1389,14093884496544566927454),(1390,38387564232372776082063408),(1391,38388006967750141026107440),(1392,3137895),(1394,846771848238760081),(1398,9076811514592278274246),(1400,30528992813381748808515604),(1401,1603336999258267693),(1402,103915527094429),(1403,1148555360443572383),(1405,169331569164341),(1406,508966136420270097),(1407,139650795937950),(1409,13577312605488510771273),(1414,828717309031055376),(1415,1878056573507878932),(1418,2576175538829649066685521377902640),(1420,1603338098971320373),(1421,38388006967746293204910118),(1422,1720444885033213983),(1424,1148550408480137378),(1425,1333127614524760081),(1428,1085470876638658719),(1429,423386197889818655),(1430,1085491219751690447),(1431,123709756735703),(1432,86871619854359),(1436,1121528813870317752),(1437,9076843046387410583686),(1438,828751402549616785),(1440,13577312605488510509093),(1442,132503769120913),(1443,1062963875027189829),(1445,16644276349),(1446,846777897163235461),(1448,9076843046387410083975),(1449,855771350442295391),(1450,38388006967746292735410224),(1452,1022420481855627428),(1454,1612345298226176073),(1456,140203907473567),(1458,7674750854955969683591),(1459,1612349146651205670),(1460,139104932790453),(1462,56630687875097),(1463,9408961008054606307512),(1464,846767450192248965),(1466,13208332683068834390054),(1468,314474553079809151437581451295),(1469,1080947483116707864),(1470,56630687899673),(1471,1135039057157390385),(1472,1080973871395962929),(1473,131951059828785),(1474,1085468677414076575),(1475,12544155305428878786569),(1476,15101263967),(1477,139100905914530),(1479,1720444885033402430),(1481,1139543209560907938),(1483,138551887888453),(1484,13577312604388260708369),(1487,15089733919008555704326),(1488,1787965337627713540),(1489,1612358493171146853),(1490,12617908287),(1491,139104597016763),(1492,138552827191382),(1494,1130522268155822230),(1495,614081131044552415654418989201),(1496,1396149972701011993),(1498,140204712845471),(1499,11879620740),(1501,132503634845858),(1502,1117015317564457119),(1503,119860593524836),(1504,139104328327316),(1505,15053106172379766816834),(1506,1139531116677685405),(1507,140204444549301),(1508,3023129),(1509,8744693552372574724238),(1510,136351925542928),(1512,1477236208484032537),(1513,170430141087763),(1515,140200350449823),(1517,6494033123002691993736),(1518,7969961814929628668051),(1520,16913465441),(1523,9408961008054606168217),(1529,1603340847884836937),(1531,626470506219228777598032273553),(1532,1103503968993730758),(1534,1261037034869563414),(1535,123709957939353),(1537,1837526928593633346),(1538,572024229797994543),(1539,1603336999258365988),(1541,14020088513049668231213),(1543,1080973868241920017),(1544,1333121018260299781),(1545,4612163442870050668548),(1547,13577366650333441073200),(1549,1144011620587798544),(1551,8052884167513039545320817406713877),(1552,1396143374825938969),(1554,4686022494356817879087),(1555,1819512526996881452),(1559,24181209923189713613799432),(1561,463926291520061448),(1564,132503903371409),(1567,1878060425019826196),(1569,136350046085207),(1570,138553900974177),(1571,12147990681),(1572,9076798001593969721415),(1573,9408852905719624155286),(1574,711652314142883973),(1575,1720444885033402462),(1578,923341288241266833),(1579,1062184593451138331420399943700),(1580,963857187447447575),(1581,9408852888673972379805),(1582,1144046262788169902),(1587,981886983952621719),(1590,132506252460237),(1595,508966138299359249),(1596,1148550411634221218),(1598,7969961814927749578899),(1599,16980517037),(1604,13208377720165357969481),(1607,972878684850651271),(1608,140200350515359),(1609,16980574422),(1610,2576128491667288936085707345477676),(1612,262463237744585288282276012038),(1614,846778996876394641),(1617,463926291520200712),(1618,7010609527006506008721),(1619,12101573059248096747537),(1620,139104932782233),(1622,1116925696493879304),(1623,1013428677844263057),(1624,1085491220154343625),(1627,846777897163382932),(1628,132506252288153),(1629,1121499673456427141),(1630,14093884491595690663998),(1631,13208332681418627137543),(1632,16108069005),(1634,1148555360108077278),(1635,1080994215314563220),(1636,1139542659737821332),(1637,56630687506439),(1640,1148548761964372158),(1641,423386195876323348),(1642,1396185707030241305),(1644,1333105625097601049),(1647,15101198431),(1648,16980476061),(1650,1148548761964232863),(1653,15238406781248626540566),(1654,7969840202894403616901),(1655,1139515721770090655),(1658,1387164214124494868),(1659,169331569106964),(1660,9076770979996205965462),(1662,1121520012542263444),(1663,123709488234649),(1665,9187325324955051303060),(1666,9187564043226247004313),(1668,13577312605488510918735),(1669,1116971874639929369),(1670,136905573982361),(1672,1121530463204991192),(1673,1121530463137759433),(1674,1121515064739938452),(1677,12618144951404268347417),(1679,684616420914790424),(1681,1878068121400131637),(1683,1121530463808970968),(1684,32040113239455028809351172),(1685,454896551270416392),(1686,1333121018596032520),(1687,1657386792527716423),(1692,170431215026229),(1695,210015244501051),(1696,6287861445940965769256792995545094),(1697,1783487581959700529),(1698,1783494179029631042),(1701,846776246755074196),(1705,196819964190790),(1706,12027628456416746201094),(1710,1035947774888738918),(1713,1148522921024987298),(1716,1008905282778824725),(1718,98966516727829),(1720,8264848494286016135264),(1721,76470978287233507569860753),(1723,7969822188495894134931),(1725,1842008533156143110),(1731,136349912072213),(1733,1008892088639291413),(1735,74357830281905344559308966),(1737,1117016417277452433),(1739,132506252411025),(1742,130307229204685),(1743,770030744659466982855438155796),(1744,767596575768736796380150349846),(1749,9150657044827889516646),(1751,1148554259522642124),(1755,9150598490336890831049),(1758,37782842924017846845816876),(1763,1121523857275748376),(1766,9076843046383383339107),(1767,614085362469514625425756889238),(1771,37480611401557445557133340),(1776,572013784303312916),(1778,7047120136058947551240)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755178 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25469186e51a89 0xe0c21f89128173 0x1b6c382879b052e 0x2c3403483fd0172) (w 0x236c3118a51079a 0x2e621282610936 0x316c40e8b891655 0xbcc12180b9008e)) (q (w 0x1ff403f831d0646 0x17742fd80330936 0x14dc30c88a70bb6 0x1f6c45c8dc7054a) (w 0x14542d081ad007a 0x940f580890c02 0x237c1528d04807b 0x7ac012803d0fb6))) (q (q (w 0xabc6548228804b 0x251420a8330807b 0x1b4c34287ed0a02 0x2f046b6407f99ee) (w 0x1f6c03f80898182 0x118c15e80331a4e 0x1c042fc86210d9a 0x94168803d0fb2)) (q (w 0x9a414d40258c02 0x334201ec095052e 0x17ec151407f8b2e 0x155c19e85688173) (w 0x47625085f4817b 0x9e404a82c70ced 0x47408785f483d7 0x8b62488024823b)))) (q (q (q (w 0x11f40a4806116fd 0x30468a83e5021e 0x2414459812d172e 0x11ac47181bd1672) (w 0x32a401d8033054a 0xa94012802b045a 0x18641d86288057 0x4030849306c5)) (q (w 0xa9401285cb0bf2 0x358c568402b8056 0x8b4015423795a6 0xcc044812c8057) (w 0xac11687e70f0e 0x363a044c02b0fb6 0xac416d8a8d0382 0x14cc30085f905ce))) (q (q (w 0x1f6c0968d6d13ba 0x180451a80330f9a 0x9401580890a66 0x344423387d68113) (w 0x1f5429b85f90002 0xac4ee802b0112 0x340c0194025804a 0x22607f8c588057)) (q (w 0x30420e0c0110e45 0x22e2116c6870d76 0x540e040cb8196 0x1eb45978caf0383) (w 0xfb4697837c849f 0xca134c76f0e0a 0x28045244279898a 0x32ec0e342a38a52))))) (q (q (q (q (w 0x8cc294893b16b2 0x1fec16f83191402 0xc140f782a10936 0x2f1c0238a511036) (w 0x11dc29b8229003a 0x10f413c8025023e 0x9d2119c0330c02 0x2d4411c8c5d072e)) (q (w 0xf211cc36f0546 0xd143a882f314ee 0x3044ec850f0632 0x2d6410a81b5041a) (w 0x182c11c85f30a06 0x8640ff8201038a 0x6b454589b9119a 0x23242ab849b0ff6))) (q (q (w 0x109429b8bc70466 0x3fc23b8229003a 0x9408f8601087a 0x234415082790bf6) (w 0x15ba0e2c03309e2 0x1e1c15b82d10182 0x1c1435f8b23036a 0x32743db81e30e1a)) (q (w 0xa842fd80250432 0x119c452833d035a 0x234413c81c5116e 0x6d601982df09e2) (w 0x121440d41e389be 0x58c0c683bd0646 0x1ac0f182d105c2 0xcf40da8d8b0ff6)))) (q (q (q (w 0x6b41508025023e 0x119c452803309e2 0x232413c81c5116e 0x271c6cf8da0836b) (w 0xc8c10c80c105e6 0x1ff416f82830b06 0x22e446d80ff0936 0x17ec3668025012a)) (q (w 0x20046a241c58542 0xd3c1aa82830cea 0x57406080cf018a 0x9404a806b07a2) (w 0xb440e2833d084a 0xcc0da82a10de2 0x804497803c83c7 0xbcc48c822d0d32))) (q (q (w 0x160c0608b810822 0x1fdc0238283046e 0x7140f188ab0cb6 0x13c40d686f105a2) (w 0x6d413c846d0542 0x126c01280ff0066 0xcc15086f105a2 0x6d4366846d08e6)) (q (w 0x6d613c8033004a 0xcc0da80410049 0x9408f89db038b 0xde40da84e904f2) (w 0x83660787be83c7 0x12941a7892b05d9 0x172c23388b2842b 0x8b65e380328453)))))) (q (q (q (q (q (w 0x22aa0dac4910369 0x154a119c8bd08ce 0x25453c82271af6 0x8a400081c4844f) (w 0x6d613c81e3036a 0x6e22b80f70035 0x19940e2c5f91541 0x8e602381e38a2a)) (q (w 0x18ec22e846d116d 0x168400c42758002 0x25453c8d2884f3 0x113c4f3850a8507) (w 0xb9c293831f05e6 0x24c14181990fee 0xa0e41b80950782 0x13c1fb8969133d))) (q (q (w 0x13e41b8bc505ce 0xa0c2938ba51129 0xb9c02780938126 0x1b5c1a184930fee) (w 0x1c8459185cf0f66 0x24bc4ab86850d42 0x6c36786d30daa 0x9844538cf5037a)) (q (w 0x406882330bf2 0x22bc41b81b5004a 0x119c452823904f2 0x136c027401b88c6) (w 0x1b3c4978cd5102e 0x3442fc826119ea 0x119c11c81b5004a 0x124c3d987f70036)))) (q (q (q (w 0x9e445780250176 0x127c2318467114a 0x1a2467a401b8036 0x344130801b0e7e) (w 0x119c45381b5004a 0x98458786da8037 0x6d400088b901a2 0x411e40bb804a)) (q (w 0x192213cc025036a 0xd0c5d082910116 0xd8c2e782e7068a 0x17e404a8a630926) (w 0x18ec22e853701a2 0x1c8436789571172 0x6c13a82790daa 0x6d400082330472))) (q (q (w 0x2a3414a408b804a 0xb9c5fb831f04a2 0xbcc0e483630f6a 0x254414c8199033a) (w 0x1b54350808b17fa 0x2ec66a881904f2 0x117441d82750a6e 0x180411c86510036)) (q (w 0x6d4000863b04c2 0xde41c8401b804a 0x9408f80010036 0x64c54a408b836a) (w 0x28b41ce845e8177 0x12242c6833309aa 0x1f2c5e28bbf1592 0x47c30087fd103a))))) (q (q (q (q (w 0x14cc0458463004a 0x6c24980bb0366 0x23220c9c1b5004a 0x6d40c982338366) (w 0x22c231801b004a 0x9462cd89d08327 0x9f40f684ed1a7d 0x27a44ab888d0266)) (q (w 0x1c0c53b86a30d12 0x208c249870d0e0a 0xfe403580d104c2 0x25a413b869c83db) (w 0x6b432888a1063e 0x2ec40e819305ce 0x184c5d38025036a 0xe943dc8b0d05ce))) (q (q (w 0xde42fc8199033a 0x6d405d801b0366 0xb04073419d804a 0x2e8413e8921111a) (w 0xa4411089c9125e 0x4cc557869b0d32 0x7b419f8339033a 0x1ac0d988db11be)) (q (w 0x64c0688261012a 0x940da863b0036 0x6760d988de8327 0x88637086a1025d) (w 0x940da81930465 0x8e404584630036 0x24bc0908cf48037 0x2a9c35b86b51392)))) (q (q (q (w 0x33d2045c06b04c2 0x344c1c841218a8e 0x47c0da80010bf2 0x24a0c9c01b004a) (w 0x1fdc02782e709b6 0x1a8459184930f66 0xd0c49789570d0a 0x1b3c36986d50dae)) (q (w 0x205c0de8cf504a2 0x17e413088a71156 0x34400d8693035a 0x940da80bb0326) (w 0x21bc5d087aa809f 0x24e13080950d86 0x92c0db872519b1 0x279c65e87128473))) (q (q (w 0x79c18982931742 0x1b544ab86850d42 0x2544d286cf0da6 0xa4469f427580d6) (w 0x223418980931742 0x1b5449789570d42 0x16c2049c0950d9e 0x1e7c50982e903be)) (q (w 0x159c69f862b05ee 0x1bac3b08291059a 0xc4c0998ba10332 0xfe40688261012a) (w 0x9d411c806b0366 0x4ce0f6833f0672 0x108c213880f09e5 0x255c384802314f6))))))) (q (q (q (q (q (q (w 0x1a6434f898b125e 0x8e404a81330d36 0x7b419f833904ea 0x1a8407883128047) (w 0x8c49086d50126 0x7b419f83390472 0x180402781b311b6 0x9400d863b036a)) (q (w 0x17e468940238326 0x674457404f8036 0x6d4023804f0046 0x71400d8693004a) (w 0x8e00d8693035a 0x13e46481b31149 0x24e06883a908ad 0x4ce07b879719a9))) (q (q (w 0x1c6c049881d114e 0x940da8193009e 0x78c02380230036 0x6e2fc801b1a26) (w 0x14dc30086ad1675 0x109429184448047 0x22dc46480ff01a2 0xdac2e5849104c2)) (q (w 0x940da8023069a 0x124445b40238036 0x8e02a80228127 0x2c8c280841b0f69) (w 0x3442ab8c3f0d6e 0xc7a02ac8b914c6 0x92415f87d10ad6 0x3fc1308425073e)))) (q (q (q (w 0x71620681c08327 0x940da819300a9 0x168430e801b008a 0xd9c1a683790032) (w 0x177430086ad1676 0x15629b80231a26 0xde400c85a1002d 0xd82011c02300aa)) (q (w 0x11ec46689d10762 0x29c4248842513e2 0x249c49780d104c2 0x145404989a50d9e) (w 0x8a4233846d004a 0x6f41bc801b0046 0x18c0904055836a 0x12444644193819a))) (q (q (w 0x8c114846d03bf 0x8e02a83790036 0x29dc34481eb0531 0x8bc459405584c2) (w 0x6d400d80250046 0x486035812083c7 0x1eca0f5c49103c5 0x30fc35b8b23049e)) (q (w 0x168453688a7037a 0x6d4452801908c6 0x6c1688023004a 0x3dc38d881c83db) (w 0x132466a80468453 0x24bc38d84fb103a 0x6cc11483130d32 0x13c2318025036a))))) (q (q (q (q (w 0x9406881ed0046 0x920f6c1eb036a 0x8c0f688a30196 0x2cc0bb814e83db) (w 0x6ec0d186f9085a 0x1b1c60f86a90896 0x272c49380950d86 0x3fc49782990396)) (q (w 0xb0c32740b384c2 0x1a644e485730166 0x1d72059c2610d36 0xc4a064c0c90a8e) (w 0x3fc03580c90166 0x7b401288db04c2 0x130c0e040b3836a 0x3263d684fb0fda))) (q (q (w 0x6d401281b30165 0x940f081b48167 0x2ce05981ed0046 0xb146a182a91295) (w 0x1b3c3a38d2d15f6 0x34fc2b0414f8d6a 0x53c493895700a6 0x103c04581cf0cea)) (q (w 0x25402384a70856 0x8540c983f911f6 0x3fc09080c300d6 0x22cc16888e303da) (w 0x98400d80230166 0x144a045c025036a 0x156419d87050e92 0x14c33a8713070a)))) (q (q (q (w 0x254497892713e2 0xeca029c21507f2 0x2bec12182bf17ae 0x1a6435a86cf1a5a) (w 0x6f4061808b00a6 0x238c03581210326 0x2cc16888b311f6 0x8c00d81b504c2)) (q (w 0x14e01281ed01fe 0xc7c1218d2d0f71 0x6c0da80911872 0x6bc029801900d6) (w 0x13a4300802307a6 0x7b421e8025023e 0x307c51386f88117 0x33407f80950d86))) (q (q (w 0x2004299808a8123 0x643c0809111e6 0x1c740f1849500a6 0x940f680ff036a) (w 0x1a6435a86cf0ae6 0x22e0f181b504c2 0x22bc46f81930455 0x145404581fd0a66)) (q (w 0x3fc0118261012a 0xbdc17984a700a6 0x6d40f683bf05f6 0x1112045c02503c6) (w 0x1c9c390812f170e 0x1c4438785d70d46 0x9842a480d1084a 0x940f681b501fe)))))) (q (q (q (q (q (w 0x941ff81ec8123 0x78c3118091036a 0x672023c0470116 0x11c00c408b8a66) (w 0x22c0da404780a6 0x132045c02500a6 0x13d41eb8421043e 0x31e42e38ab30b86)) (q (w 0xd3448e8235148e 0x272c3708a25088e 0x107466282f3093e 0x216c1a0858b0bd6) (w 0x3fc011801b036a 0x7b428a80470cca 0xffa00dc08b004a 0x7b40f5801b11e6))) (q (q (w 0x640da8053004a 0x5cc305401b80a6 0x2fe41ef83468047 0x12f2012c4c90bb6) (w 0x1e8c49f40478792 0x13666a82fd14ee 0x14e00d853d0c3d 0x22e000849b0039)) (q (w 0x14a048c60315d9 0x181c1bd40b38b72 0x48616f80328187 0xca0a7c2a11641) (w 0xe6c54c41738542 0xd140e18af082ef 0x68e08981448327 0xc720d7c25b0619)))) (q (q (q (w 0xae20dac3211726 0x2d0428741c386ca 0x38401941e38ab6 0x7ae136803281c3) (w 0xca0f6c29f0065 0xa1c01941fd9246 0x87e1458032842b 0xca074c27301d1)) (q (w 0x37401940e581ca 0x36e06d803281bb 0xca071c0e30065 0x9ac01942298bf6) (w 0x8d64e180328457 0xca11cc2730b3d 0x2d3401942499436 0x9b613982f084d7))) (q (q (w 0xca10cc2190065 0x25f401940298052 0x106020803284eb 0xca13bc9650065) (w 0x2b640194279949e 0xa1e55880328507 0xca145c2bb0065 0x26540194293996e)) (q (w 0x2fe05f8032852b 0xca14fca830065 0x1d7c01942a18f5e 0xaa65ee80328547) (w 0xca075c27301d5 0x227401942af8d1e 0xade37880328563 0x35a215ccc470065))))) (q (q (q (q (w 0x9cc6b642bb84e6 0xa3614680328583 0xca162c7870065 0x2da401942cd938a) (w 0xb7e5c2803285b7 0xca170cd4b0065 0x9cc0cf42e38d9a 0x9ce2c18032833f)) (q (w 0xca01dc03b0065 0xf8401942ed87de 0xc3650b803285e3 0xca16ec2dd0065) (w 0x8dc01940b98172 0xc4e51a8032846f 0x1532019c14f0065 0x310c485414f8302))) (q (q (w 0x323a198c8c30303 0xf3c25e40eb81d6 0xcce31186591226 0x42c17a82f90d8d) (w 0xe001867b0d2e 0x2afa085c1b70501 0x22340fc433988da 0x5ca0fcc2610532)) (q (w 0x18c0fc433b847a 0x18e0f281e70496 0x17da0f2c2f71a81 0x60c11c81610a12) (w 0xb9c5c582d5047e 0x20640768a8112d6 0x20ec6108299089a 0x22ec0e8817304c2)))) (q (q (q (w 0x18bc4d4867f0036 0x1fc445c4161918e 0x5cc13081610307 0x60a0b0c01b1176) (w 0x6c45d817304c2 0xf8c03180188307 0x350419d86d30d0a 0xa6417b80f101f6)) (q (w 0x22f40b081831446 0x7440b9826110fa 0x22e2031c01b1176 0x23141f18019006a) (w 0x1b4c3a6868500c6 0x298c00d88bb02e6 0x88414c403582e6 0x336066889e80c7))) (q (q (w 0x298c01a89a502e5 0xbdc0fc403582e6 0x5860dd81b71446 0xafc173859304f5) (w 0x32240c7850c8307 0x1d543a68721024a 0x27a436986d50db6 0x64c32482bf0306)) (q (w 0x47c45e833d0a0a 0x5841f1412584c2 0x1b3c369892f0d0a 0x22f40e8823d0307) (w 0x63e00d88bb10fa 0x22e20fcc9a90032 0xd400d88bb03f6 0xb920fcc1f91352)))))))) (q (q (q (q (q (q (q (w 0x7e446286290b26 0x6c45d811f1076 0x22e20fcc5d9006a 0x10a431788c1024a) (w 0x11b4451818f118e 0x22ec41d867f131e 0x49601a80d10036 0x30a0c7c4010389)) (q (w 0x13fc658818f0356 0x36dc28040c38992 0x7164298461165e 0x1e6c3c686ef11c1) (w 0xa9c32542219226 0x4ba11cc8551212 0x24bc54d423f8182 0xcee2618a8485ab))) (q (q (w 0x181c31a84d30cc5 0x76000801c867f 0x91c1d78497097d 0x188c58a81d10496) (w 0xd0625784b50af2 0xae624d82b9100d 0x7c43e08bcd17b5 0x73c082829883e3)) (q (w 0x37c06c8398820b 0xd415287d681b3 0x6d46778b28806b 0x17a40fe8642836b) (w 0x8a416280b9118a 0x6c45d85af08e2 0xa6646180351172 0x158c17a82f91931)))) (q (q (q (w 0x11d41678105064a 0x98457b8819003e 0x20e405c85db118a 0xa6446389a913d6) (w 0x21f445e88b9006a 0x230c238801b1176 0xebc3ac88dc820b 0x154445c42998dbe)) (q (w 0x231408280928687 0xa40a44345861a 0xa605c85e90452 0x2e60e882991a71) (w 0x22ec1a280d305c9 0xc8a14cc8c30036 0x7f4090822b1776 0x379418e41fd8452))) (q (q (w 0x2eec3da82d300d2 0x74441d824304b6 0x231451e88c685a7 0x7f416989f5029a) (w 0x64201881903a2 0x6c45d883b1182 0x230c01a8105116e 0x20620fec2990ff2)) (q (w 0x297446288c7147a 0x22dc41d89f5029a 0xa643fc8035020a 0x230c00d88bb03a2) (w 0x22ec2df88b885a7 0xb4c12188c30036 0xb961a188ba85a7 0x7f646181fd0036))))) (q (q (q (q (w 0x23121a1c67f0dd1 0xb4c463834303fa 0x1fe446180351076 0x3b45a941fd8532) (w 0x7443c584ef044a 0x7f41a242998af2 0x32e065801883fb 0x1e22169c7d71186)) (q (w 0x6dc0dd85d30afa 0x36aa0dbc28104f6 0x5c21a1c1c903a2 0x16a21a2c08101ca) (w 0x55c1bb434787da 0x24630184630122 0x55e25984bb0729 0x24600d83a10121))) (q (q (w 0xaac14d81d50595 0x408240fb81f6 0xe4a155c62103ab 0x7742308b2f10a6) (w 0x118455f42ab8556 0x118459789668597 0x3403e838c86ab 0xd94657836d0696)) (q (w 0x3623083550802 0x149400680071899 0xb2c1aa84010692 0x1e23082ab023e) (w 0x4006c1f90249 0xb6c0038c930556 0x1e0038c9308da 0x328a03ec1dd03a9)))) (q (q (q (w 0x32bc4e687db067a 0x1f9400d84630fba 0x1f400387d50c42 0x118c26384fa824b) (w 0x6cc0eac73711c2 0x7e609280071162 0x6cc00d83031151 0x49400381d503f2)) (q (w 0x6d617581b4824b 0x7563c7801b1ab9 0x1684000810505a5 0x7e6260878e820b) (w 0x201c3e087cb150a 0x49454a818d0322 0x63608281dd0fca 0xaae26489190d4d))) (q (q (w 0x7740c681b5104d 0x215463f82ab1216 0x6cc4a2418d820a 0xaf428084130e66) (w 0x7740c6801908c6 0x4162d08125020a 0x18520c6c2eb0645 0x6c2fc86030a7a)) (q (w 0x84c0c641b588c6 0x7641558239054e 0x49408281ad0c76 0x494099890a824b) (w 0x6d400388b1104e 0x1c6a092c105000e 0x6cc470418d88c6 0x63400381d99162)))))) (q (q (q (q (q (w 0x6d43f24125824a 0x4160828007024a 0x230a092cd9d0c95 0x4143108001001a) (w 0xcf40b1400d80fa 0x41647087e51162 0x361a0b1c53f0b8d 0x117a0c6c0c1059a)) (q (w 0x3943c783d5022e 0x49427e85e30bda 0x132c11a82cd0546 0x6440cb8827100e) (w 0x1ac241818d020a 0x1f417188b10fca 0x3417187c1000e 0x1e3c11d8bca820b))) (q (q (w 0x13f426584c7061e 0x18c431983151b26 0x9d414a864b133e 0xb8c42a89b50906) (w 0x360068105056e 0x400684730c41 0x32fa003c00700fa 0x9940dd81b7039a)) (q (w 0x9ec14085d304c6 0x1f600d8be0801b 0x18601a85f900c1 0x9345088bc91731) (w 0x2a9440688b8820b 0x22ec11e86d50d42 0x1040fe87d70036 0x1843fc88b70332)))) (q (q (q (w 0x18600381fd0fae 0xea01fc03f0701 0x7b40a441258936 0x137c01d418d81c6) (w 0x63413584830242 0x11ac469418d83da 0x2d2a0c6c1fd031a 0xec135812105c6)) (q (w 0x63414684650292 0x7f40f6800901c6 0x119415488988293 0x8520c6c1ed05c6) (w 0x2fa0cbc9b50906 0x6343b480db0526 0x2fe0f681fd0292 0x2fc0ccc12109bd))) (q (q (w 0x36c0f581970076 0x5240c681ed0ed2 0xd2c0e140bf83fa 0xeec1dc838c8293) (w 0x17742f98214831b 0x6de1f387b6836b 0x17c40da813b08b5 0x18241b9853100ae)) (q (w 0xa7c4694057822a 0x14bc280413b83fa 0x242c17e82211206 0x6d617182bf104e) (w 0x23b20ddc2530645 0x2b742bb857900ae 0x22c4481824d07fa 0x86415789bc80af))))) (q (q (q (q (w 0x6ec12481ff038e 0x209c48582fd00ae 0xe9c17180050f82 0x6d4024804300de) (w 0x127c26584c10992 0xec08a81471322 0x3c0ee846500da 0x7f405f813b03da)) (q (w 0x12604d8846800b 0x832002c4910009 0xc3401d4057953e 0x8ac4e34005800a) (w 0x2262037c323063a 0x52205fc10f022a 0x234a08ac47f0932 0x744371413b8aca))) (q (q (w 0xa0c5a54149903a 0x7b401581970076 0x65e2b288c88057 0xb840f6806f0055) (w 0x7b423880288057 0xec0908b4a8053 0x664014802b0906 0x124401584830076)) (q (w 0xa601584830076 0x740f68be71695 0xae002802901c2 0x7401582290571) (w 0x126c405402b800a 0x74070802b00df 0x1faa015c0050052 0xbcc212849b0e5a)))) (q (q (q (w 0x6414482df05e2 0x7b400282c5008a 0x47c04d802901c2 0x240c16f81808333) (w 0x26c00281ed0332 0x26e0158651023e 0x324c01d80e11695 0xee002843d0052)) (q (w 0x168428a82c90a79 0x38c06d809b0236 0x11c40f68ac50052 0x173404d40db8076) (w 0xd02071c02b000a 0x25407184b91042 0xec162804509d2 0xd4c06d802b0136))) (q (q (w 0x38e01d835d000a 0xfd45c18b791039 0x36c28c83e901c6 0xec162804503f6) (w 0xac04d85a10af2 0x1fea015c00503da 0x38404dc5650116 0xae014802b000a)) (q (w 0x6c10581250ffd 0xa4070802b0076 0x2ca002c005087a 0x1241528ac508e2) (w 0xa62ff811f0036 0x53401484911195 0xa941bc849b0ffe 0xae00d811f0092))))))) (q (q (q (q (q (q (w 0x168424880171195 0x6c01581411152 0xac2a880048057 0xec00b88c88077) (w 0x25bc15285a100a6 0x213a00bc4910282 0x98431c403b850a 0x1440d81070167)) (q (w 0xec1848a6f01b7 0x47c00d8049054a 0x29dc3e980048077 0xec24f890f0e5e) (w 0x5c212802b0aca 0x36c59e81b681c3 0xc8412180290ff6 0x243c39786bf01c2))) (q (q (w 0x124152803b093e 0xac212811f0036 0x159424d801706f2 0x202c0fd87fc802f) (w 0x83c47240298ffe 0x1447f801b11e2 0x294440e4017802e 0xae00b82a503f6)) (q (w 0x281c6b8810d0289 0x100c4b788a50592 0x47c00d8049054a 0xd4c1a085cc8077) (w 0x1fec20188d10076 0x25446588cd1036 0x47c00d8049054a 0x126c00b80a30922)))) (q (q (q (w 0x34e201dc00504c2 0x67c497827d03ca 0x7a435b86b51392 0x33f40a380c100b2) (w 0x74405980ed0206 0x42423882a5012a 0x36e0028261084a 0x12415284030a79)) (q (w 0xec562811f0036 0x2b346a240e186f2 0x23d4121832105e6 0x2004059c0b301b6) (w 0xa9400d80950ffe 0x1bec01d849b002e 0x36e002842504c2 0x38440f88210165))) (q (q (w 0x6c04a86fb01b6 0x9840518425054a 0x2ce01d8017000a 0xae059802b0281) (w 0x7ec19c84cf14dd 0xd646de40db854a 0xa6455e88ab162a 0x36c3fb8af50462)) (q (w 0xc7419082430056 0x301405c82f305ee 0x12415280950af2 0x126c311811f0036) (w 0x2cc0a0803b000a 0x434011402b802e 0x1ffc4548a070592 0x5042d0802b103e))))) (q (q (q (q (w 0x126c01d84710166 0x984152801b0146 0x239200bc017000a 0x31f2011c8f10aa2) (w 0x281c036860b01b2 0x47c00d8049054a 0x15440ef402b88d6 0x1ffc0d488d88077)) (q (w 0x704015803b8076 0x27ac32285df124a 0xa9400d80050046 0x5c0fe860308d6) (w 0x11ac15280530b42 0x5042d0801703fa 0x2e0424f8ade8047 0x1c5c3de899100ae))) (q (q (w 0x44c2c785a70eea 0x15e40e88a3d102e 0x6c00288a51152 0x5042d0846b054a) (w 0x22b45708d528057 0x43c6bb40578af2 0xec503806d0c16 0x6c00280230056)) (q (w 0x5c0fe846b054a 0x2d2011c1410b42 0xa2015c10f070e 0xac08d8a070936) (w 0x177c02980c300da 0x6c01189b1158a 0x7f4301846b054a 0x8e0a085a1002e)))) (q (q (q (w 0x1ff4014c2f3059d 0x96c0a683210ffe 0x47c00d8049000a 0x11ac1528053054a) (w 0x8c1bc801703fa 0xc8401488e48077 0x1401d88f11836 0xa604f82a50036)) (q (w 0x20c27b83db029d 0x1d0a01dc77500ea 0x86c01d8715064a 0xacc075802b03fe) (w 0x59406985df04da 0x343430f83230642 0x142d0825b0052 0x47c00d8049054a))) (q (q (w 0x7f4301846b0c76 0xa940294029802e 0x7f4011837908d6 0x53426f403b802e) (w 0x47c02480250b72 0x187c01183790c06 0x1244686801b0076 0x5c0fe846b054a)) (q (w 0x1f140de8802804b 0x9447888e51342 0x1400d803b0052 0x872012c02306f2) (w 0xd6c3a380d513c6 0x33fa014cb191bc2 0x2cb40ea80498826 0x6c01488cb0122)))))) (q (q (q (q (q (w 0x11ac0128379000a 0x96011801703fa 0x232404887330a01 0x11ac0118379004a) (w 0xec248801703fa 0x30400d8798802f 0xa9400288290346 0x740fe8ca908d6)) (q (w 0x6c40024023802e 0x8c256801b11de 0x740fe8ca905a2 0xc940024023802e) (w 0x32a4471801b11de 0x9600b801d03fa 0x7f423585a100a5 0xee1528017003a))) (q (q (w 0x9450380d31011 0xac01d806d0c16 0x24344f5861f0bbe 0x6c00285a10046) (w 0x32a4301846b054a 0x8e00b801d03fa 0x1d443a389e3015d 0xde45cb88e305de)) (q (w 0x23bc47d80230282 0x5c00e81fd1952 0x331200bc01b000a 0x8e26c88850bd6) (w 0x2822012c919063d 0x22ea015c01700da 0x3740b6403b8036 0xde400c405382a2)))) (q (q (q (w 0x1d620c818e80db 0x562041c0051a3d 0x105c0d7409f84de 0x2ce0d6811c815f) (w 0xbfa05ac5851849 0x3540c940c38652 0xe04a800281a7 0xcf4212887b0d81)) (q (w 0x36e4b4820681b3 0x14145ba89e5180d 0x38e00b889881c3 0x1c5407183030e89) (w 0x1d0c00d889881d7 0x2df43a240eb81d6 0x6400d874301c6 0x1da2081c8990236))) (q (q (w 0x40c3a0804105c6 0x3ac07187451132 0x35ec24b8bc281c7 0x162c2f586f481d7) (w 0x18c43354103998a 0x6c00b87dc821b 0x17c01f81e6821f 0x28201fc7050d6e)) (q (w 0x242202fc19b02ce 0x17c403876b1992 0x1a443bc8cf50182 0x1af435f82bf1392) (w 0x9346968d2b0d6e 0xfec03482610b42 0x28626381f880bf 0xd1a08dc4631659))))) (q (q (q (q (w 0x10c053411d8af6 0xafc0b640438156 0x6c19288ca814f 0x8940238d528157) (w 0x15e4466888113c6 0x16a41e2862c808f 0x2a4c6de864102c2 0x1b3c3b68abd1242)) (q (w 0x125c24680470f16 0x9840e888cd1102 0xbdc3118c05009a 0x2322023c5790172) (w 0x15e428e404d8156 0x25c07140ab927e 0x61c0c5815102a6 0x29641e38c12812f))) (q (q (w 0x5c469412593c6 0x51616187308283 0x51e22283c90885 0x1e207ac60701e9) (w 0x8bc3f3414d833a 0x1fc18081c0829f 0x101c2c8816280ff 0x4400580e282b3)) (q (w 0x144625400b802a 0x250430281030a62 0x132466285eb0b16 0x104c2b685c48023) (w 0x4600883710016 0x2cb459780490015 0x21c04781c0802b 0x702024c0430152)))) (q (q (q (w 0x12602484150812 0x32c2028c0750c19 0x3c071408f8992 0x9c2004c0130012) (w 0x5043ec400f81ee 0xcfc011800a8027 0x23f43c440238b16 0x3945b8821e8153)) (q (w 0xdc09180028207 0xde13085728007 0x1f6a091c00909c5 0x1c1c0084141800a) (w 0x132427181ef0b16 0x56400540118012 0x964047833b18da 0x1e940d987b882b3))) (q (q (w 0x9ec6eb827c82c3 0x59e2ef864c82c7 0x2a048c1430121 0x13a0a1c409082a) (w 0x4cc40e404f8d16 0xa43ee41338fb6 0x61e00d80298366 0x12440c5c2330fb1)) (q (w 0x102a0c7c019029e 0x13c3ec41938926 0x64248814e809f 0x168400c818b0b42) (w 0x2645168240829f 0x1f2c08685b30016 0x25a401c825319c2 0x232201cc00918fe))))))))) (q (q (q (q (q (q (q (q (w 0x61c09980390326 0x17e4345897f0032 0xe62d0818f0b42 0x4ca04cc0091325) (w 0x17e400d80990052 0xa40c9804e8053 0xe423385a10032 0xe60e881828053)) (q (w 0x1eea014c029029d 0x25a44cf87b91bc2 0x2b54082800b07ee 0x192432585ed0aaa) (w 0x17e4068801b05ce 0x1ffa027c0090c06 0x3322086c7fd1bc2 0x13c3258cc1016e))) (q (q (w 0x185429e83790032 0x192431981770c06 0x34408682e70bf2 0xbcc05c404f8036) (w 0x58446c899f0af2 0x229a05bc0090366 0x41405b88a91bc2 0x15540278467029a)) (q (w 0x34408682e70c96 0xa42fc801b0926 0x6c00f87dc809f 0xb9c32585550fb6) (w 0x13e02784930f8e 0x6c4658de11191 0x58a027c04f0576 0x124405bc8fb01a2)))) (q (q (q (w 0x1ce40b282250d9e 0x15e405c82fb04c2 0xba46f08762820b 0x2dc24780d10da6) (w 0x128c27584ab0922 0x98405c82fb020a 0x15e439c8165012a 0x283c4ee801b188a)) (q (w 0x2e6163810a816f 0x6c465843d008d 0x2dc3ec82d111a2 0x1ff2014c029009e) (w 0x1ffa023c8e50c36 0x11c19288f10c36 0x17e400d849301a2 0x11c33787e8808f))) (q (q (w 0x167433440478bf2 0x124419288e2809f 0x277400d8c4501a2 0x132014c029008e) (w 0xa601487d901a2 0x26940668ba101cd 0x1a644e4892f1242 0xa4460182270d36)) (q (w 0x124c24784ed0956 0x204074404784c2 0x7dc04f85211ae6 0x241738ca50632) (w 0x3a401381f0809b 0x2140b7815102fa 0x13418289691ae6 0x209c0238a5f0f82))))) (q (q (q (q (w 0x225c47b80bb05d6 0xb9c3f280d10c76 0x240c0048493100e 0x262013c02911a6) (w 0x2463f82e701b6 0x11c05d8826808f 0x124c40387e5004e 0x138a013c02911a6)) (q (w 0x2463f87cb0a5a 0xab434d800e809b 0x186c5da86ff104e 0x34440380271216) (w 0xa43f288d30926 0xb0c17c89ae801f 0xe545cf82111266 0xb1c108402781ee))) (q (q (w 0x3dc1ca8027173e 0x234c0078be0804f 0x8422f400f8052 0x16c0aa85e3030a) (w 0xd440134021885e 0x64407b805d152e 0x1ec4470402984c2 0x4745618dbc80bb)) (q (w 0x2e40a2800d0c82 0x1e7c344875705d2 0x188c56d87a30f3a 0x2062c086d0801b) (w 0x13e43e083e9062d 0x6cc4588461109a 0x240c00389090aae 0x2042a54099837a)))) (q (q (q (w 0xb1c04c849f14d2 0x242c47087b10586 0x24243f2889711ee 0x266481800f000e) (w 0x1f9404c83a303b1 0x11844d14099801e 0x3c3f2809903b2 0x205c410800c8133)) (q (w 0x2094409882b103e 0x22d401487c4801b 0x3405688f111fe 0x3604a848d01a2) (w 0x1fa43f18b7b16a9 0xeac4e6800d0fba 0x132c00583e900ea 0x1fb42808b2f093e))) (q (q (w 0x1c02284fb049e 0x2640d284630036 0xc2c005400d801e 0x34231811b0122) (w 0x30ca006c00f0132 0x31c21c855b0006 0x7c23a80d30c4a 0x14141308325059e)) (q (w 0xe0de88f7087a 0xcf4130837504a1 0x2424173843d13a6 0x6f40068493100e) (w 0x3152007c8d311c2 0x17c09687c10182 0x6345d681668053 0x69c1b5829d076e)))))) (q (q (q (q (q (w 0x2cc5de80291162 0xb9c481811319da 0x240068493100e 0xb9c1ba812c8053) (w 0x234c4708493100e 0x4d408a80b2808b 0x182401580df1412 0x18cc633402b86d6)) (q (w 0x331c039864d06be 0xb9c30d802b02da 0x2824664402b834e 0x22c401585df09ce) (w 0x23b40078029008a 0x201c17388e10006 0x234c00689030926 0x120462440039212))) (q (q (w 0xfac3c7837d085e 0x250c0768c030782 0x29dc52c803f052e 0x1d443a7874902da) (w 0xcf409685130182 0x23dc04a843d13a6 0x342498807037a 0x7c476860904c2)) (q (w 0x1164240878e801f 0x6543e0402999f2 0x3b405f81790b2a 0x28240b6814b0052) (w 0x1824007815b09ce 0x12b4130801f11da 0x1554485882705fa 0x1f2c670804d008e)))) (q (q (q (w 0x2384249880705ce 0x234c00689090006 0x52001c8d30922 0x714458400f88ca) (w 0x242447b88e10202 0xc007890303ba 0xe0068017001a 0x1f92006c6071309)) (q (w 0x2448c400f83b2 0x7e0048968802b 0x2282014c0091499 0x240ed402b8012) (w 0x1160048bba807f 0x316a023c00902d5 0x24176404d8012 0x246004840280bf))) (q (q (w 0x149a04cc00902bd 0x24229409f8012 0x2ce0048206815b 0x9da019c0090065) (w 0x2411b40b78012 0x2ee00482de8173 0x25a012c0090049 0x2407a40978012)) (q (w 0x2fe4c486248013 0x345eb86370055 0xae00e88c2801b 0xeb415a40cd8006) (w 0x1ca445640d38762 0x36e21284b91a36 0x2046de824707b9 0x155c47b889701a2))))) (q (q (q (q (w 0x242c3d882c70586 0x313c4ab8a6881bf 0x238406f857f096a 0x242c48187e5019a) (w 0x34a06fc0031186 0x10dc47040d3876a 0x3e40c8812b0d36 0x32441387c100ce)) (q (w 0x1f406888d31302 0x22c448188c308f2 0x33431d87e50006 0x36f2033c0df11da) (w 0xb0c1638641023a 0x34462b839f0eee 0x225c07f8aad03ae 0xd4c06687e511ee))) (q (q (w 0x240c03380031186 0x64441340679162 0x1fc1798309126a 0x13f4467840d0f82) (w 0x230c06f80ff00ce 0x29c203ec7e50006 0x2f84469807d093e 0x230c47680010fca)) (q (w 0xf6403a407d8006 0x134467282d70b3a 0x23dc44b84cc8193 0x39e00188c301a2) (w 0x9a064c3090191 0x127c25b88cf1a16 0x124446988f7112e 0x9e3f280031186)))) (q (q (q (w 0x1a24691863f1241 0x9c48b872f0e4e 0x39c28280c9104e 0x12344698203100e) (w 0x1244212849b092e 0x33407f82610a2a 0x19c00188c300fa 0x2862013c7e501be)) (q (w 0x373a033c397080e 0x1594461407d98da 0xbac04840c98006 0x4484849b100e) (w 0x37e01380031186 0x225c06880310999 0x37c41380f911ee 0x23b43f280031186))) (q (q (w 0x2b40b4890a8063 0x37c413800f0062 0x234c01380031186 0x34fc437400f8192) (w 0x249c4ab85c1065a 0x9840e8870a804f 0x541888ae48063 0x2c7417e87f481bf)) (q (w 0x11a073c261020e 0x404470404782aa 0x234c003890911ee 0x3a645889030192) (w 0x11e42b80470f1d 0xc7c36182bf0151 0xa5c01b82f305ee 0x72c3978a770d12))))))) (q (q (q (q (q (q (w 0x10941308a550886 0x12340584037803a 0x23842a786cf0d1a 0x1a94051862305ee) (w 0x31b424f803711ea 0x23dc084801d0936 0x230c21286fb112e 0x98406488d30006)) (q (w 0x2a41228cac8153 0x127c01b88f500d2 0x225c47b810918da 0xc46184250df6) (w 0xde13080c911a6 0xafc053817f063d 0x2640238c6d006e 0x7424d880700ce))) (q (q (w 0x32446980031186 0x11418a8a6a806f 0x11c05787c080d3 0x4fc09e8067006e) (w 0x234c24d88070122 0x230c007801d0192 0x24450a81370006 0x3a4007890b0302)) (q (w 0x234c458849b100e 0xc461801d0192 0xc245b0807c806f 0x125c389404789a2) (w 0x154397848d028e 0x6f409680c711fa 0x7447b889711c2 0x98445881090df6)))) (q (q (q (w 0x15600188c3084a 0x3b40838047104d 0x126c40380e900aa 0x234c00188c3003a) (w 0x27201bc0370192 0x10e0428aab0086 0x201c001849b0055 0x11e00389088057)) (q (w 0x3244698bff006d 0x2041ee4055801e 0xb0c16388e10aae 0x23dc44b80c100ba) (w 0x5440bd807280bb 0x17447087b1014e 0x334073882700aa 0x230c485803708de))) (q (q (w 0x32446989030006 0x9340158055801e 0xda02ec7c11206 0x324469800f1972) (w 0x4444f6405d80ba 0x1541218077175e 0xdc03d841b08de 0x3c06488d300ba)) (q (w 0x39c413402b8056 0x230c48580cd0056 0x11bc6cb402b8006 0x234c02e802b006e) (w 0x36ba015c00f0192 0xdc2378bff157e 0xac06488d3001e 0xae5be88b4801f))))) (q (q (q (q (w 0x2ea201bc0170fc5 0x156007800300c2 0x1fa202ec0170fbd 0x5c3ed4073802e) (w 0x126c00e805480ef 0xc2b287f880ab 0x2fc3ae405580aa 0x232c13080ff003a)) (q (w 0x4c45b87fb0036 0x156007800300aa 0x13a4007800705a1 0x1f60fe87d680f7) (w 0x26fc2688309009d 0x1ea027c0ed1662 0xb9202ac0550936 0x1ee007801b0006))) (q (q (w 0x216087855100ed 0xb0404cc5510999 0x5c3e383631012 0x6c3ff80030ff2) (w 0x201440087f3001e 0x184462405580aa 0x3c0018061803a 0x29e00b87d4813b)) (q (w 0x2c0a015c02b11e1 0xbdc25f855d0eda 0x12bc25a89e30496 0x30144d38b150156) (w 0x744311857900ae 0xc049405786a6 0x2a62b28093813a 0x36f464a83590db1)))) (q (q (q (w 0x2ae3118425092e 0x220446682bb0131 0x47c04980a91196 0x24e04e800f0036) (w 0x24c00780850139 0x2344001827e8127 0x13404440938126 0x74401c8063118e)) (q (w 0x24c02a8261047a 0x6c45d88bd10fa 0x3c001803500d6 0xd606880031146) (w 0x13a447383ff1151 0x2df40f040398036 0x3c04980350072 0xc40278072806b))) (q (q (w 0x13a400d801700ae 0x43c1a9805d012a 0xc01a807d014e 0x5e049809d001e) (w 0xc9a018c07b0139 0x24c007801708da 0x16c03a40178062 0x3c00b80848063)) (q (w 0x4b42664017813a 0x6c47588f31126 0x2304007807901a2 0x5c01b8003002e) (w 0x16840654017801e 0xd6001800f002e 0xd201cc8e707fd 0x6c01a80390aca)))))) (q (q (q (q (q (w 0x6401a8b7d001e 0xd600b85a1001e 0x1d1c3a781d30249 0x141406380d501c2) (w 0x4b419e81bd1632 0x3c02e810f00ee 0xc01a807d003a 0x3c00b85a10032)) (q (w 0x3e10288888007 0x339200bc0071189 0x24440f40358612 0x72c61340398ffe) (w 0x1b22026c29b052e 0x1b1402682f505f2 0x3552026c095072a 0x10b45e980f3028e))) (q (q (w 0x3fc04a86f70cea 0x15600180b8809f 0x5ca02bc92f19d5 0xc10f405d8006) (w 0x1ce001822880c7 0x10203bc0030455 0xc13c40418006 0x216001828680f7)) (q (w 0xa82044c0030515 0xc06b40938006 0x276001822c8133 0xaba053c00304e9) (w 0xc15840a98006 0x20e0018082815f 0xb8a058c00306ad 0xc13940b98006)))) (q (q (q (w 0x31e001835c817f 0x37202fc00300bd 0xc18940c98006 0xce00180328197) (w 0x48205bc003016d 0xc07240cd8006 0x2ee00180ba81a3 0x3ea06ac0030689)) (q (w 0xc00240d78006 0x14e0018052800b 0x50206ec00305b9 0xc08140e58006) (w 0x34606880e28007 0x31e3ea80c71161 0x1b1a073c2d11211 0x147a074c24b048e))) (q (q (w 0x2e43f240ed81e2 0x3ce05c88ec81e3 0x1862e580611925 0x38a01dc03b1185) (w 0x1ad411140f580a6 0x185c3bc40f980ae 0x2c4125800f0412 0x199c2cc8028801f)) (q (w 0x1bf200ac0150cd2 0x1e0a014c24d0322 0x32406840fb8186 0x88c07687e08193) (w 0x1acc11381a100ca 0x22da068c3950e26 0x234a076c07d0082 0x143f281018082))))) (q (q (q (q (w 0x2fcc0fa89dc8207 0x1e9416c87050e92 0x1f6c3ee8b45067a 0x6402e801b0fc6) (w 0x41602080cd000a 0x40c0828005147d 0x74409441058082 0x206c3db8191020f)) (q (w 0x232c0668091168a 0x1f6400c806b0036 0x40c468805d000a 0x17c46a4091820a) (w 0x2443fd88d10936 0x17e081810500ba 0x6c06580930a79 0x24e02e80918c06))) (q (q (w 0x19e458d824b0161 0x1d2c377862303a2 0x24a065c5790aae 0x3b4081805f0b42) (w 0x40e248801d00bf 0x62017c02f038d 0x234c00d88cb01b2 0x40c464801301fe)) (q (w 0xa3c49f410580be 0x278c4ab877b16ce 0x141400e8623084a 0x234c00d88cb0af2) (w 0x41408188c900be 0x1db40f180aa8213 0x19b405a81090e8e 0x188c21288cd1102)))) (q (q (q (w 0x232c2bc8505003a 0x232402f88d30036 0x238202fc1050206 0x22e402f80ab8172) (w 0x3945be80188207 0x238400d88d90206 0x1f400280f08207 0x1c07340f180be)) (q (w 0x17a073c05f09d2 0xf0c07d4105838a 0x1c2409c83810baa 0x1a6434f898b125e) (w 0x41c61781cf0d36 0x3dc03581290262 0x175409c40fb867a 0x1a644c5892f0f06))) (q (q (w 0x41e07b812f0d36 0x13f40b880870141 0x361c02f80cd083e 0x6443e081070182) (w 0x1ac08f882701f6 0x40c07881051162 0x1ac2198c2e8143 0x46401040fb867a)) (q (w 0xb42f180c9022e 0x10bc0aa805b0112 0x31b406680670016 0x4140508b4b0996) (w 0x17c05c80e700be 0x40c19784688017 0x17c078800b1186 0x17c05c89028017)))))))) (q (q (q (q (q (q (w 0x1f7a005c00b1182 0x12d40134021800a 0x9e49385870e26 0x2a016c0050fc9) (w 0xdbc07a405b9886 0x14d405983430006 0x8042bb88ed003e 0xf432f825f03a2)) (q (w 0x29dc3d082970536 0x1a643978a250d0e 0x3fc47b8983122e 0x17c00389090c46) (w 0xb40058cdf019a 0xe02f841900b6 0x62200fc02f00c5 0xc6c24f80690096))) (q (q (w 0x54c00f80c10192 0x11412b806500ee 0x2cc61c831f0f82 0x285200fc0cd0176) (w 0x7c179800308f2 0x16c07f811f087a 0xe016800b00be 0xc017c08b100d)) (q (w 0x251c09840038016 0x11606c881e807b 0x6fc4c580990f29 0x36407087550936) (w 0x1b4063804b96ba 0x17c08781d1003a 0x254001800b0206 0x28c12f808480b7)))) (q (q (q (w 0x30452b8039019a 0x2df41e8808b00ba 0x64081811f0036 0xe02d800b0006) (w 0x240a01cc70917a1 0x3fc06c405b8006 0x6c4758079006e 0x40c005800300b6)) (q (w 0x6e42ad85128007 0x168404980468017 0x5e02f8003002e 0x1db424e8d09097d) (w 0x2c6c23d89e31816 0x2e8c05a80cb0e96 0x15e433c81d11582 0x155c311805f09d2))) (q (q (w 0x150c43740378006 0x1bbc2e9826715e6 0x1e343418bb1112a 0x1e8c3cd8a770e92) (w 0x209c24f82fd122a 0x23dc001805109f2 0x17c03a84610172 0x23dc01b80f30356)) (q (w 0x25405580b9005a 0x80404b405180be 0x20417984cb022e 0x313c4898d3f104e) (w 0x23dc001805f122a 0x1b7c2d2803880b7 0x35ec0e786830ece 0x3dc0838157171e))))) (q (q (q (q (w 0xc24b806b05fa 0x15fc00780bc8073 0xe425e833304d2 0x125c24684e900b6) (w 0xcf457e87c101aa 0x126c40380cd0aae 0x144458809511ee 0x2e4055802d0006)) (q (w 0x30a007c01700be 0x29cc05883ed01ae 0x15bc506800b17a2 0x1e7453b8749017a) (w 0x126c00787a30f36 0xdc02888b1067a 0x2ac05c802d11ee 0xc00b805f012a))) (q (q (w 0x22f401b803a8017 0x5c005887d1172 0x3e11187c08017 0x2d9200bc045102d) (w 0x14c5d740398836 0x90c12687c10836 0xee066805f0006 0x9c53b8927009d)) (q (w 0x6e40df87790eda 0x23dc04a83170b62 0xec1bc849701fe 0x23842ab849b100e) (w 0x2c21e802d0662 0x9e328800301ce 0x1afc343848d01a1 0x25427487790d46)))) (q (q (q (w 0x125c07f88f700be 0x2c016849b12be 0xcaa022c00301ce 0x123432a86990b6e) (w 0x2c07f831b025e 0xfc40228c170d02 0x25447b8037004e 0x201c01d8379092e)) (q (w 0x10f419888e10936 0x194400180e70016 0x305a013c02d00ca 0x17043bc829b0caa) (w 0x88c35a86bf125e 0xec07f8027039e 0xcc4470849b100e 0x39c005843d005a))) (q (q (w 0x27a013c6510006 0x234052803910ae 0x354071403780be 0x9c3e0803700a6) (w 0x201c06686510662 0x2c21e80e70936 0x179412e815c804f 0x1ac19e80cf018a)) (q (w 0x109401388b107a2 0x2c01688f711c2 0x9e00180e7012a 0xbdc60580d31929) (w 0x141405a874b1636 0x15e40e88ac10cf2 0x394010810f0aae 0x39c31180950016)))))) (q (q (q (w 0x2362010c0270006 0xb600580030292 0x15e40e880f900f5 0x3fc00188d9005a) (w 0x71c054402d8016 0x2fc0668aff015e 0xde013805d0ca2 0xc3ff80db0fd5)) (q (w 0x186401b849b0016 0x6c010805d00e6 0x140201bc0e7004e 0x7ec24d87ff0062) (w 0x178c2f3802d006e 0xc073846d0c32 0x17401080730036 0x22a2018c05f004e))) (q (w 0x2dc0fd87bb18ee 0xb42ab895f002e 0x8407f805d0062 0xc07380270036) (w 0x38016 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2072663),(1,127),(2,153),(3,2072801),(4,1148550410560331933),(6,1148536115097231505),(7,10921589463516063252505),(8,9408924972110761877680),(9,15033171992),(10,1148553160413659308),(12,16711024712),(13,2040039),(14,1015895),(15,614091104276659304425624641558),(17,9408924972660920344780),(18,140200350449836),(20,34153556496288209931739144),(21,9371981927318366642201),(23,16644276311),(25,17114800369),(26,140203706294431),(30,3468379716618840883208),(31,1148550411634450633),(32,6510264345),(33,515045322516465983159817969809),(35,16644841596),(36,594279228977908990835833241735),(37,37782732347147741896917030),(38,767554864211920813933635821590),(42,17114267793),(43,1860047126156066838),(46,2039993),(48,1753212),(55,139648446742653),(57,2040053),(60,16107044936),(62,14362001432),(63,9408920468511134417086),(65,8456732696),(71,1148550411231879369),(72,136905305546936),(74,67),(77,15033663575),(78,17114800360),(79,8191151593282797183118),(83,2089213),(84,135802304004260),(86,1148550411634614473),(87,135802304004229),(92,16711950551),(100,10537312390),(102,1548445),(110,12752101521),(111,9408699766836061962385),(114,819224),(116,1819516378978664497),(117,37782842924017844631019526),(118,15034138710),(119,6308138903785235151489875489054745),(125,68010268162595314804662294),(126,486445391383232557),(128,136354474934297),(135,16710942744),(145,1148550411030552748),(157,16644833367),(161,123709689569425),(163,1540278906820091926),(172,5172628540036928654210189592207505),(174,26297162171447533184950280),(203,15033204823),(249,1261024939771871249),(267,13134644792563942072388),(287,1261089810957910024),(302,2535563670041801901107178155163652),(362,1860043275113848857),(363,140202833739935),(397,3468379712770348843016),(410,1657386792527863825),(436,8892235962171398430856),(445,9408947495057036656859),(453,9408974517204690936015),(465,140202833797321),(488,454911396019380244),(579,2287567419519688425480),(624,1261061227816362001),(648,139646433239127),(690,794711),(695,15385147569556372922388),(696,138554573168812),(718,131957436235919),(725,1823994134646661126),(759,1771049578256566239240),(863,3547433),(867,1819512527466643500),(894,1771058585455820980232),(932,3416421),(969,12616982577),(1163,188022797295638),(1175,3383607),(1206,13208377720165559361615),(1219,2941271),(1221,3416405),(1259,196268329041940),(1262,138548666441752),(1324,3514697),(1357,1396172513494687769),(1381,1333105625097617433),(1443,1062963875027189829),(1445,16644276349),(1462,56630687875097),(1463,9408961008054606307512),(1470,56630687899673),(1499,11879620740),(1508,3023129),(1515,140200350449823),(1529,1603340847884836937),(1564,132503903371409),(1608,140200350515359),(1619,12101573059248096747537),(1637,56630687506439),(1641,423386195876323348),(1647,15101198431),(1669,1116971874639929369),(1751,1148554259522642124),(1766,9076843046383383339107)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755178 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x51a005c56f0d35 0x10200bc96d130e 0x143f4402196fa 0x8447840278006) (w 0x1f52010c00311ae 0x2f2419a402d800a 0xe241c5403189c2 0x2a6c1ac80ee806f)) (q (w 0x254025403996da 0x23c080403b83a2 0x6448587e51186 0xc00283790b42) (w 0x334a025c565008b 0xdc021404f99be 0x30e4012830706d2 0x96066841904b6))) (q (q (w 0x64437e8793090d 0x209c01287c100ca 0x3fc000890b03a2 0x140406687e5008a) (w 0x6402588d30832 0x1400183790b42 0x94184801e804b 0x1f9402280ff1216)) (q (w 0xc1bc85a10032 0x11400e8b4b000a 0x7e1bc85a10032 0xde42d080191215) (w 0x124403040258006 0x2b429a802311a6 0x7c01288ed007e 0x661bc85a10032)))) (q (q (q (w 0x40200fc0031215 0x8e00287e50276 0xa2012c01f0746 0x3a407e402980ca) (w 0xbd417c85ab0d8e 0x155c04a8039009e 0x5d416a40379996 0x3fc097831b0d32)) (q (w 0x5c665809501d6 0x85a00bc42501fe 0x49c1c7833713ae 0x106c01b801700b2) (w 0x23dc47080290f82 0x11c28a853b03a2 0xd3407f84250046 0x1f9401288c316da))) (q (q (w 0x141bc801900f2 0x27c35a800e802f 0x2f5c2bb859d00ae 0x5c41384d1006a) (w 0xde400c8079019a 0x7c01181d10a2a 0x1f9401288c301fe 0x94461802f000a)) (q (w 0x125c497804c801f 0x1a6425b84b10372 0x6440f9803d0bde 0x5e07f8065049a) (w 0x13f40b880871b5d 0x10ea012c41b019a 0x9544c58571168e 0x245c04380490e4e))))) (q (q (q (q (w 0x13f424f8daf0986 0x3240388425000e 0x1e20d80250182 0xc2403f840d05ad) (w 0x1c3e08017104e 0x23dc470837900f2 0xe8c46180ff008e 0x7c00788ed0046)) (q (w 0x2d2c00287e50032 0x235a003c023008e 0x9c46380410172 0x244076400f8006) (w 0x1cc00c800f16de 0x1444012c00700ba 0x2bc5db40298006 0x1bc06683230152))) (q (q (w 0xa446b846d0c32 0x74003805d00e6 0x4a014c003004a 0x94000801393ba) (w 0x174039802916de 0x92000c005000e 0x1cc0148b6f032e 0x1eda017c00700ba)) (q (w 0xbc2b288cd002e 0x741bc801900f2 0x1cc0148b6f004a 0x5e000800700ba) (w 0xde400c803100f1 0x206a000c001004a 0x1e9a018c0cd1922 0x155c01880011922)))) (q (q (q (w 0x33402a8017005e 0x741bc801900f2 0x1cc0148b6f004a 0x2dbc04d800700ba) (w 0x1c02e80730052 0x29c0094001804a 0x242a003c005004e 0x445a80210036)) (q (w 0x14f2003c003000e 0x6c009c09d0066 0x1e00080070046 0x43c05c803b00f9) (w 0x39404187e5005a 0xc00280070002 0x3ec0ac8d0a800b 0x209c12b80f70022))) (q (q (w 0x22c400280090246 0x7c26488e10002 0x37344764009800e 0x2fcc28685ad0392) (w 0x1afc3a487771596 0x329c386870514b2 0xcf4002824d07fa 0x155c00085411162)) (q (w 0x238400380471206 0xdec0a184fc8023 0x1f0400384c90a2a 0x7c30380090022) (w 0x304005823e802f 0x1ac4708007008e 0x37c00280011162 0x5c476801501ba)))))) (q (q (w 0x154006882701ee 0x2448180110f82 0x13243038005019a 0x11c5a58007003e) (w 0xd3c12e4009800e 0xf440ae80c5019e 0xcf400488c3084a 0x11c45888f700d6)) (q (w 0x1c000809511c2 0xac0074007800a 0x1c00d80050002 0x1c00d80130006) (w 0x2 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h20 h27 h28 h32 h42 h44 h46 h52 h58 h59 h64 h80 h96 h106 h114 h128 h188
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755178 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3955,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1076,Z2042,(R u121 Z3027 121)⟩,⟨⟨Z284,Z4085,Z284,Z284⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z2317 101),Z3331⟩,⟨⟨(R u27 Z524 27),Z4161,(R u27 Z524 27),(R u27 Z524 27)⟩,(R u96 Z1582 96),(R (R (R Z2487 u80 80) u110 110) u128 128),Z3651⟩,⟨Z767,(R (R Z1842 u44 44) u52 52),Z2815,Z3841⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3975,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1128,Z2059,Z3105⟩,⟨⟨Z379,Z4102,Z379,Z379⟩,(R u96 Z1433 96),Z2383,Z3437⟩,⟨Z566,(R (R u96 (R Z1657 u80 80) 96) u128 128),Z2630,Z3713⟩,⟨(R Z801 u32 32),(R u101 Z1895 101),Z2859,Z3885⟩⟩,⟨⟨⟨Z113,(R Z4001 u114 114),Z113,Z113⟩,Z1180,(R (R Z2191 u44 44) u59 59),(R u46 Z3178 46)⟩,⟨⟨Z459,Z4129,Z459,Z459⟩,Z1506,Z2409,Z3517⟩,⟨(R Z612 u80 80),Z1728,(R (R Z2699 u84 84) u114 114),Z3769⟩,⟨Z901,Z1958,(R Z2906 u128 128),(R Z3915 u60 60)⟩⟩,⟨⟨⟨Z154,Z4037,Z154,Z154⟩,(R u57 (R u27 Z1239 27) 57),Z2254,Z3257⟩,⟨⟨Z497,(R (R Z4145 u60 60) u114 114),Z497,Z497⟩,(R u96 Z1539 96),Z2429,Z3578⟩,⟨(R Z669 u69 69),Z1788,Z2769,Z3813⟩,⟨(R u20 Z992 20),(R u101 Z1997 101),(R u121 Z2934 121),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3959,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1081 21),Z2046,(R u121 Z3039 121)⟩,⟨⟨Z291,Z4089,Z291,Z291⟩,Z1338,(R u46 (R u42 Z2330 42) 46),Z3339⟩,⟨⟨(R u27 Z532 27),(R Z4165 u60 60),(R u27 Z532 27),(R u27 Z532 27)⟩,(R u96 Z1589 96),(R Z2537 u114 114),Z3656⟩,⟨(R Z774 u80 80),Z1864,Z2830,Z3868⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3979,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1140 21),(R u57 (R u42 Z2074 42) 57),(R u57 Z3117 57)⟩,⟨⟨(R Z404 u80 80),Z4107,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u21 Z1449 21),Z2389,Z3447⟩,⟨(R Z586 u28 28),(R u37 (R u1 Z1672 1) 37),Z2642,Z3719⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R Z1904 u69 69) 101),(R (R Z2880 u52 52) u64 64),Z3898⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4006,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u20 Z1194 20),(R Z2196 u59 59),(R (R Z3207 u110 110) u128 128)⟩,⟨⟨Z471,(R Z4133 u114 114),Z471,Z471⟩,Z1519,Z2414,Z3525⟩,⟨(R Z617 u80 80),(R (R Z1762 u106 106) u114 114),(R u37 (R u21 Z2719 21) 37),Z3776⟩,⟨Z936,(R u37 Z1969 37),(R Z2911 u128 128),Z3919⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4042 u114 114),(R u20 Z160 20),(R u20 Z160 20)⟩,(R u57 (R u27 Z1251 27) 57),Z2258,(R Z3261 u128 128)⟩,⟨⟨(R Z509 u106 106),Z4149,(R Z509 u106 106),(R Z509 u106 106)⟩,Z1543,Z2435,Z3598⟩,⟨(R Z718 u80 80),Z1798,Z2793,Z3823⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),Z2011,(R u121 Z2938 121),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3964,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1105 85),Z2050,Z3094⟩,⟨⟨Z334,Z4094,Z334,Z334⟩,(R u27 Z1355 27),(R u46 (R u42 Z2341 42) 46),Z3397⟩,⟨Z543,(R u96 Z1633 96),(R (R Z2565 u52 52) u58 58),Z3663⟩,⟨Z782,Z1868,Z2840,Z3876⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3991,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1158 85),(R u121 Z2106 121),(R u121 Z3137 121)⟩,⟨⟨(R u1 Z417 1),(R Z4111 u60 60),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1470,Z2395,Z3471⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 (R u65 Z1698 65) 101),Z2646,Z3752⟩,⟨(R u85 (R u65 Z873 65) 85),(R u46 (R u37 Z1910 37) 46),(R (R Z2885 u52 52) u64 64),Z3905⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4010,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u96 Z1216 96),Z2205,Z3211⟩,⟨⟨(R u42 Z475 42),Z4137,(R u42 Z475 42),(R u42 Z475 42)⟩,(R u96 Z1527 96),Z2418,Z3564⟩,⟨Z645,Z1771,(R u101 (R u85 Z2745 85) 101),Z3783⟩,⟨(R u27 (R u20 Z945 20) 27),(R u37 Z1974 37),(R u57 Z2926 57),Z3926⟩⟩,⟨⟨⟨Z174,Z4046,Z174,Z174⟩,(R Z1282 u91 91),Z2268,Z3318⟩,⟨⟨(R u27 Z515 27),Z4153,(R u27 Z515 27),(R u27 Z515 27)⟩,Z1551,(R u46 Z2450 46),Z3608⟩,⟨(R (R Z723 u80 80) u110 110),Z1808,(R Z2801 u114 114),Z3828⟩,⟨(R u85 Z1062 85),Z2021,(R u121 Z2942 121),Z3944⟩⟩⟩,⟨⟨⟨⟨Z35,Z3971,Z35,Z35⟩,(R u85 Z1109 85),Z2054,(R Z3101 u128 128)⟩,⟨⟨Z346,(R Z4098 u60 60),Z346,Z346⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),(R u46 (R u42 Z2347 42) 46),Z3432⟩,⟨Z556,(R u96 (R Z1653 u80 80) 96),(R (R Z2616 u52 52) u59 59),Z3680⟩,⟨Z790,(R u101 Z1890 101),Z2850,Z3881⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3997,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1168 85),(R u46 (R u42 Z2135 42) 46),Z3155⟩,⟨⟨(R u65 Z443 65),(R Z4125 u114 114),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1490 85),Z2401,Z3510⟩,⟨Z605,(R u42 Z1723 42),Z2690,Z3760⟩,⟨(R u20 Z896 20),(R u101 Z1934 101),Z2892,(R Z3910 u114 114)⟩⟩,⟨⟨⟨Z141,Z4014,Z141,Z141⟩,Z1224,Z2219,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z486,(R Z4141 u114 114),Z486,Z486⟩,Z1533,Z2425,Z3572⟩,⟨Z656,Z1782,Z2765,Z3789⟩,⟨(R u27 Z956 27),(R u101 Z1987 101),(R u121 Z2930 121),Z3931⟩⟩,⟨⟨⟨Z182,Z4079,Z182,Z182⟩,(R (R Z1310 u28 28) u58 58),(R Z2273 u106 106),Z3323⟩,⟨⟨Z519,(R Z4157 u60 60),Z519,Z519⟩,(R u27 Z1570 27),(R (R Z2483 u80 80) u110 110),Z3632⟩,⟨Z747,Z1818,Z2811,Z3832⟩,⟨(R u85 Z1068 85),Z2028,(R u121 Z2973 121),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3956,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1077 21),Z2043,(R u121 Z3028 121)⟩,⟨⟨Z285,Z4086,Z285,Z285⟩,Z1335,(R u101 Z2320 101),Z3333⟩,⟨⟨(R u27 Z528 27),(R Z4162 u60 60),(R u27 Z528 27),(R u27 Z528 27)⟩,(R u96 Z1583 96),Z2488,Z3652⟩,⟨(R Z771 u80 80),(R (R Z1843 u44 44) u52 52),Z2823,Z3854⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3976,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1130 21),Z2064,(R u57 Z3106 57)⟩,⟨⟨(R Z400 u80 80),Z4104,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1436,Z2385,Z3439⟩,⟨Z567,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2636,Z3715⟩,⟨Z830,(R u101 Z1896 101),Z2863,Z3886⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4002 u114 114),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1182,(R (R Z2193 u44 44) u59 59),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z462,(R Z4130 u60 60),Z462,Z462⟩,Z1507,Z2411,Z3521⟩,⟨(R Z613 u80 80),(R u42 Z1729 42),Z2700,Z3773⟩,⟨Z903,(R u37 Z1959 37),(R Z2907 u128 128),Z3916⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4038,(R u20 Z155 20),(R u20 Z155 20)⟩,(R u57 Z1242 57),Z2255,(R Z3258 u128 128)⟩,⟨⟨Z499,(R Z4146 u114 114),Z499,Z499⟩,(R u96 Z1540 96),Z2430,Z3579⟩,⟨(R Z670 u69 69),Z1791,Z2771,Z3816⟩,⟨(R u20 Z995 20),(R u101 Z1998 101),(R u121 Z2935 121),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3960,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1085 21),Z2047,Z3086⟩,⟨⟨Z318,Z4090,Z318,Z318⟩,Z1339,(R u46 Z2332 46),Z3341⟩,⟨⟨Z534,(R Z4166 u60 60),Z534,Z534⟩,Z1595,Z2551,Z3658⟩,⟨(R Z775 u80 80),Z1865,Z2837,Z3873⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3980,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1144 21),(R u57 Z2076 57),(R u57 Z3118 57)⟩,⟨⟨(R Z405 u80 80),Z4108,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u21 Z1452 21),Z2390,Z3465⟩,⟨(R Z587 u44 44),(R u37 (R u1 Z1677 1) 37),Z2643,Z3721⟩,⟨(R u21 (R u1 Z849 1) 21),Z1905,(R (R Z2881 u52 52) u64 64),Z3899⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4007,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u20 Z1195 20),Z2198,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R u42 Z472 42),Z4134,(R u42 Z472 42),(R u42 Z472 42)⟩,(R Z1521 u32 32),Z2415,Z3545⟩,⟨Z618,(R (R Z1763 u106 106) u114 114),(R u37 (R u21 Z2720 21) 37),Z3778⟩,⟨(R u27 (R u20 Z941 20) 27),(R u37 Z1970 37),(R u57 Z2923 57),Z3920⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4043,(R u20 Z161 20),(R u20 Z161 20)⟩,(R u121 Z1268 121),Z2259,(R Z3262 u128 128)⟩,⟨⟨(R Z510 u106 106),Z4150,(R Z510 u106 106),(R Z510 u106 106)⟩,Z1544,(R u46 Z2437 46),Z3601⟩,⟨(R (R Z719 u80 80) u110 110),Z1799,Z2794,Z3825⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),Z2016,(R u121 Z2939 121),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3967,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1106 85),Z2051,Z3098⟩,⟨⟨Z335,Z4095,Z335,Z335⟩,(R u27 Z1358 27),(R u46 (R u42 Z2342 42) 46),Z3401⟩,⟨Z545,(R u96 Z1634 96),(R (R Z2567 u52 52) u58 58),Z3665⟩,⟨Z784,Z1869,Z2841,Z3877⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3992,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1159 85),(R u121 Z2109 121),(R u121 Z3138 121)⟩,⟨⟨Z429,Z4112,Z429,Z429⟩,(R u85 Z1475 85),Z2398,Z3475⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 (R u65 Z1703 65) 101),Z2678,Z3756⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1911 37),Z2886,Z3906⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4011 u60 60),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u96 Z1217 96),Z2211,Z3227⟩,⟨⟨(R u42 Z478 42),(R Z4138 u60 60),(R u42 Z478 42),(R u42 Z478 42)⟩,(R u96 Z1529 96),Z2420,Z3568⟩,⟨Z647,Z1773,(R u101 (R u85 Z2746 85) 101),Z3784⟩,⟨(R u20 Z946 20),Z1983,(R u57 Z2927 57),Z3927⟩⟩,⟨⟨⟨Z176,(R Z4047 u60 60),Z176,Z176⟩,Z1288,Z2269,Z3319⟩,⟨⟨Z516,Z4154,Z516,Z516⟩,Z1553,(R (R Z2460 u44 44) u64 64),Z3610⟩,⟨Z724,Z1811,(R Z2802 u114 114),Z3829⟩,⟨(R u85 Z1064 85),Z2022,(R u121 Z2943 121),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3972,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1110 85),Z2055,Z3102⟩,⟨⟨(R Z349 u69 69),Z4099,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),(R u46 (R u42 Z2348 42) 46),Z3433⟩,⟨(R Z559 u91 91),(R (R u96 Z1654 96) u128 128),(R (R Z2618 u52 52) u59 59),Z3707⟩,⟨Z792,(R u101 Z1891 101),Z2851,Z3882⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3998,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1169 85),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3158⟩,⟨⟨(R u65 Z449 65),Z4126,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1493 85),Z2402,Z3512⟩,⟨Z606,Z1724,(R (R Z2695 u84 84) u114 114),Z3761⟩,⟨(R u20 Z897 20),(R u101 Z1937 101),Z2897,Z3911⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4015,(R u20 Z149 20),(R u20 Z149 20)⟩,(R u96 Z1228 96),Z2220,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z488,(R Z4142 u114 114),Z488,Z488⟩,Z1536,Z2426,Z3574⟩,⟨(R Z665 u69 69),Z1784,Z2766,Z3791⟩,⟨(R (R Z983 u84 84) u91 91),(R u101 Z1988 101),(R u121 Z2931 121),(R Z3932 u114 114)⟩⟩,⟨⟨⟨Z185,Z4080,Z185,Z185⟩,(R (R Z1311 u28 28) u58 58),(R u46 (R u37 Z2278 37) 46),Z3325⟩,⟨⟨(R u27 Z520 27),Z4158,(R u27 Z520 27),(R u27 Z520 27)⟩,(R u27 Z1571 27),(R (R (R Z2484 u80 80) u110 110) u128 128),Z3635⟩,⟨Z763,Z1822,Z2812,Z3833⟩,⟨(R u85 Z1069 85),Z2029,(R u121 Z2976 121),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3957,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1078 21),Z2044,(R u121 Z3036 121)⟩,⟨⟨Z287,(R Z4087 u114 114),Z287,Z287⟩,Z1336,(R u101 Z2322 101),Z3335⟩,⟨⟨(R u27 Z529 27),Z4163,(R u27 Z529 27),(R u27 Z529 27)⟩,(R u96 Z1587 96),(R u57 Z2490 57),Z3653⟩,⟨(R Z772 u80 80),(R (R Z1844 u44 44) u52 52),Z2824,Z3861⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3977,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1131 21),(R u57 (R u42 Z2067 42) 57),(R u57 Z3111 57)⟩,⟨⟨(R Z401 u80 80),Z4105,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u96 Z1439 96),Z2387,Z3445⟩,⟨Z570,Z1659,Z2639,Z3716⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1898 101),Z2869,Z3895⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4003,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u20 Z1188 20),(R (R Z2194 u44 44) u59 59),(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R u42 Z463 42),Z4131,(R u42 Z463 42),(R u42 Z463 42)⟩,Z1517,Z2412,Z3522⟩,⟨(R Z614 u80 80),(R u42 Z1732 42),(R u37 (R u21 Z2710 21) 37),Z3774⟩,⟨Z926,(R u37 Z1960 37),(R Z2909 u128 128),Z3917⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4040,(R u20 Z158 20),(R u20 Z158 20)⟩,(R u57 Z1245 57),Z2256,(R Z3259 u128 128)⟩,⟨⟨Z502,(R Z4147 u114 114),Z502,Z502⟩,(R u96 Z1541 96),Z2432,Z3589⟩,⟨Z671,Z1796,Z2777,Z3817⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),(R u101 Z2000 101),(R u121 Z2936 121),(R Z3937 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3961,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1103 85),Z2048,Z3087⟩,⟨⟨Z331,Z4092,Z331,Z331⟩,Z1340,(R u46 (R u42 Z2335 42) 46),Z3347⟩,⟨⟨Z539,Z4167,Z539,Z539⟩,Z1599,(R (R Z2562 u52 52) u58 58),Z3660⟩,⟨Z778,Z1866,Z2838,Z3874⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3983,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1156 85),(R u57 Z2080 57),(R u57 Z3124 57)⟩,⟨⟨Z406,Z4109,Z406,Z406⟩,(R u21 Z1456 21),Z2392,Z3467⟩,⟨(R (R Z588 u28 28) u44 44),(R u37 (R u1 Z1678 1) 37),Z2644,Z3722⟩,⟨(R u85 (R u65 Z862 65) 85),(R u46 (R u37 Z1907 37) 46),(R Z2882 u52 52),Z3901⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4008,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u20 Z1201 20),Z2201,(R Z3209 u110 110)⟩,⟨⟨Z473,Z4135,Z473,Z473⟩,(R Z1524 u32 32),Z2416,Z3550⟩,⟨(R Z640 u5 5),Z1765,(R u101 (R u85 Z2736 85) 101),Z3780⟩,⟨(R u20 Z943 20),(R u37 Z1971 37),(R u57 Z2924 57),Z3921⟩⟩,⟨⟨⟨Z163,Z4044,Z163,Z163⟩,(R u121 Z1271 121),Z2266,Z3263⟩,⟨⟨Z512,(R Z4151 u60 60),Z512,Z512⟩,Z1545,(R u46 Z2439 46),Z3602⟩,⟨(R (R Z720 u80 80) u110 110),Z1800,Z2795,Z3826⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2017,(R u121 Z2940 121),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3968,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1107 85),Z2052,(R Z3099 u128 128)⟩,⟨⟨Z336,Z4096,Z336,Z336⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u46 Z2345 46),Z3412⟩,⟨Z547,(R u96 Z1637 96),Z2594,Z3668⟩,⟨Z786,(R u37 (R Z1888 u5 5) 37),Z2842,Z3879⟩⟩,⟨⟨⟨Z88,Z3993,Z88,Z88⟩,(R u85 Z1166 85),(R Z2112 u106 106),(R u121 Z3143 121)⟩,⟨⟨(R u65 Z434 65),Z4113,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1481 85),Z2399,Z3508⟩,⟨Z594,(R u101 (R u65 Z1704 65) 101),Z2679,Z3758⟩,⟨Z883,(R u46 (R u37 Z1913 37) 46),Z2888,Z3908⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4012 u60 60),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 Z1222 96),Z2217,Z3231⟩,⟨⟨(R u42 Z479 42),Z4139,(R u42 Z479 42),(R u42 Z479 42)⟩,(R u96 Z1530 96),Z2421,Z3569⟩,⟨Z648,Z1774,Z2753,Z3786⟩,⟨(R u27 Z953 27),(R u101 Z1985 101),(R u57 Z2928 57),Z3928⟩⟩,⟨⟨⟨Z178,Z4048,Z178,Z178⟩,Z1296,(R Z2270 u106 106),Z3321⟩,⟨⟨Z517,Z4155,Z517,Z517⟩,(R u27 Z1565 27),Z2466,Z3613⟩,⟨Z734,Z1813,(R Z2804 u114 114),Z3830⟩,⟨(R u85 Z1065 85),Z2023,(R u121 Z2944 121),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3973 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1111 85),Z2056,(R Z3103 u128 128)⟩,⟨⟨(R Z352 u69 69),Z4100,(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R u27 Z1367 27) u59 59),(R u46 Z2349 46),Z3434⟩,⟨(R Z564 u91 91),(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R Z2619 u52 52) u59 59),Z3708⟩,⟨Z795,(R u101 Z1892 101),Z2855,Z3883⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3999,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1170 85),Z2170,Z3167⟩,⟨⟨(R u65 Z450 65),Z4127,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1496,Z2404,Z3514⟩,⟨Z607,(R u42 Z1726 42),(R (R Z2696 u84 84) u114 114),Z3763⟩,⟨(R u20 Z898 20),(R u101 Z1941 101),Z2898,Z3913⟩⟩,⟨⟨⟨Z150,Z4016,Z150,Z150⟩,(R Z1231 u84 84),Z2221,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z491,(R Z4143 u114 114),Z491,Z491⟩,(R u96 Z1537 96),Z2427,Z3575⟩,⟨(R Z666 u69 69),Z1785,Z2767,Z3792⟩,⟨(R (R Z984 u84 84) u91 91),(R u101 Z1995 101),(R u121 Z2932 121),Z3933⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4083,(R Z188 u84 84),(R Z188 u84 84)⟩,(R (R Z1312 u28 28) u58 58),(R u37 Z2291 37),Z3327⟩,⟨⟨Z521,Z4159,Z521,Z521⟩,(R u27 Z1572 27),(R (R (R Z2485 u80 80) u110 110) u128 128),Z3644⟩,⟨Z764,(R (R Z1839 u44 44) u52 52),Z2813,Z3835⟩,⟨(R u85 Z1073 85),Z2030,(R u121 Z2979 121),(R Z3953 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3958 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1080 21),Z2045,(R u121 Z3037 121)⟩,⟨⟨Z288,(R Z4088 u114 114),Z288,Z288⟩,Z1337,(R Z2325 u110 110),Z3337⟩,⟨⟨(R u27 Z531 27),Z4164,(R u27 Z531 27),(R u27 Z531 27)⟩,(R u96 Z1588 96),Z2511,Z3654⟩,⟨(R Z773 u80 80),Z1854,Z2829,Z3866⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3978 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1133 21),(R u57 (R u42 Z2070 42) 57),(R u57 Z3112 57)⟩,⟨⟨(R Z403 u80 80),(R Z4106 u114 114),(R Z403 u80 80),(R Z403 u80 80)⟩,(R (R Z1444 u84 84) u91 91),Z2388,Z3446⟩,⟨Z576,(R u37 (R u1 Z1666 1) 37),Z2641,Z3718⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1901 101),Z2875,Z3897⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4004,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u20 Z1189 20),(R (R Z2195 u44 44) u59 59),(R Z3206 u128 128)⟩,⟨⟨(R u42 Z469 42),Z4132,(R u42 Z469 42),(R u42 Z469 42)⟩,Z1518,Z2413,Z3524⟩,⟨(R Z616 u80 80),Z1735,(R u37 (R u21 Z2716 21) 37),Z3775⟩,⟨(R (R Z932 u84 84) u114 114),(R u37 Z1961 37),(R Z2910 u128 128),Z3918⟩⟩,⟨⟨⟨Z159,Z4041,Z159,Z159⟩,(R u57 (R u27 Z1248 27) 57),Z2257,(R Z3260 u128 128)⟩,⟨⟨(R Z507 u106 106),Z4148,(R Z507 u106 106),(R Z507 u106 106)⟩,(R u96 Z1542 96),Z2434,Z3596⟩,⟨Z688,Z1797,Z2778,Z3821⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),Z2009,(R u121 Z2937 121),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3962,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1104 85),Z2049,Z3092⟩,⟨⟨Z333,Z4093,Z333,Z333⟩,(R u27 Z1352 27),(R u46 (R u42 Z2340 42) 46),Z3351⟩,⟨Z542,(R Z1605 u91 91),(R (R Z2563 u52 52) u58 58),Z3661⟩,⟨Z781,Z1867,Z2839,Z3875⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3984,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1157 85),(R u121 Z2102 121),(R u121 Z3132 121)⟩,⟨⟨(R u1 Z408 1),Z4110,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1462 21),Z2394,Z3470⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 (R u65 Z1692 65) 101),Z2645,Z3724⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1908 37),(R (R Z2884 u52 52) u64 64),Z3904⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4009,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1206 u32 32),Z2203,(R (R Z3210 u110 110) u128 128)⟩,⟨⟨(R u42 Z474 42),Z4136,(R u42 Z474 42),(R u42 Z474 42)⟩,(R Z1526 u32 32),Z2417,Z3563⟩,⟨(R Z642 u5 5),Z1770,(R u101 (R u85 Z2742 85) 101),Z3782⟩,⟨(R u27 (R u20 Z944 20) 27),(R u37 Z1972 37),(R u57 Z2925 57),Z3923⟩⟩,⟨⟨⟨Z172,Z4045,Z172,Z172⟩,(R u121 Z1280 121),Z2267,Z3317⟩,⟨⟨Z513,Z4152,Z513,Z513⟩,Z1546,Z2444,Z3603⟩,⟨(R (R Z721 u80 80) u110 110),Z1801,Z2799,Z3827⟩,⟨(R u85 Z1060 85),Z2019,(R u121 Z2941 121),Z3942⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3969,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1108 85),Z2053,(R Z3100 u128 128)⟩,⟨⟨Z343,(R Z4097 u60 60),Z343,Z343⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),(R u46 (R u42 Z2346 42) 46),Z3427⟩,⟨Z551,(R u96 Z1643 96),(R (R Z2615 u52 52) u59 59),Z3670⟩,⟨Z788,(R u101 Z1889 101),Z2849,Z3880⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3994,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1167 85),(R u46 (R u42 Z2124 42) 46),(R u121 Z3144 121)⟩,⟨⟨(R u65 Z437 65),Z4124,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1487 85),Z2400,Z3509⟩,⟨Z601,Z1712,Z2681,Z3759⟩,⟨(R u20 Z894 20),(R u101 Z1932 101),Z2889,Z3909⟩⟩,⟨⟨⟨Z139,Z4013,Z139,Z139⟩,(R u96 Z1223 96),Z2218,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z480,Z4140,Z480,Z480⟩,Z1532,Z2424,Z3570⟩,⟨Z651,Z1775,Z2764,Z3787⟩,⟨(R u27 Z954 27),(R u101 Z1986 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3930⟩⟩,⟨⟨⟨Z180,Z4049,Z180,Z180⟩,Z1305,(R Z2271 u106 106),Z3322⟩,⟨⟨(R u27 Z518 27),(R Z4156 u60 60),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u27 Z1566 27),(R (R Z2482 u110 110) u128 128),Z3620⟩,⟨Z740,Z1814,Z2806,Z3831⟩,⟨(R u85 Z1066 85),Z2025,(R u121 Z2945 121),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3974,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1112 85),Z2057,(R Z3104 u128 128)⟩,⟨⟨Z353,Z4101,Z353,Z353⟩,(R u96 Z1432 96),Z2382,Z3436⟩,⟨Z565,(R (R u96 (R Z1656 u80 80) 96) u128 128),Z2626,Z3712⟩,⟨(R Z798 u32 32),(R u101 Z1894 101),Z2856,Z3884⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4000,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1171 85),Z2188,(R u46 Z3168 46)⟩,⟨⟨Z455,Z4128,Z455,Z455⟩,Z1500,Z2406,Z3515⟩,⟨Z611,(R u42 Z1727 42),(R (R Z2697 u84 84) u114 114),Z3764⟩,⟨(R u20 Z899 20),(R Z1957 u110 110),Z2904,Z3914⟩⟩,⟨⟨⟨(R u20 Z151 20),Z4036,(R u20 Z151 20),(R u20 Z151 20)⟩,Z1235,Z2222,(R Z3237 u59 59)⟩,⟨⟨Z496,(R Z4144 u114 114),Z496,Z496⟩,(R u96 Z1538 96),Z2428,Z3577⟩,⟨(R Z668 u69 69),Z1787,Z2768,Z3810⟩,⟨(R u20 Z990 20),(R u101 Z1996 101),(R u121 Z2933 121),Z3934⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4084,(R Z190 u84 84),(R Z190 u84 84)⟩,(R Z1313 u58 58),(R u101 Z2313 101),Z3328⟩,⟨⟨(R u27 Z522 27),Z4160,(R u27 Z522 27),(R u27 Z522 27)⟩,(R Z1577 u32 32),(R (R Z2486 u80 80) u128 128),Z3645⟩,⟨Z766,(R Z1841 u52 52),Z2814,Z3840⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2031,(R u121 Z3026 121),Z3954⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
