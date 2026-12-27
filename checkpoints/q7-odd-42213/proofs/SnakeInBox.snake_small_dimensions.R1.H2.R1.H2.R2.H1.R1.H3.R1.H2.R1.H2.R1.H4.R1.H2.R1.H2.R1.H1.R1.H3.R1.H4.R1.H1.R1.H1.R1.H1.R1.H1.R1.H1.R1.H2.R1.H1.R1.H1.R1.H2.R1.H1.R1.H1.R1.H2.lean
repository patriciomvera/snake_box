import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15302156388) (lf 155653) (lf 155653)) (lf 12684992677) (lf 893005) (lf 17114783927)) (node (node (lf 7379454313395251101828) (lf 12885778496) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 33538661720085) (lf 1540282755446259734) (lf 3358995)) (node (node (lf 14563860617) (lf 16644882534) (lf 14563860617) (lf 14563860617)) (lf 139100905971869) (lf 17114603743) (lf 3408201)) (node (lf 6641602578041397330052) (lf 125907571875973) (lf 1007723) (lf 3391859))) (node (node (node (lf 4630585349) (lf 13087604776) (lf 4630585349) (lf 4630585349)) (lf 16040468655) (lf 16040730831) (lf 114248139091603012690067514)) (node (node (lf 927837190414786694) (lf 15436636262) (lf 927837190414786694) (lf 927837190414786694)) (lf 1396146124410372118) (lf 15101272277) (lf 3326245)) (node (lf 981886983818403986) (lf 106115691372719) (lf 15101313240) (lf 3539285)) (node (lf 96218610196615) (lf 98531217785703672605851654) (lf 139104127590605) (lf 3383707))) (node (node (node (lf 4764917767) (lf 109963242962996) (lf 4764917767) (lf 4764917767)) (lf 11215841098488869093392) (lf 114912858284177) (lf 69826438225983)) (node (node (lf 14161240211) (lf 139651399532616) (lf 14161240211) (lf 14161240211)) (lf 12819325083) (lf 8389402715) (lf 3326251)) (node (lf 122058542629014) (lf 1441187619047702560) (lf 13134568226422339960868) (lf 3490145)) (node (lf 10920688686960707141640) (lf 44535120453641) (lf 140203773452463) (lf 138548129792016))) (node (node (node (lf 9740061023700435124228) (lf 117659958689846) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12953460881) (lf 14698602707) (lf 3252619)) (node (node (lf 1252047979033059334) (lf 139652339056726) (lf 1252047979033059334) (lf 1252047979033059334)) (lf 33538661785629) (lf 53332690034775) (lf 3326269)) (node (lf 29140078370853) (lf 1859779) (lf 1108016365720846534) (lf 3506535)) (node (lf 1433773) (lf 876621) (lf 2023651) (lf 11275624488)))) (node (node (node (node (lf 1204357) (lf 1335403) (lf 1204357) (lf 1204357)) (lf 15906349229) (lf 15906480325) (lf 16712122584)) (node (node (lf 112710479126669) (lf 139650862661696) (lf 112710479126669) (lf 112710479126669)) (lf 1387137825643986964) (lf 9076770979996205891734) (lf 3227925)) (node (node (lf 14496743560) (lf 2031851) (lf 14496743560) (lf 14496743560)) (lf 9298023808194401632412) (lf 140202699579599) (lf 3539273)) (node (lf 30239724216359) (lf 125908377182341) (lf 2056427) (lf 3449251))) (node (node (node (lf 4630814725) (lf 123156577386536) (lf 4630814725) (lf 4630814725)) (lf 12819226767) (lf 16040845519) (lf 17114816731)) (node (node (lf 792713258540826760) (lf 16913031292) (lf 792713258540826760) (lf 792713258540826760)) (lf 1107989974220161190) (lf 136904298930377) (lf 3326247)) (node (lf 85835946946058649289785356) (lf 17114341567) (lf 1859683) (lf 3473751)) (node (lf 127004935774343) (lf 127008023060679) (lf 1957999) (lf 3539327))) (node (node (node (lf 10134560903) (lf 125356405981236) (lf 10134560903) (lf 10134560903)) (lf 11879702697) (lf 123709085556937) (lf 1720444884026638398)) (node (node (lf 46732801122323) (lf 126458065109076) (lf 46732801122323) (lf 46732801122323)) (lf 1548349) (lf 8389353501) (lf 3473717)) (node (lf 53330676293661) (lf 106115691421873) (lf 125909249589412) (lf 3309923)) (node (lf 10920940892388331913224) (lf 12101424440460528091144) (lf 16040730801) (lf 100066027552796))) (node (node (node (lf 11342520455) (lf 12214689846) (lf 11342520455) (lf 11342520455)) (lf 3959857203) (lf 5704818709) (lf 3350935)) (node (node (lf 1237127) (lf 15772418144) (lf 1237127) (lf 1237127)) (lf 106115557187741) (lf 69825498701903) (lf 3440961)) (node (lf 55528088969221) (lf 55531042054213) (lf 1108016365720617126) (lf 3342697)) (node (lf 1053944579064430754) (lf 1695949) (lf 2056403) (lf 12885426211)))) (node (node (node (node (lf 1335431) (lf 16912449571) (lf 1335431) (lf 1335431)) (lf 4228259887) (lf 5436465223) (lf 2040024)) (node (node (lf 918828891648401540) (lf 14228676692) (lf 918828891648401540) (lf 918828891648401540)) (lf 12148162724) (lf 14564384981) (lf 3326231)) (node (node (lf 1270064574820999186) (lf 17047576702) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 35738356211759) (lf 9371954918371161194702) (lf 3260747)) (node (lf 56627600613383) (lf 1630279) (lf 13429720636300764741676) (lf 3309947))) (node (node (node (lf 11074117765) (lf 15771959336) (lf 11074117765) (lf 11074117765)) (lf 1450033) (lf 1712209) (lf 8389615725)) (node (node (lf 936845489248256136) (lf 117661166649416) (lf 936845489248256136) (lf 936845489248256136)) (lf 9076653868811560468630) (lf 9150593986187843240136) (lf 3457321)) (node (lf 12617752730) (lf 12819292335) (lf 1876069) (lf 3277149)) (node (lf 6715398561535624495238) (lf 127008023044231) (lf 13503516619794991923246) (lf 9664225296))) (node (node (node (lf 13355835527) (lf 16644472884) (lf 13355835527) (lf 13355835527)) (lf 106114751766697) (lf 14027432081) (lf 1148555360443547838)) (node (node (lf 46732801122309) (lf 138552693194836) (lf 46732801122309) (lf 46732801122309)) (lf 33539064504349) (lf 8389402701) (lf 3408183)) (node (lf 303139) (lf 12953567408) (lf 61029942616135) (lf 3424613)) (node (lf 96768366002340) (lf 114912455614661) (lf 130857723101360) (lf 117658213859356))) (node (node (node (lf 110510650499205) (lf 139650191573046) (lf 110510650499205) (lf 110510650499205)) (lf 12282405043) (lf 118761551708356) (lf 3522821)) (node (node (lf 14429642887) (lf 126459138850916) (lf 14429642887) (lf 14429642887)) (lf 139100906021021) (lf 123710025195735) (lf 3547567)) (node (lf 99517413531813) (lf 55531042021381) (lf 57731273269289) (lf 3309933)) (node (lf 7315267629) (lf 1925339) (lf 1728691) (lf 13422362659)))) (node (node (node (node (lf 873787397950718084) (lf 98967321215016) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449600047) (lf 7449731143) (lf 8389615675)) (node (node (lf 13892722831) (lf 15033983072) (lf 13892722831) (lf 13892722831)) (lf 30239992635415) (lf 136903762043081) (lf 3391773)) (node (lf 14698127515) (lf 69823216672815) (lf 6510223393) (lf 3375445)) (node (lf 88858040197222780681601030) (lf 47833655336967) (lf 15906676909) (lf 3416479))) (node (node (node (lf 1543577607) (lf 100067638165556) (lf 1543577607) (lf 1543577607)) (lf 35737416605737) (lf 44535388905489) (lf 16980590780)) (node (node (lf 3422724115) (lf 13422649416) (lf 3422724115) (lf 3422724115)) (lf 94905178124558541550665754) (lf 14967070875) (lf 3195179)) (node (lf 14966546583) (lf 9371810785588751548590) (lf 13134568226422340206660) (lf 3342687)) (node (lf 26940786663461) (lf 1646665) (lf 16040911023) (lf 117657408552976))) (node (node (node (lf 1122313) (lf 12214362166) (lf 1122313) (lf 1122313)) (lf 11879686289) (lf 8265082710607389065360) (lf 3162371)) (node (node (lf 47832446984211) (lf 126458199326806) (lf 47832446984211) (lf 47832446984211)) (lf 68723839311925) (lf 5704884253) (lf 3522871)) (node (lf 1368227) (lf 811075) (lf 13208364209916567371846) (lf 3359079)) (node (lf 96768365985928) (lf 972891882211819656) (lf 1007667) (lf 10469859356))) (node (node (node (lf 11342585993) (lf 117660629778496) (lf 11342585993) (lf 11342585993)) (lf 12282388627) (lf 52232641372183) (lf 3178761)) (node (node (lf 118209782145171) (lf 138553766936676) (lf 118209782145171) (lf 118209782145171)) (lf 139101174472877) (lf 140202833862871) (lf 3162439)) (node (lf 125905424130181) (lf 125907840344261) (lf 1621353597059530792) (lf 3309935)) (node (lf 11879686309) (lf 663629) (lf 16712130775) (lf 14362001443))))) (node (node (node (node (node (lf 155655) (lf 15435874339) (lf 155655) (lf 155655)) (lf 11611185293) (lf 7315496973) (lf 16577781975)) (node (node (lf 1155085) (lf 15772155968) (lf 1155085) (lf 1155085)) (lf 11363464594523139899412) (lf 9076798002144061571270) (lf 3391763)) (node (node (lf 1228936) (lf 138553901154406) (lf 1228936) (lf 1228936)) (lf 139100905906333) (lf 140202699612375) (lf 3424585)) (node (lf 8412490009117514285188) (lf 125908377247941) (lf 1941739) (lf 3506547))) (node (node (node (lf 2483134469) (lf 109962437656616) (lf 2483134469) (lf 2483134469)) (lf 12819226791) (lf 14966972615) (lf 17114833147)) (node (node (lf 26940249612297) (lf 2031683) (lf 26940249612297) (lf 26940249612297)) (lf 1396149973036613654) (lf 136903762026697) (lf 3211559)) (node (lf 1286173) (lf 12953575607) (lf 15101313232) (lf 3359063)) (node (lf 127005338443943) (lf 98531217821735768159698950) (lf 139104127590573) (lf 3408255))) (node (node (node (lf 4765048839) (lf 116560312827956) (lf 4765048839) (lf 4765048839)) (lf 11215908654132681342992) (lf 15101206735) (lf 1720444884832075870)) (node (node (lf 945853788618670227) (lf 117661971955796) (lf 945853788618670227) (lf 945853788618670227)) (lf 12550824091) (lf 6510305309) (lf 3178801)) (node (lf 122058542596238) (lf 11806208975238779502624) (lf 130307497435301) (lf 3514795)) (node (lf 10920940892388331929636) (lf 57729796874309) (lf 131407143362735) (lf 10469269532))) (node (node (node (lf 9740205138888510980100) (lf 123157516910646) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 7084346957107568115856) (lf 14430134419) (lf 3260675)) (node (node (lf 1237139) (lf 125359358771296) (lf 1237139) (lf 1237139)) (lf 68723570810925) (lf 69825498701915) (lf 3350935)) (node (lf 55528357437477) (lf 1613893) (lf 1108016365720846502) (lf 3539303)) (node (lf 1925293) (lf 745551) (lf 2023635) (lf 12080930868)))) (node (node (node (node (lf 1335429) (lf 1925283) (lf 1335429) (lf 1335429)) (lf 15906218125) (lf 13758931085) (lf 2040054)) (node (node (lf 95118293049477) (lf 13422362691) (lf 95118293049477) (lf 95118293049477)) (lf 1387141674136010772) (lf 9076798002144061472918) (lf 3211543)) (node (node (lf 14496743560) (lf 16912449643) (lf 14496743560) (lf 14496743560)) (lf 1564735) (lf 14967038159) (lf 3162443)) (node (lf 56628003282983) (lf 7822338331541218279556) (lf 1941613) (lf 3187075))) (node (node (node (lf 78582687194285503361908741) (lf 125355600674856) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 16040583343) (lf 14966972559) (lf 17114816699)) (node (node (lf 936828446616682632) (lf 17046683715) (lf 936828446616682632) (lf 936828446616682632)) (lf 1107989974220161174) (lf 15101272265) (lf 3375401)) (node (lf 103914386186381) (lf 12819325111) (lf 6913040483) (lf 3490135)) (node (lf 127005875364007) (lf 118210990497927) (lf 69826438291535) (lf 10939924496))) (node (node (node (lf 11208302727) (lf 126455917625396) (lf 11208302727) (lf 11208302727)) (lf 106114751783057) (lf 14027432137) (lf 14093884496544365527102)) (node (node (lf 29139004465157) (lf 14227955796) (lf 29139004465157) (lf 29139004465157)) (lf 35738222026805) (lf 6510256205) (lf 3506485)) (node (lf 53330676293649) (lf 106115624304816) (lf 1062975421309026468) (lf 3342691)) (node (lf 92919941079177) (lf 12101532526851584983048) (lf 15973843152) (lf 105563585773596))) (node (node (node (lf 13490004103) (lf 15772074038) (lf 13490004103) (lf 13490004103)) (lf 3557187603) (lf 186922681532436) (lf 3449251)) (node (node (lf 1499287) (lf 16644833376) (lf 1499287) (lf 1499287)) (lf 139101174472891) (lf 69825364451415) (lf 3473729)) (node (lf 55528894341157) (lf 46734143692805) (lf 9076870067985174806694) (lf 3178861)) (node (lf 1417261) (lf 1925325) (lf 2056371) (lf 12886237248)))) (node (node (node (node (lf 1597575) (lf 16912769148) (lf 1597575) (lf 1597575)) (lf 7449485359) (lf 6376005711) (lf 2056315)) (node (node (lf 1171471) (lf 14362001475) (lf 1171471) (lf 1171471)) (lf 103366241173668) (lf 123709622509769) (lf 3162395)) (node (node (lf 1270064576834273307) (lf 16913465468) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 69823350956087) (lf 1843297) (lf 3293515)) (node (lf 30239724199943) (lf 47834058006599) (lf 13429788191944845393964) (lf 3342715))) (node (node (node (lf 13221601413) (lf 16644374568) (lf 13221601413) (lf 13221601413)) (lf 35737416622121) (lf 53331750412361) (lf 1711436586065690684)) (node (node (lf 936845489248239752) (lf 123158724870216) (lf 936845489248239752) (lf 936845489248239752)) (lf 4228358203) (lf 778331) (lf 3506473)) (node (lf 103364630364300) (lf 140200551833775) (lf 59930162520101) (lf 3342685)) (node (lf 8486285992611741450374) (lf 7896134315035445444742) (lf 13503584176538449985582) (lf 13087408144))) (node (node (node (lf 13355901063) (lf 138550545711156) (lf 13355901063) (lf 13355901063)) (lf 11879686313) (lf 15101206729) (lf 1148555359906676926)) (node (node (lf 10182836931262867980292) (lf 139652204838996) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 68723570860085) (lf 6510190621) (lf 3424567)) (node (lf 319523) (lf 12953551024) (lf 57731273252903) (lf 3457381)) (node (lf 792726454291169416) (lf 119311039013061) (lf 15973613744) (lf 123155772080156))) (node (node (node (lf 11342520453) (lf 13087801408) (lf 11342520453) (lf 11342520453)) (lf 12550840499) (lf 14295908548) (lf 3547567)) (node (node (lf 14429905047) (lf 15301697636) (lf 14429905047) (lf 14429905047)) (lf 106115557138605) (lf 140202833862875) (lf 3178821)) (node (lf 125905692598437) (lf 97926681079912863791333380) (lf 57731139051561) (lf 3342701)) (node (lf 4094009381) (lf 1053962173398220994) (lf 1126035161941164210) (lf 13423108168)))) (node (node (node (node (lf 1089541) (lf 100066832859176) (lf 1089541) (lf 1089541)) (lf 11879702695) (lf 7449862223) (lf 8523833435)) (node (node (lf 11745222791) (lf 15301640259) (lf 11745222791) (lf 11745222791)) (lf 34638307581975) (lf 14564384969) (lf 3244321)) (node (lf 120407060603027) (lf 106115691405495) (lf 1585320401457250336) (lf 3391829)) (node (lf 88859811084653856798556166) (lf 56629748359175) (lf 16980484301) (lf 3441021))) (node (node (node (lf 2617319431) (lf 105565196386356) (lf 2617319431) (lf 2617319431)) (lf 26941055115281) (lf 53331750363153) (lf 139105000063164)) (node (node (lf 1812127763) (lf 15772221512) (lf 1812127763) (lf 1812127763)) (lf 12819341499) (lf 14698569883) (lf 3244331)) (node (lf 14966546575) (lf 1581121) (lf 13134568226422340206628) (lf 3375457)) (node (lf 22542605918217) (lf 44535120453701) (lf 17114718415) (lf 125353990062096))) (node (node (node (lf 40134925950983) (lf 13087719478) (lf 40134925950983) (lf 40134925950983)) (lf 106114751733905) (lf 14430150867) (lf 3187075)) (node (node (lf 47832446984199) (lf 15772336214) (lf 47832446984199) (lf 47832446984199)) (lf 35738221912093) (lf 8389304349) (lf 3391803)) (node (lf 1466531) (lf 1614019) (lf 13208364209916567371814) (lf 3408231)) (node (lf 385069) (lf 972891882211803272) (lf 811059) (lf 16644276252))) (node (node (node (lf 13490069641) (lf 123158187999296) (lf 13490069641) (lf 13490069641)) (lf 1482805) (lf 188022797295686) (lf 3326217)) (node (node (lf 12282159239) (lf 139653278580836) (lf 12282159239) (lf 12282159239)) (lf 139101174472861) (lf 15101321431) (lf 3227975)) (node (lf 99517413499013) (lf 112713432342661) (lf 893035) (lf 3342703)) (node (lf 12685025453) (lf 7315529805) (lf 16712130743) (lf 14362632278))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15436374118) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218149) (lf 14027432133) (lf 16577781943)) (node (node (lf 86321394720901) (lf 16644571200) (lf 86321394720901) (lf 86321394720901)) (lf 1387141674136125476) (lf 8191327264458147414166) (lf 3522835)) (node (node (lf 14496743560) (lf 139653412798566) (lf 14496743560) (lf 14496743560)) (lf 7084401006900703232156) (lf 14967070935) (lf 3457353)) (node (lf 8412526040113556504708) (lf 117111747289221) (lf 1958123) (lf 3539315))) (node (node (node (lf 2483200005) (lf 116559507521576) (lf 2483200005) (lf 2483200005)) (lf 11745419407) (lf 16040714439) (lf 16980599003)) (node (node (lf 82209907429036952849072136) (lf 2031811) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11437260579116744491030) (lf 14564368585) (lf 3227943)) (node (lf 4093878299) (lf 12953575599) (lf 123709958062288) (lf 3408215)) (node (lf 100616656707719) (lf 118211393167559) (lf 130307497500845) (lf 3441023))) (node (node (node (lf 79187223900077411688054791) (lf 117659824472116) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 106114751783081) (lf 123709085573265) (lf 1720444884832075838)) (node (node (lf 29139004465171) (lf 123159530176596) (lf 29139004465171) (lf 29139004465171)) (lf 16845856923) (lf 8389353557) (lf 3375413)) (node (lf 35736342732817) (lf 1441187619047604256) (lf 129757741859012) (lf 3539297)) (node (lf 10920940888539839889416) (lf 57729796874249) (lf 140203773255855) (lf 92369446043676))) (node (node (node (lf 9731907719) (lf 125356540198966) (lf 9731907719) (lf 9731907719)) (lf 1466419) (lf 8043744303020015894674) (lf 3293443)) (node (node (lf 12282159251) (lf 126458870415456) (lf 12282159251) (lf 12282159251)) (lf 95509714830349899919622172) (lf 53332690001999) (lf 3375425)) (node (lf 29139809902597) (lf 46734412161093) (lf 1071983720075411622) (lf 3178857)) (node (lf 1532079) (lf 876635) (lf 2023603) (lf 12214255651)))) (node (node (node (node (lf 1597573) (lf 2031651) (lf 1597573) (lf 1597573)) (lf 1433647) (lf 1062963875027648652) (lf 16712122584)) (node (node (lf 112710479093893) (lf 13423370312) (lf 112710479093893) (lf 112710479093893)) (lf 103366241173668) (lf 9076798001593970114710) (lf 3227927)) (node (node (lf 1769608) (lf 16913358972) (lf 1769608) (lf 1769608)) (lf 35738356244535) (lf 17114587351) (lf 3195211)) (node (lf 30239321546759) (lf 8412634141899923931268) (lf 68726792429645) (lf 3219847))) (node (node (node (lf 11074084997) (lf 126455112319016) (lf 11074084997) (lf 11074084997)) (lf 16040452239) (lf 16040714383) (lf 16846119099)) (node (node (lf 7674638247921714299016) (lf 17047249022) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1107986125593821334) (lf 16711950553) (lf 3408169)) (node (lf 103364630364300) (lf 140200551866551) (lf 106993846205060452603936802) (lf 3539287)) (node (lf 127005338427527) (lf 127008023109831) (lf 69826438291503) (lf 98965710602256))) (node (node (node (lf 13355786375) (lf 12080472116) (lf 13355786375) (lf 13355786375)) (lf 12953460911) (lf 15101206733) (lf 1148555360443678942)) (node (node (lf 46731190509573) (lf 15772319828) (lf 46731190509573) (lf 46731190509573)) (lf 35738222026781) (lf 8389402709) (lf 3522869)) (node (lf 1297089471455658000) (lf 12953567420) (lf 129757741613220) (lf 3375461)) (node (lf 97318121824393) (lf 12101532530700077023240) (lf 15973843120) (lf 109961632350236))) (node (node (node (lf 110512261111943) (lf 16644489270) (lf 110512261111943) (lf 110512261111943)) (lf 3959873587) (lf 118761551708356) (lf 3482023)) (node (node (lf 1761431) (lf 138553498501216) (lf 1761431) (lf 1761431)) (lf 103916399665309) (lf 69825364418639) (lf 3506497)) (node (lf 55528894275589) (lf 55530236715013) (lf 57731273498697) (lf 3195245)) (node (lf 3288703013) (lf 1794255) (lf 1859795) (lf 1335363)))) (node (node (node (node (lf 1335443) (lf 17046683683) (lf 1335443) (lf 1335443)) (lf 4228243495) (lf 7449747535) (lf 8523849851)) (node (node (lf 9731956871) (lf 14362894422) (lf 9731956871) (lf 9731956871)) (lf 12617949348) (lf 136904298930391) (lf 3277083)) (node (node (lf 10537361555) (lf 17047683198) (lf 10537361555) (lf 10537361555)) (lf 69823350956079) (lf 6510338129) (lf 3342667)) (node (lf 56628540203047) (lf 56630151028807) (lf 16980484325) (lf 3375485))) (node (node (node (lf 13221798021) (lf 138549740404776) (lf 13221798021) (lf 13221798021)) (lf 26941189333009) (lf 53331750412305) (lf 16980590828)) (node (node (lf 1204243) (lf 125357748158536) (lf 1204243) (lf 1204243)) (lf 4094124059) (lf 1007707) (lf 3522857)) (node (lf 12617752716) (lf 17114325175) (lf 55531981545509) (lf 3211615)) (node (lf 8486322024707295297670) (lf 8486430125394151096454) (lf 17114718439) (lf 109960827043856))) (node (node (node (lf 13356032135) (lf 139650057355316) (lf 13356032135) (lf 13356032135)) (lf 106114751766673) (lf 14027399313) (lf 1148553160883421374)) (node (node (lf 10182981046450943836164) (lf 123159664394326) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 35738221977645) (lf 8389402653) (lf 3473719)) (node (lf 811043) (lf 565315) (lf 61029808365607) (lf 3506533)) (node (lf 92919873962120) (lf 7969930299079227113608) (lf 15839396016) (lf 125354795368476))) (node (node (node (lf 13490004101) (lf 109964048269376) (lf 13490004101) (lf 13490004101)) (lf 12148170899) (lf 14497259716) (lf 3383707)) (node (node (lf 12282159251) (lf 15772450916) (lf 12282159251) (lf 12282159251)) (lf 139101174472885) (lf 15101321435) (lf 3260741)) (node (lf 99517145063557) (lf 97926681115943859833552900) (lf 1621353597059760200) (lf 3211631)) (node (lf 7315234853) (lf 1679437) (lf 17114800375) (lf 14227767331)))) (node (node (node (node (lf 1409359877) (lf 105564391079976) (lf 1409359877) (lf 1409359877)) (lf 12819243183) (lf 14027448519) (lf 8523833403)) (node (node (lf 13892706439) (lf 15302418532) (lf 13892706439) (lf 13892706439)) (lf 1396149973036711974) (lf 16711885015) (lf 3178789)) (node (lf 12550627475) (lf 12953575611) (lf 123710025179345) (lf 3473749)) (node (lf 88859811120685952352403462) (lf 56630687948871) (lf 16980484269) (lf 3539325))) (node (node (node (lf 4764803079) (lf 12080144436) (lf 4764803079) (lf 4764803079)) (lf 35737416605713) (lf 12396644407632502292496) (lf 16980476092)) (node (node (lf 10109040946669330530323) (lf 16644636744) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 12685107355) (lf 1126021967331868826) (lf 3260715)) (node (lf 104463940632718) (lf 35738356260913) (lf 13134550210374361710628) (lf 3408225)) (node (lf 26940786663433) (lf 57729259987013) (lf 17114718383) (lf 126453501706256))) (node (node (node (lf 40134925950981) (lf 109963377180726) (lf 40134925950981) (lf 40134925950981)) (lf 12953460905) (lf 14698586323) (lf 3195139)) (node (node (lf 1252030384766599174) (lf 16644751446) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 68723839311917) (lf 12839492374438240419868) (lf 3178813)) (node (lf 1859747) (lf 1630403) (lf 13208337187768711561254) (lf 3424615)) (node (lf 483373) (lf 647245) (lf 203417839222834) (lf 138548935098396))) (node (node (node (lf 110512261177481) (lf 125357211287616) (lf 110512261177481) (lf 110512261177481)) (lf 33538661834773) (lf 188022797295638) (lf 3457297)) (node (node (lf 14429642887) (lf 15435915366) (lf 14429642887) (lf 14429642887)) (lf 103915996946589) (lf 140202833862863) (lf 3342663)) (node (lf 125906229502117) (lf 125908377215173) (lf 909419) (lf 3482023)) (node (lf 11879686285) (lf 630853) (lf 17114783975) (lf 15033172003))))) (node (node (node (node (node (lf 1106053) (lf 1925155) (lf 1106053) (lf 1106053)) (lf 12684992653) (lf 15906513101) (lf 16577650871)) (node (node (lf 95118293082253) (lf 138551351017536) (lf 95118293082253) (lf 95118293082253)) (lf 1387141674136125460) (lf 9076798002144061571222) (lf 3178773)) (node (node (lf 1769622) (lf 2031723) (lf 1769622) (lf 1769622)) (lf 9298023808194401697964) (lf 17114587355) (lf 3490121)) (node (lf 1368103) (lf 125907840311429) (lf 1925347) (lf 3252619))) (node (node (node (lf 4630683653) (lf 117659019165736) (lf 4630683653) (lf 4630683653)) (lf 16040452263) (lf 13893165199) (lf 16980598971)) (node (node (lf 82209907429036952849055752) (lf 16912449603) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 855784546461073558) (lf 16711885013) (lf 3309863)) (node (lf 33537319477269) (lf 140200686117039) (lf 15101264080) (lf 3424599)) (node (lf 127005875314855) (lf 127007486189767) (lf 9298226494919463764140) (lf 3506559))) (node (node (node (lf 9597689991) (lf 123157382692916) (lf 9597689991) (lf 9597689991)) (lf 97318524493969) (lf 14027448465) (lf 1720444884831944766)) (node (node (lf 46731190509587) (lf 125358553464916) (lf 46731190509587) (lf 46731190509587)) (lf 9224227824150620029082) (lf 6107602973) (lf 3391797)) (node (lf 53328528777233) (lf 1441187618913386528) (lf 129757741858980) (lf 3228003)) (node (lf 10920940892388331929608) (lf 12101532530700077023300) (lf 9372022478413690945710) (lf 98966515908636))) (node (node (node (lf 110510650499207) (lf 126456051843126) (lf 110510650499207) (lf 110510650499207)) (lf 3691421747) (lf 1744981) (lf 3326211)) (node (node (lf 14429642899) (lf 15033262176) (lf 14429642899) (lf 14429642899)) (lf 106115557187765) (lf 69825498701911) (lf 3408193)) (node (lf 55528894308389) (lf 55530505183301) (lf 1108012517094375590) (lf 3309929)) (node (lf 1925295) (lf 12175328519692063703106) (lf 2056419) (lf 12215148598)))) (node (node (node (node (lf 1204359) (lf 2031779) (lf 1204359) (lf 1204359)) (lf 3288719399) (lf 1695823) (lf 16712122584)) (node (node (lf 112711552966797) (lf 14227767363) (lf 112711552966797) (lf 112711552966797)) (lf 12617949362) (lf 136903762043093) (lf 3277079)) (node (node (lf 1269787) (lf 17046683755) (lf 1269787) (lf 1269787)) (lf 69823350956091) (lf 17114587343) (lf 3244363)) (node (lf 56628540153895) (lf 8412670172895966150788) (lf 68726792429613) (lf 3277179))) (node (node (node (lf 13221568645) (lf 11275165736) (lf 13221568645) (lf 13221568645)) (lf 8781505959783715618958) (lf 8781650092566125265038) (lf 2072701)) (node (node (lf 936845489248256140) (lf 116561655005256) (lf 936845489248256140) (lf 936845489248256140)) (lf 1107989974220062870) (lf 16711885001) (lf 3424553)) (node (lf 10537353356) (lf 17114325179) (lf 15504023779) (lf 3178845)) (node (lf 127005875298439) (lf 127007486173319) (lf 69826438094895) (lf 100065222246416))) (node (node (node (lf 11208351879) (lf 15772057652) (lf 11208351879) (lf 11208351879)) (lf 11879702673) (lf 123709085556881) (lf 1148555360443678910)) (node (node (lf 46732801187861) (lf 16644735060) (lf 46732801187861) (lf 46732801187861)) (lf 68723839311931) (lf 6510256157) (lf 3359031)) (node (lf 1335331) (lf 106115624304816) (lf 1892455) (lf 3391845)) (node (lf 792726454291169416) (lf 12101532530700077006856) (lf 130857723101360) (lf 116558702215196))) (node (node (node (lf 9731907717) (lf 138550679928886) (lf 9731907717) (lf 9731907717)) (lf 3691405331) (lf 14497259730) (lf 3514795)) (node (node (lf 12282159239) (lf 139653010145376) (lf 12282159239) (lf 12282159239)) (lf 139100906021045) (lf 12913288357932669026382) (lf 3522881)) (node (lf 88255274378863047984037892) (lf 55531042086981) (lf 57731273498665) (lf 3244397)) (node (lf 4094042157) (lf 1925327) (lf 1859763) (lf 1597603)))) (node (node (node (node (lf 1597587) (lf 17046986878) (lf 1597587) (lf 1597587)) (lf 7449468967) (lf 6375989319) (lf 8389615707)) (node (node (lf 11745239183) (lf 15033172035) (lf 11745239183) (lf 11745239183)) (lf 1499191) (lf 15101272279) (lf 3326235)) (node (node (lf 12550643867) (lf 139654889193596) (lf 12550643867) (lf 12550643867)) (lf 69823216705591) (lf 6510338081) (lf 3178833)) (node (lf 56628540137479) (lf 56630687899719) (lf 15906676941) (lf 3391869))) (node (node (node (lf 1105927) (lf 139649252048936) (lf 1105927) (lf 1105927)) (lf 35737416622097) (lf 53331750395977) (lf 139105000063164)) (node (node (lf 1543675923) (lf 126457259802696) (lf 1543675923) (lf 1543675923)) (lf 8254890043) (lf 8255168603) (lf 3162411)) (node (lf 10403111055) (lf 17114325167) (lf 57731139018789) (lf 3318163)) (node (lf 1384489) (lf 8486466157489704943750) (lf 16040911055) (lf 116557896908816))) (node (node (node (lf 7305658333200028598407) (lf 105565330604086) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12953460909) (lf 15101206673) (lf 9408965512754617893054)) (node (node (lf 1237015) (lf 125358687682646) (lf 1237015) (lf 1237015)) (lf 35738221977629) (lf 8389304397) (lf 3506487)) (node (lf 1351843) (lf 581699) (lf 61029808136231) (lf 3539301)) (node (lf 96768366002312) (lf 972888033719779464) (lf 1007715) (lf 126454307012636))) (node (node (node (lf 110512261111941) (lf 116561118134336) (lf 110512261111941) (lf 110512261111941)) (lf 12550856883) (lf 1761367) (lf 3457287)) (node (node (lf 14429642899) (lf 16644866148) (lf 14429642899) (lf 14429642899)) (lf 106115557073053) (lf 123710025162959) (lf 3342661)) (node (lf 125906229469349) (lf 117111747322053) (lf 1621353597059760168) (lf 3285391)) (node (lf 7315365933) (lf 5436448837) (lf 16712130791) (lf 14228414548)))) (node (node (node (node (lf 2483101701) (lf 11274838056) (lf 2483101701) (lf 2483101701)) (lf 11879702671) (lf 14966989007) (lf 8255135803)) (node (node (lf 13892968591) (lf 15435874371) (lf 13892968591) (lf 13892968591)) (lf 1396149973036711958) (lf 136904298930389) (lf 3309861)) (node (lf 14698111123) (lf 140200686117051) (lf 123709958062288) (lf 3490133)) (node (lf 100617059377319) (lf 56630687883271) (lf 15906480301) (lf 3359103))) (node (node (node (lf 2617434119) (lf 13087703092) (lf 2617434119) (lf 2617434119)) (lf 35737416572945) (lf 14027448521) (lf 2089087)) (node (node (lf 14161207443) (lf 138551887888456) (lf 14161207443) (lf 14161207443)) (lf 16845873339) (lf 6510305365) (lf 3309867)) (node (lf 122056126677134) (lf 1441187619047702576) (lf 13134568224772871192612) (lf 3440993)) (node (lf 26940786647049) (lf 40136939708425) (lf 140203773452495) (lf 16644177936))) (node (node (node (lf 40134926016521) (lf 116560447045686) (lf 40134926016521) (lf 40134926016521)) (lf 11879653521) (lf 14295916691) (lf 3227907)) (node (node (lf 1252047976952643590) (lf 138552827412566) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 68723839311901) (lf 1826911) (lf 3277117)) (node (lf 1351717) (lf 1728707) (lf 13208364209916567142438) (lf 3457383)) (node (lf 10994736881380318609442) (lf 745549) (lf 2056439) (lf 139648446742556))) (node (node (node (lf 13490266249) (lf 126456722931776) (lf 13490266249) (lf 13490266249)) (lf 29140480991253) (lf 188022327394326) (lf 3522833)) (node (node (lf 14429905047) (lf 15772467302) (lf 14429905047) (lf 14429905047)) (lf 139100905971885) (lf 15101321423) (lf 3375433)) (node (lf 125906229436549) (lf 117111478853765) (lf 876643) (lf 3359091)) (node (lf 15906250925) (lf 7315497029) (lf 17114783959) (lf 15033720928))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11ea310c5810c41 0x139423d4919872e 0x1794157491b873a 0xbf414a42a7854e) (w 0x9c4155417b82f6 0x24760ba8294855f 0x4b248fc6150c8d 0x7a2490c2010406)) (q (w 0x1d3a18fc31f064e 0x1e8439143278f32 0x1204491c6ff0e9f 0x24961cb85710796) (w 0x1b5c2ae85db0541 0x1cac336866f0ebe 0x15c40c784810e52 0x1e84367466d872e))) (q (q (w 0x1e5e3cc8796924f 0x77c18c81890539 0x198434e86bb02de 0x1432c865f0cb6) (w 0x17942f785629253 0x24b622e846e9257 0x24be32385d9053d 0x19ac33787a50dae)) (q (w 0x20ca335c7270e56 0x19403487bf047e 0x13fc27a83f29263 0x24d62f4846e9267) (w 0x188c31a49378c6a 0x3b42ff84869273 0x24f63d0879e9277 0x122a49fc1150259)))) (q (q (q (w 0xe94242c4850bc6 0xdfc238448b89ee 0x214c2ca884889ef 0x250e2ef86349283) (w 0x251618e832503d1 0x22ba4a3c6130c95 0x233a4a4c4a7095e 0x252e4a488bd094a)) (q (w 0x253625784ad1165 0x253447584ab1179 0x1a663cc8698929f 0x1c624a8c6230c71) (w 0x1b9a4a9c7230f42 0x1e3438649558f32 0x25663d0873a92af 0x257628d895b8f3e))) (q (q (w 0x17724afc95308d5 0x7a23bfc6750efe 0x17dc3044961866e 0x1d7c3be872892c7) (w 0x259e49386c492cb 0x25a630083350555 0x15124b5c7990e35 0x2564391496d8b2a)) (q (w 0x1d063a1874092b3 0x25c628d896f8dda 0x255436349738686 0x25d61d4848892ab) (w 0x18da4bbc66f0f4d 0xeac24249798c46 0x25f6189864692f7 0xf624bfc7a10dc9))))) (q (q (q (q (w 0x1a2c06e498188a6 0x260e49386e48d17 0x7a24c2c5e5051d 0x12bc428498784a2) (w 0x17d430549899082 0x26361bb84749317 0x149a4c7c6cf0539 0x99c141499188a6)) (q (w 0x17d42fc88e08507 0x26562fd860e9327 0x18da4cbc5950c79 0x1cdc38949998bd6) (w 0x266e0ef83e70d7e 0xa3a4cec5f90c19 0xb2431c499f84ea 0x77c33486c09343))) (q (q (w 0x268e2ed853c8d83 0x7a24d2c3010c71 0x143449d49a78c4e 0x1a363c3868c9277) (w 0x26a61eb840507b1 0x7a2348c6690d21 0x1e6436349ab83f2 0x203c4528018935b)) (q (w 0x26be2cd863c914b 0x26c638f87430d95 0x99c4d9c46b0512 0x126c25788dc936b) (w 0x22f424e88b0936f 0x1df438e49b7936e 0x14f423589b98ea6 0x26f6180828e9377)))) (q (q (q (w 0x7a24dfc19f054d 0x25fc3cf432d865a 0x1c7a4bfc3450f3f 0x17c4244471f8e86) (w 0x55c0ac81d49383 0x27162c5863c9387 0x7a24e3c4f112f5 0xc76192831d03fe)) (q (w 0x1d62192c4fb0909 0x272e3a689c98f42 0xab24e6c61b0c8d 0x15724e7c5e30be2) (w 0x189425e49d19396 0x1afe35f81de93a7 0x14924eac5f50c19 0x9c44de49d78a02))) (q (q (w 0x3bc0728018937b 0xd4a4ecc8ad10e2 0x260c1a049db85f6 0x1e6e3c4879a93bb) (w 0xa724efc07b0209 0x1b941a049e18626 0xc4c4ee829c93c7 0x1b1c3cc86ac93bb)) (q (w 0x1e2437446c78386 0x12e428849e58d5e 0x50c09e842313cf 0x27ae1be854893d3) (w 0x27b61bb844b07b5 0x16c41f389570ee9 0x19bc395847a92af 0x139c14e86d70cdf)))))) (q (q (q (q (q (w 0x1e2439349ef8626 0x27c623d87a50e4f 0x139c4f785d912fa 0x1c0e3c4870293df) (w 0x1cfe28d83cd0e7e 0x1b4a4f9c6230c99 0xa74369c7a50f12 0x1e1c32f49f58c8e)) (q (w 0x7a24fbc0050d76 0x1e2435749f985fe 0x27e617789f88d5f 0xa124fdc0290389) (w 0x175c29d49fd84ce 0x2806138829093ff 0x1c02501c4e708f5 0x12f2502c71b0f32))) (q (q (w 0x16842a244bd8232 0x28262d08546940f 0x7a2505c2670539 0x14f2506c2f10606) (w 0xb0419c4a0f82ce 0x199a508c143027e 0x9d406146678cd2 0xcac10081e88cd3)) (q (w 0x9c41578291051e 0x28563a1872a9427 0x59c0e14a178dae 0x286e13b81e89433) (w 0x14f250ec3131415 0xd3250fc1670ae6 0x25bc1a04a218636 0x28964aa83409447)))) (q (q (q (w 0x167c1f94a27850e 0xd742e985cd083a 0x174c0ff85ca9453 0x28b62e585a71457) (w 0xa82517c62b03d1 0x1d0c3834a31942e 0xf34359c6b30e0f 0x14142434a33838e)) (q (w 0xd4417b8944946b 0x197c0024a3786a6 0x19d44c7465f8cc2 0x116622c85ca8cc3) (w 0x17342e984070b4d 0x19d608b81408b4f 0x263e42083691091 0x217251cc6c10ef5))) (q (q (w 0xa3251dc86506d2 0x19cc35a4a3d84e2 0x1b6633986d88d6b 0x1b3251fc1a303d1) (w 0x27dc0ef46738ce6 0x1aee35d81de8d9b 0xf9a4fbc5db0539 0xb9c0f4470f8e1e)) (q (w 0xbf417681e89483 0x18a428384bc9487 0x291e2ca8546948b 0x11aa524c3270e01) (w 0xa3a525c7990e36 0x1df43824a4d8402 0x2816502846a8e0b 0x151a527c0850269))))) (q (q (q (q (w 0xd8c2354a518b46 0x29562fb860a94a7 0x1252bc5d90c8d 0x1ac232cc65b0cb2) (w 0x28c423f465b8efa 0x296606b84808d63 0xfca517c589145d 0x188c3274a5b8232)) (q (w 0x297e26787c894bb 0x8642d8830f1471 0x152251cc6430c8e 0x15cc0e24a618712) (w 0x4540984a6382ce 0x1a4e3c5869294cb 0x12044acc9590a35 0x29a612c80ae94cf))) (q (q (w 0x20da535c38908e9 0x17ca536c82709ce 0x30a537c45f04f2 0xcbc32b4a71822a) (w 0x29d63d086fe94e7 0x2aa53bc0eb0205 0x129c3074a7980de 0x29f6257860e94f7)) (q (w 0x1b3c53fc7a10d55 0x2a0624e86088d9f 0x4c2541c0790161 0x1641e64a858232) (w 0x28965128284950f 0xb0e16282c30be5 0xc1a162c08514f1 0x18ac5394a89857a)))) (q (q (q (w 0x2a2e11280a094e7 0x12bc546c07f0219 0x2a4611f8346951f 0xa9450bca1708fd) (w 0x29061798a40854b 0x2a0a549c2010611 0x12b43044a8384be 0xd144c182a2952b)) (q (w 0x5042138a5a952f 0x24ce1ae89330286 0x11d2359c6b30795 0x1e843a64a5b86c6) (w 0x2a6e07582aa9533 0xa2454ec5db0a75 0x15642eb864a953f 0xd341258a409543))) (q (q (w 0x12544ce4aa386a2 0x2a961268350892b 0x1e92553c0970161 0x25dc48f4aa98f12) (w 0x17dc297856692ef 0x18cc3cd87509557 0x1e6e53f87228ea3 0x2ab617a890d1481)) (q (w 0xba617482f703d1 0xd4a17bc25703d1 0x1e643ad4aaf84ae 0x14c02a82ac9563) (w 0x292652483ca9567 0x266a55ac2030269 0xf6a55bc5ab0b5a 0x12a43084ab988a6))))))) (q (q (q (q (q (q (w 0x2af649183ca9577 0x2afe086802d0521 0x176c3a187610ab9 0xc8417447438e56) (w 0x2882560c35106a6 0x95c12681e905d2 0x1d0c1524a219582 0xbcc55742a588fe)) (q (w 0x26e64dc85388e87 0x1d72557c58b0c6d 0x95c4a24aa99552 0x1d7a560c34d06a6) (w 0x2ac438d475f8efa 0xee44c7846a8e37 0x2b0e22185249563 0x43253fca7f0eb1))) (q (q (w 0xe442b54ac580ea 0x61c06b82ac958f 0x1d4e3be87529593 0xa4414782bb1525) (w 0x2b2e25686109527 0x29044a2821b06a1 0x9544a24acd85e6 0x8ba12ac34d06a6)) (q (w 0x2514125822f812e 0x9541798a41159a 0xbce2f5828e8497 0xc8417b4acd8c72) (w 0xbde1a683530636 0xb1a18dc1ab0551 0x45c0984acf822e 0x2b4e2ca863695a3)))) (q (q (q (w 0x11fc29e8a990e45 0x1c8e295839706d2 0x9cc4d5c21d1355 0x2a661a9828f052a) (w 0xa3256ac4df0285 0x16d43264ad78bde 0x2b6e2f7829095b3 0x1256ec4070a4d)) (q (w 0x180c2b346678cce 0x17c1e74adf8a5e 0x2b8e1cb82a495c3 0x2c2572c0970285) (w 0xccc1964ae7812a 0x2ba60f28308865b 0xaa2575c17f0521 0x88c1564aed844e))) (q (q (w 0x7a4577c271055e 0x156a578c5df0c4e 0x18141574af38a56 0x2936526829095eb) (w 0x1bba502ca050795 0xd0e1a186ef8de2 0xcc415382250285 0x2bde19682ae844b)) (q (w 0x4d257cc4570165 0x14ac2ae4afb8062 0x2bbc5094afd872e 0x2bbe11f87be9427) (w 0x1caa57bc60115ed 0x25141a8472b92ee 0x1d6453a83ca92ef 0x29d657e83690eb3))))) (q (q (q (q (w 0x2a923aec7890eb9 0xbe417581e90642 0x165c1bc85448643 0x2bfe26f85208f13) (w 0x2c0617c82eb03d1 0xf32581c52f0ac1 0x3ac0834b059246 0x2c2630a8644960f)) (q (w 0x195432885bd145d 0x2c3637783449617 0x2c3e13880eb12d1 0x16d453989611615) (w 0x179c2a549618bfa 0x7a419786509623 0x160c31b4b13945e 0xd341478a990bd6))) (q (q (w 0x177c32a4a9985ea 0xda447c46538ca6 0x80c0c14655917e 0x13c5454b158062) (w 0x2a2e0ab8b14809f 0xeda2e3c5850b8d 0xd741da43b786ba 0xece1ae83b2876b)) (q (w 0xe3a232c35f08c9 0xd6c1c5438f86b6 0xe361ad838c8717 0x6c2245c4930915) (w 0x5640da41b182b2 0x6ce0ac81b2836b 0x6020c1c1570305 0x55c0c2418182ae)))) (q (q (q (w 0x124e2fd860a830b 0x164a4d5c1571355 0x15ec2c845938af6 0x6660a981988b23) (w 0x66a0cec1530339 0xd541ba419b82a6 0xdce1aa837286eb 0xe821d1c3570745)) (q (w 0x15f42d943a186ae 0x16c62be85b08b67 0x5ba296c57f0a59 0x205c4ec416f82a2) (w 0x2a6e2fd8a9a93b3 0x28a257ec56d15f9 0x15f455b4a2983c6 0x5460a88928956f))) (q (q (w 0x12332c6650009 0x198c002465d8cba 0xae338802a800b 0x2f2022c6770089) (w 0x1a0c05e46638d02 0x2f634280bc8ce3 0x77a33bc6b703bd 0x1af40ef46818d72)) (q (w 0xae636d82b883bf 0xf9a341c70b07cd 0x1c441f346858e1a 0x1ae638983e68d6f) (w 0x14b21f3c71507cd 0x1d2c29646bd8e8e 0x14b63a4852c8db7 0x1772385c7810bb9)))))) (q (q (q (q (q (w 0x1e0c2ee470d8f0a 0x1c463c786208bbb 0x1882389c7930c41 0x1e8433146218f22) (w 0x19c63cc86708cc7 0x1c2a15cc7990571 0x1df433e470b8f32 0x1163be80448cfb)) (q (w 0xaa33fc6f10cfd 0x1bc405e402b8de2 0x1bc63c586f8817b 0x1a0a33bc78b0ced) (w 0x1e343b646838f16 0x19763c6865c8df3 0x1a12340c78d0d01 0x1e1c34446858f1a))) (q (q (w 0x1a963c386a48d13 0x1af237dc7870df5 0x1ddc37a46bd8f0e 0x163bb80048deb) (w 0x1ada0efc77703bd 0x1cdc33246b78eee 0x1ae639b86b88ccb 0x1a5a350c6e30d41)) (q (w 0x1b8c35446978dc6 0x19ee371867a8d53 0x62370c6e30dc1 0xd6c00c435f86be) (w 0xd761ae801886b7 0x621b0c3610031 0x227400c46e39042 0x1cde44680188e2b)))) (q (q (q (w 0x623a3c8910031 0x22a400c474990e6 0x1db645680188e97 0x623bbc8950031) (w 0x228400c477d90b6 0x1e0e44c80188f03 0x623c2c83f0031 0x5c1f940198f66)) (q (w 0x1e1e3f783f2802f 0xfca006c00d07e5 0x202c3c340138026 0xd860ae836087e7) (w 0x14b236dc1550db5 0x55435e452d82aa 0x1af63f086e282ab 0x1cda371c8010e29))) (q (q (w 0x1fdc3a347158fe6 0x1d1e3f587488e6f 0x1db23a4c8130e95 0x1fec3bb474b902e) (w 0x1dde3f3877c8edb 0x1e0a3bec8050f01 0x1f8c3c247818ffe 0x663d580188f07)) (q (w 0x2a7a391c56d0e45 0x59c2a0478582ce 0x59c4d182848f0f 0x9ac13486cc8f17) (w 0x1e36145828702ca 0x60a3c7c37d07b5 0x1e461488a4d005a 0x1e2e4d683270f15))))) (q (q (q (q (w 0x3400980171149 0xe041ed47939212 0x394452479988a6 0x18142b347a181de) (w 0xa7a3d9c1a70f57 0x166418447eb8db2 0xa54148854704e6 0x172a3f7c17715b6)) (q (w 0x18e2405c597089a 0xc2414748218412 0x18ae2f5862b149a 0x20fe0bb82750521) (w 0x15ec0f883ff1335 0x212a42dc53b0a7a 0x2302439c841072e 0xa42446c8fb06d2))) (q (q (w 0xd6a448c27102ea 0x225623a846f08be 0x11ca44cc66b08f9 0x2a2c09a489d86c6) (w 0x7fc4d348a1852a 0x1b32454c63d0c72 0x19420c5c18b0322 0x138c4e641918c46)) (q (w 0x2ee05d8110915b 0x2b3a088c18f15e5 0x118425e492984e6 0x30a4d1c6250a0a) (w 0x45413a846301ee 0x273625f83e6934f 0x1c2a54fc26f053d 0x189c31c45358a6a)))) (q (q (q (w 0x2c560c7855c959f 0x141628585050f25 0x3400980170e8d 0x2c660c682a0962f) (w 0x244400680130e95 0x21403880b28e97 0x19e0338ae680e3 0x1cec36c893d125d)) (q (w 0x18cc485492f8e8a 0xe32573c57b0b02 0x4d4239840b0066 0x2c7628584849637) (w 0x19e03880671149 0x1c607b80fd1149 0x2c7e10882130c89 0x2c8610882130c91))) (q (q (w 0x15ec341876b0b25 0x1b0a592c1f11647 0x1c5a121c2430cee 0xc5c14e47178d06) (w 0x2ca60f88592964f 0xa3a593c26d164d 0xcc41174b2b84e2 0x2cb619a8190845f)) (q (w 0x5642c2822713f1 0x2cc62ed855c965f 0x1572599c2110539 0x83c5794b358082) (w 0x106c2ac4b378426 0x2cd601f8b349673 0x14e259dc5b50ba5 0x10cc3874b3d8a56)))))))) (q (q (q (q (q (q (q (w 0xff42008540967f 0x181c07f82b09683 0xa4c2f586389687 0x2c962008b24968b) (w 0x2d1e2c0857d0c85 0x2d26187861d0c8d 0x15825a5c4010a71 0x162c31a4b4d8752)) (q (w 0x2d4601a835a969f 0x1b8a5a9c0250389 0x1b8e00680170026 0x2ab617a88131559) (w 0x2d425aac30b0c8d 0x220c58b4b5182ae 0x2c5e2f282929107 0x2d5e2bd857f0a71))) (q (q (w 0x27ca5acc61d0c89 0x16744bc4b5b8b76 0x111c0574b5d85fe 0x1dc42c84b5f8132) (w 0x1dec2d84b618d72 0x8cc11c86be96c7 0x16e40d5856296cb 0x1b9449e864696cf)) (q (w 0xd144f281c696d3 0x2dae2f3865693cb 0x266a5b4cb690681 0x1e7c3244b499692) (w 0x189c31d4b6d868a 0x2dc6312879296df 0x15bc08884190ab9 0x190a5b9c18f0a56)))) (q (q (q (w 0x89c0f44b758b52 0x179c31385670ac2 0x89e31e86390b3a 0x1e4a5bbc3a907b1) (w 0x18da5bcc43f0896 0x2dee0f489f90b3a 0x15825bec00d0719 0x1d8a5bfc64d0bce)) (q (w 0xcdc5854b818db2 0x13a427186b89707 0x187413689f489c7 0x198633086aa970b) (w 0x1d2e48880170e95 0x123e22d848f08dd 0x195a5c3c7a90c91 0x8ac5204b89884a))) (q (q (w 0x92e12a824b1546 0x95e12b824d03d1 0x29060ad81570519 0x21ba551c5f90c15) (w 0x249c14f4b8b899a 0xea42424b8d8dca 0x26a41c783d6971f 0x35c497851a9723)) (q (w 0x2abe1648aae9727 0xd7a24cc4991339 0x1854321499d88c6 0x2e5e2dd8a2c972b) (w 0x24e25ccc0890269 0x25c0574b9b8b36 0xcdc32740af849e 0xcc418d4b9d8b7a))))) (q (q (q (q (w 0x2e7e521828e8637 0xe3259cc3951671 0x65414e4ba18812 0x10442ac4ba38622) (w 0x1dd42d94ba5882a 0x2e9e16c86328b67 0x50409f82290141 0x29725d4c3ed09ea)) (q (w 0x12b44ca4bab8c02 0x2ebe2ca8634975b 0xeca17bc32105ed 0x165c2a64321883a) (w 0x2ece25689d49763 0x18f25dac58b0a71 0x1bc0864bb78b3a 0xd3418e86369773))) (q (q (w 0xd7a18eca3705f6 0x108c1da4bbb80d6 0x17e42318489090e 0x2efe074810a977b) (w 0x2f0608380490219 0xdca5e1cadb0a91 0x60a379c6590de6 0x2ca5e2c291149a)) (q (w 0x168c31d4bc7810e 0x2f2e22e84729793 0x2f362cc817d0a8d 0x20b25e7c74f08f9) (w 0x14bc2a34bd194aa 0x2f562f5865097a7 0x15125ebc06f0205 0x8ac5764bd98a5e)))) (q (q (q (w 0x2f6e4e48afc95db 0x15625eec187054d 0x182a5efc48112ca 0x28ba5f0c5951286) (w 0xcb4329865115da 0x2f8e1b489ba95db 0xf325f2c52b0ada 0x2aa43224be78dfe)) (q (w 0x26e64dc846a97d3 0x149209cc139025d 0x99c1434beb88a6 0x2fbe039810c97db) (w 0x19aa5f8c4310a45 0xa1a335c4e70626 0x16f432949b19362 0x194c116814297e7))) (q (q (w 0x2fd63a78a02845b 0x11d25fbc4a108dd 0x115c2914bf986fe 0x1e6603a879897f7) (w 0x50a5fec3a70ac1 0x17f456c4bff813e 0x116c248893a95b3 0x2d363018b4c9277)) (q (w 0x18f2600c0cf050d 0x9744ed4c0385f6 0x301e03f8108980b 0x2c524bac60312e9) (w 0x11c2604c35906ae 0x13fc5ff4c0b86fa 0x16ec287865297ff 0x1fae3f5872c981b)))))) (q (q (q (q (q (w 0x182a607c6231739 0x19cc3ab4c118bca 0x305625681069827 0x305e3bf86c5050d) (w 0x75a60cc0790205 0x15c46044c1b84be 0x2e365c683409813 0x25f260ec23f0689)) (q (w 0x1c141e54c1f8c2a 0x308e56588a29843 0xa22612c2670e15 0x26bc1c54c278ce6) (w 0x28241c585489853 0x30ae22685269413 0x30b63b186d913c1 0x1842617c18f13dd))) (q (q (w 0x97c2e94c31895e 0x10c421d85a90f62 0xd541ab83c70ab2 0x139c60f47b186b2) (w 0x116c248846e9867 0xe3c21f83da986b 0x2b7656e863c887f 0xf5261bc0e90205)) (q (w 0x6d21eac44906f2 0x30e60ec81d50492 0x122e24589c70025 0x2dba4e3c45f08dd) (w 0x8742e84c3b8b2a 0xeac1ea848a987b 0x302a1d5c06b01e2 0x16408243d588be)))) (q (q (q (w 0x26c4235448b81ae 0x30fe189829e9363 0x2e1a620c7030dd1 0x118c4ba4b878db2) (w 0x25764ae86489887 0x226a622c07f0f21 0x207c3d8856d17c2 0x1d7c2668c09114e)) (q (w 0x227c50187290e0a 0x182c2fa85f71156 0x12742538893111e 0x225c42c83570c22) (w 0x1ec6618888b1846 0x216622880890165 0x228a445c301132d 0x5241a047b18f62))) (q (q (w 0x226e03581049127 0x2fc244fc4611469 0x188c5d748ab89be 0xcd45ea8968946b) (w 0x2f5624987b092d3 0x2d3c29c4bf19146 0x308e13f870a9813 0x29ea623c1a70559)) (q (w 0x9941434c498bf6 0x18045964c4b8556 0x301e2558c06965b 0x2d6a622cc450211) (w 0x16642a34b5b89fa 0x313e0bb8a00989b 0x2e5a628c2d90681 0x24a25cbc3e90886))))) (q (q (q (q (w 0x28bc5218929865e 0x314e12c824f03d2 0x121424383b11339 0x22409744878c06) (w 0xc3405b86cc933b 0x315614e8ba30542 0x27d2540c6071501 0xc4c30a89dd0a2e)) (q (w 0x5dc139828c98af 0x316e1ce8a0298b3 0x17324c3c245130d 0x18f450685b90492) (w 0x68c12481d698bb 0x31862fb8a7c98bf 0xf2a631c5fd0ac1 0x319657e83970376))) (q (q (w 0x319e20084b307cd 0x602634c49f0c11 0x15141008c6b806a 0x86c0ea4c6d8a8e) (w 0x28345b74c6f83b2 0x3443334b6f83d2 0x117c3344c718192 0x486160812098e7)) (q (w 0x7a2160c32d1755 0x18d41048bab8576 0x3ac1534c758c72 0x486090813e98ef) (w 0x40c083807b0961 0x200c1cb89ee98f3 0x54c2fa85f7102a 0x54c25687fc82a7)))) (q (q (q (w 0x200e372833e82a7 0xe5c57e89650901 0x27be1c88480902b 0xa9a63dc3690a79) (w 0x181418d4c7d8662 0x2b7e1d48ade8637 0x1fc263fc59517a5 0x1784523415382a6)) (q (w 0x28c6518847c8fe3 0x32062da85fd14b9 0xa42369c6d30c89 0x321653d8c838bca) (w 0x321e30a84e70c85 0x322607780690205 0x2034645c4a70c21 0x323e25389d4991b))) (q (q (w 0x1fd2648c5f714f5 0x1ff2646c4cd191a 0x32364068c8d1596 0x2a32649c4ab1321) (w 0x1fc2584a8d8956 0xe3a64ac1070206 0x4d4019840b15a6 0xc743e1438f88ce)) (q (w 0x177c25687fd099e 0x201c0a7860b0c22 0x53e6468811101a 0x182c30884af02a5) (w 0x53e0a787e9101a 0x20340a784930fc9 0x53c64587f4829f 0x54e1648284829f))))))) (q (q (q (q (q (q (w 0x2a9a18ec5e908e5 0x107c29347c3848e 0x1fa630d870a8fcb 0x280a0a7c14f1019) (w 0x12743fc47f58822 0x1fe42fc8609029e 0x39c621414f829e 0x175421085c68ff3)) (q (w 0x1640e244218b9a 0x1ff601a838a8b8f 0x201e2cd844d0ba9 0x2b4a408c23113b5) (w 0x115c2924c4385f6 0x53e0a7880c991b 0x552296c3590a59 0xd6436d415586b2))) (q (q (w 0xf5625283d486b3 0x1fe236dc5fd0c15 0x12ac3cc47f98936 0x20362bd8c668f33) (w 0x2ef2315c6230c55 0x126c1d54bbd801e 0x2e5e1f78b968757 0x15a2576c60115d9)) (q (w 0x4422b2c5650bc2 0x1f43df41118ade 0x31c44e6407d9066 0xf2c21b843300b6) (w 0xf9a2b4c14f078e 0x283a4e6c4bf0996 0xbcc4d24a0f8a56 0x308c23542f38602)))) (q (q (q (w 0x2dc59a86cc98cf 0xa2414282110566 0x19cc50582a10386 0x63c13386d90d6a) (w 0x7bc14246cd829e 0x1ad433986cd0386 0x70a366c18f04ce 0x15bc59b82190cc2)) (q (w 0x1992330c111031e 0xa840138b35016e 0xc9c49382890a7a 0x99c35686ab135a) (w 0x59c29582970f62 0x9e0a7818f0ade 0x19cc366801d0511 0x1b3614b87b104ce))) (q (q (w 0xffc59486170e19 0x1d5c29e853b10b6 0x9c0e281c30d9a 0x1ec435f86770ed6) (w 0x63c2b78b73052e 0x59c13386610a56 0x9e0a781110afa 0x1c3230fc61f0e19)) (q (w 0x187c1ff8b230c32 0x14f429d81f1004e 0xa5c3d886cd0eae 0x70c088857d16e6) (w 0x14ac0c7856f038a 0x187e0a786f28223 0x19862f287910219 0x1b3618089850c15))))) (q (q (q (q (w 0x165456985e70a8d 0x1c6e38d8afc8de7 0x18f242dcc650a79 0x133c43b4b298812) (w 0x184425684a710f6 0x27323e5c6cd0f96 0x2cde0a7846b18e2 0x15624fbc9f70ab5)) (q (w 0x325e2958b73872e 0x18f2371c8f50dc5 0x2c2a64cc59d05fe 0x27cc2de820918ea) (w 0x18d42cd86e309e6 0x200447a8b5b12a2 0x1cd427746e38c46 0xe5c23f47358d0a))) (q (q (w 0x2bf45c082a096b7 0x36413782a09937 0x196434380d284df 0x35c40a40d3829e) (w 0x3276250810c902b 0x1e0232bc5c10cad 0x315a64fc0e901c6 0x148262bc26705b2)) (q (w 0x36c06947e58fca 0x11342914ca181b2 0x8a41038baa9947 0x50409f812f0262) (w 0xa7401f80de9757 0x1342424ca5853e 0x11140064ca78092 0xfe428d4445889e)))) (q (q (q (w 0x28e60a78a38889f 0x1e3255bc14f156d 0x53c0c5478d829e 0x19660a786588317) (w 0x1972002c14f0009 0x53c333465d829e 0x197e0a7865e8ccf 0x1afa332c14f0cc9)) (q (w 0x53c36046bf829e 0x1aee0a786ba8d83 0x1a0233bc14f0ced 0x53c0ef4681829e) (w 0x2d260a78b4883bf 0x2d924cdc14f1335 0x53c1214b65829e 0x31560a78c548487))) (q (q (w 0x23720a7c14f18e1 0x75a638c4a70922 0x230a654c069034a 0x1a9c0cd4cab893a) (w 0x199435f4cad8cca 0x19943538198995f 0x32aa0ccc0b7166a 0x10ec3e046a798e2)) (q (w 0x53c1f34cab917e 0x67c0f44cb188d6 0x177c2f58627055a 0x32d632c86789967) (w 0x1a7e0b786650d3d 0x24125f1c52b17c5 0x1e0265bc5f50bee 0x23a400b800d0026)))))) (q (q (q (q (q (w 0x166c22585ca9973 0x32f633383e69977 0xd041a3830d16c9 0x10cc1c983c6997f) (w 0xc643698a0a9983 0xa22369c1950b5a 0xb40e84cc382ce 0x125c2934cc583ae)) (q (w 0x82c1048134998f 0x15940ac8a3e9993 0x332e5248538947f 0x329e0788ca70209) (w 0xa1414380250d3d 0x8240ff834e8d3f 0x333e1408540999b 0x159a345c65d0d15))) (q (q (w 0xec630181a90762 0x1c3a668c0b701a5 0x16c2669c4e509c2 0x67c50d42138426) (w 0x286e2fd82a70556 0x32f2600c2d71801 0x18146234cd586ca 0xdfc2528474988f)) (q (w 0x2b1e0c38ac699af 0x33662c185890c6d 0xfac2a287fd0a8d 0xeca3fec5870b06) (w 0x59c0e4404d809a 0x158c02a856099b7 0x1c3c37d83a099bb 0x337e19489108df7)))) (q (q (q (w 0xab2670ca551211 0x12744844ce381e6 0x139c3958a0299cb 0x22ec65c839719be) (w 0xfac48484af095a 0x243418583f107de 0x339446d834919b2 0x24243088ce111fe)) (q (w 0x1cae0c78a0a8693 0x22ee06c80db1979 0xfac2c2826108b1 0x1ff2130c58307de) (w 0x18441e98261093e 0x160c2c285450b96 0x98647a89090b0e 0xd2448485f50c9d))) (q (q (w 0x9a1a4c5890b0a 0x1cac142831703ee 0x272449389ad04ce 0x1ab4193853b0d56) (w 0x9e2b7852b02ce 0x33621e9c9651231 0x161e0f3890d155a 0x129c65c84cd1199)) (q (w 0xfac2c38611095a 0xfc648483f107de 0x70a2c3c4931211 0x21ac0c787fd804e) (w 0xfc442781670b0e 0x20c4130856f0462 0x98612e83491222 0x9861308a5511fd))))) (q (q (q (q (w 0x29621a4c6c116c5 0x18142b582b10722 0x986130890887e3 0x161e2c185890c69) (w 0x16262a38c6b0a89 0x172a418c0d908f9 0x1202427c8e908ae 0x2f12435c4e70cd6)) (q (w 0x136438748db84e2 0x23a632f80d3098e 0x23d649e8a570539 0x12ac47fc0eb0215) (w 0x14c1db491180fe 0xede188899a80a7 0x116252cc4ad1211 0xfac2c284af04be))) (q (q (w 0x1b021f5c58307de 0x24221f7c2cb05aa 0x24621f5ca5907d6 0x255419f44598e9e) (w 0x161e2c3890c94b3 0x65c2d5814f1019 0x19144be82870c66 0x24f44d687971416)) (q (w 0xcfc37286e7124e 0xb6430a831304ce 0x24241f58610901b 0x63c0b387fc87d7) (w 0x13342c347fd8ade 0x213c30884a7119a 0xfac13185830b0a 0x78e0f3826103c6)))) (q (q (q (w 0x24220f3c369141d 0x32d403141e383c6 0xe7c06d847e84c3 0xfae0718c1884c7) (w 0x27242c3cb310539 0x324345484f8db2 0x24261408346919b 0x243650c8a7f15e5)) (q (w 0x78c2c185850b99 0x160e2608ab683c7 0x16163d287271231 0xcfa556c4e7190e) (w 0x259c1424b318592 0x2d8e0b3828492cf 0x11aa5e2c79f067d 0x13ac23d4c6b86d2))) (q (q (w 0x19dc3b54c87872e 0x32e63328b64996b 0x33660b182390391 0x29c221ec7170879) (w 0x117c38bc27901ea 0x5a41b8853c99bf 0x2d661878b5899c3 0x339635d818d0cbd)) (q (w 0x186630c82d30c65 0x1a8a673c367078d 0x11d2340c19b0d02 0x1fc4c0402f805e) (w 0x33a62eb855a9303 0x197a675c0730205 0xc3435d4ced81b6 0xcfc0dc8a0a99df))))))))) (q (q (q (q (q (q (q (q (w 0x3294002868e8373 0x61c0af81ce800b 0x197c3b785928d1f 0x9e45384ca58a72) (w 0x33ce234856899e3 0x197a60ec14b1839 0x58c35f4cf581a2 0x33e62808b2c99ef)) (q (w 0x2d2a093c127067d 0x1cc426e4b4b86de 0xf8c26e4cfb8d6e 0x33f62808bfa87c7) (w 0x67267fc58f0c65 0x34060e281c9041e 0x1912681c0430389 0xefc30f4d058626))) (q (q (w 0x85419f43bf8042 0xb940ef86de9a0f 0x1b7e2ab864883bf 0x342614581f70b25) (w 0xf9a1f2c3e509b9 0x342e27584ed09ae 0x343616a816b0515 0x297267fc2dd19fd)) (q (w 0x343e2fe85c1066e 0x3446387868d01b9 0xe5c0c789fb0c3d 0xe4c65e43bf877e) (w 0xadc3bf49fb86d6 0x2bc60f18af09a27 0x33426384d91979 0x2d4e00e8b529a2b)))) (q (q (q (w 0x345e2c0857f0efd 0xa2a11ac2350d75 0x233268cc16105aa 0xf9a466cbf101a2) (w 0x192432384190c36 0x34760f881c89a37 0x1e1268fcbf10d15 0xd32684c1671a12)) (q (w 0x5840a843238646 0x15a690c16704ce 0x7bc0e14057812a 0x7be189829b05ca) (w 0x348e2da852f18c5 0x1a0c37a839306e5 0xff426e872f0e62 0xf861f083e486e7))) (q (q (w 0xf963e482fb10ad 0x1bd626b84c50e1d 0x71211ac23b0469 0x1aec11a820f04c2) (w 0xf8a11dcbf10cbe 0x8ec0e143e387ba 0x347a11dcbf10316 0x1aa40ce4731816e)) (q (w 0x347e1c9839707ce 0x349623583fd0c3d 0xade25a82b70e25 0x27ea25ac2fb0699) (w 0x2faa389c3650732 0x18943a549fb8956 0x2fae01e8d028e97 0x11fc01f80390389))))) (q (q (q (q (w 0xb841454beb97d6 0x36432c4d0382c2 0x13741b9872f08fe 0x19042af472f87fa) (w 0x1372320c18f0e56 0x164226ecb410966 0x16d42b14b4187fe 0xf2a693c5fd0a5e)) (q (w 0x157a694c39900b6 0x179c2a2455f831e 0x31e0638d149a57 0x17062fe85c113e5) (w 0xc7a54fc0d9153d 0x78c0f4431f83c6 0x25160f1894483d3 0x28da509c1e31425))) (q (q (w 0x78c2d34a3783c6 0x28360f18a0c8b4f 0xba2521c1e31485 0x78c49942e983c6) (w 0x28b60f18a2c9267 0x2582560c1e31581 0x78c4d5496183c6 0xcb60f1832c9357)) (q (w 0x25da12ac1e304a9 0x78c580497783c6 0x27e60f189f89603 0x2bda589c1e31625) (w 0x78c0064af783c6 0x22a60f188a8801b 0x5a009c1e30025 0x78c113401783c6)))) (q (q (q (w 0x2dee0f18b7a844f 0x2e7a5bec1e316f9 0x78c1254b9f83c6 0x95e0f182568497) (w 0x288217bc1e305ed 0x78c5764a2183c6 0xeae0f183aa95db 0xb0263ac1e318e9)) (q (w 0x78c4c342c183c6 0x31760f18c5c930f 0x2dba629c1e318a5 0x78c2224b6f83c6) (w 0x2eae0f18baa888b 0x28fa50dc1e31435 0x78c6594a3f83c6 0x6f4593823483c7))) (q (q (w 0x6f65f8865f04c2 0x1d2211ac26d1a25 0x2f740e2426181c6 0x2f7618886be964f) (w 0x32ce00680170eed 0x6ac12785b9045d 0x9c43c88a769a27 0x33de3328cf68f23)) (q (w 0x3400b80130ef9 0x105c20983c69a2b 0x9743a189768827 0x254e4a98b5a9a5b) (w 0x2f0a697c07f1571 0x94418f4bc382ee 0x3132698c34d06a6 0x3ac4b44c4d82e6)))))) (q (q (q (q (q (w 0x2ce439a49698c02 0x76225bc5d7096e 0x13ba699c38b00e6 0x1af21efc3dd07be) (w 0xd4269ac00d002e 0xbe4175831f130e 0x2e74589431f9a62 0x2fce19b8bf29a63)) (q (w 0x17941478d3793f2 0x34c63118b5d1a62 0x7a269cc52b0a75 0x4840a14d3b866e) (w 0xcfa090c0e9013a 0x7b6142869f03da 0x34f616582d50d7d 0x27e24c0c4ab1301))) (q (q (w 0xe6423f4d3f8b7a 0x56c0ab82909a83 0x34be2558d2e9a87 0x8b26a2c52b0a79) (w 0x34dc569422d866e 0x2a1e2188a869a6f 0x195e2fe83370cad 0x351e00a800b0eed)) (q (w 0x4540f4808b0eed 0x351c09a8131022e 0x350606d8d409a8f 0x2a26a4ca0d0c79) (w 0x4d409b8a0d048e 0x2a209bc085025e 0xe444c040a9812e 0x352e50689509303)))) (q (q (q (w 0x180431186510666 0x92412981e88667 0x351a0e9c1d31a9b 0x7a26a3c7e7141a) (w 0x4d40988087022e 0x53c2354d4f941a 0x1cd427783fd0e72 0x5dc51e44ef8966)) (q (w 0xcc419581e89aa3 0x175411089f89aa7 0x166c2258cbb0c6e 0x355608a8baa8443) (w 0x350c6abc5011a61 0x356e1b18d2e9ab3 0x357616a816b0509 0x352a6afc22d1a95))) (q (q (w 0x14046af45c18b82 0x34d60098d349abf 0x1f7a659c0131965 0x17bc3d94d61899e) (w 0x9c462347b3988e 0x26064c0847a9ac7 0x2b465068ad103d1 0x9bc54f82150335)) (q (w 0x35962dc8a3e842b 0x26fe4fc8d53137d 0x355261bc069186d 0x9444a24d5581c6) (w 0x25da6b3c34d06a6 0x359c17c82eb130e 0x359e10b819a930f 0x33526b4c4ab1135))))) (q (q (q (q (w 0x3ec3c04cd586d6 0x2cac52689bf01ea 0x3d613887ff1122 0x31da448c0151aa9) (w 0x8642d849bf9aa6 0xc9c2958b4a8433 0x7d60fa828498ef 0x35ae3228213067d)) (q (w 0x7a26b6c4430a45 0xcfa33acd530cea 0x97451b4b1f963e 0x34432f86f49adf) (w 0x11ea6b8c46b0192 0x35d61cb8d73957a 0x35de5058d670c91 0x359e5058d670c95))) (q (q (w 0x2caa1a7c257069d 0x41c25688511486 0x1f6a6bcc0eb044a 0x35f62568d7b89b6) (w 0x28043f14d7f960e 0x35e46bf4d8182ae 0x3ac5094d799b02 0x23ac42385fb1aff)) (q (w 0x2bf26bccd811af2 0x21426c1cb5b12ca 0x137c6bc4d858926 0x3d44764d7989ce) (w 0x8944fc40f5908e 0x9c414789130f42 0xa446a981751536 0x21426c3c271149a)))) (q (q (q (w 0x3d46c08d87175a 0x3d626f84e71af2 0x2d6a6bcc98b10a9 0x2c3c48a496592ca) (w 0xa5c4ec8a129b0f 0x2804526817515da 0x137c1388d870bf6 0x27644b4885493b3)) (q (w 0x3d66c084df01ea 0xda46ba80590205 0x358c4808c07117a 0x325462788f701d6) (w 0x3d423b846701d6 0x2bda07acd850926 0x27e454949d98f42 0x1c6c5584a93851e))) (q (q (w 0x360c4804ab19092 0x9240e781870346 0x5d448e80731486 0x203c07180e9114a) (w 0x2292576c8bd01ae 0x1f6a57bc0e301d2 0x23ac54684db15da 0x16e42b14aed899a)) (q (w 0xe5c524853c989f 0x72c62789010a56 0xa3c1488a4302be 0x45406185e30bda) (w 0x16403988a504ea 0xda44078c370206 0x119c64a8a8d117a 0x29266bd8aed08ee))))))) (q (q (q (q (q (q (w 0x2bb6442880f1a59 0x24a2696c0590795 0x1482494c1e9145e 0x6840eb4d638a02) (w 0x2b1457b4d818492 0x2b1645e8513129e 0x25c3c989f9135d 0x115c54184ff09ea)) (q (w 0x301a6c2c80f17f6 0x1e4a562c8bd158a 0xdbc67d4d8789fe 0x1c8c3478d8299f7) (w 0x1a3e1248c5f1202 0x16e451f83210ba5 0xa440af87231202 0x1cc03488a504ea))) (q (q (w 0x27e417782490d1e 0xc8645e880f08ee 0x1e4c347c4ff1ad9 0x18e431e86250b36) (w 0xc866498c990642 0x2ea251fc91311d6 0x201c3c94ba9823e 0x1cc03488a51752)) (q (w 0x203c4fc82490206 0x166c3c948079226 0x201c31c863d0c4a 0x201e6c289130d1e) (w 0x23ac4898a3f01ae 0x201e4038912947f 0xc0464a891d15ed 0x361626787da98bf)))) (q (q (q (w 0x119c23b851318be 0x3626283879298bf 0x119c23b85131929 0x19ac23e4d8b81ae) (w 0x317c51f466b89ce 0x34ca51fca491226 0x290c2a384090492 0x2a3414a8adb1786)) (q (w 0x203c23387ef02ee 0x23ac47b833b0c5e 0x40c03988a48fdf 0x35c64a4a49986e) (w 0x28fc26687ee9787 0x2b6c52347ef95da 0x244c47b8aed82ee 0x34ce180829498bf))) (q (q (w 0x317a528ca5103d1 0x29423f7ca3f0fde 0x86c4fc8c5915ae 0x1fc51fc1d503b2) (w 0x38c3bb4a5182ee 0x31664a2834c95af 0x218a62fcacb0fdd 0x317c07a886f099a)) (q (w 0x1e040398c6e9b1b 0xa5452184cd186e 0x363e14882751a86 0x35d26c8c4cd1165) (w 0x313c4728d5509be 0x1640e585e30bda 0x267c08186691486 0x30dc3c080e3022a))))) (q (q (q (q (w 0x3644266836902ea 0x363e6a18c5f1b1e 0x23ba608cc110521 0x32dc3054d919316) (w 0x36564c588c09b27 0x13346cbc4db0fa5 0xf9c13186669b33 0x363c6cc4d9b9236)) (q (w 0x1a43a44d8f98be 0x290c13a8c6f00e6 0x31be40982950522 0x2f8c6ba801d1941) (w 0x29544814d998e46 0x31bc0af8d991b3b 0x195445f87b109ce 0x31be09188ed0a62))) (q (q (w 0x245a6ccc0251941 0x31be6378d9f9316 0x1f726cec9191b39 0x363c4768c6f099e) (w 0x1fbc07a8c5f1b1a 0x31be0bb8c1098bf 0x1fbc56584cd11c6 0x290c14a4d8d98be)) (q (w 0x363463788f89b1f 0x334a62fc7ef18be 0xfa421f4d8d8cbe 0x36866418a7c887f) (w 0x317e3f78c3118bd 0xf2c209801d11d1 0x1d543a7870708f6 0x14f406c80db0e9a)))) (q (q (q (w 0x14ac1cb8be30e46 0x182c3f7441386d2 0x27240cc8afc91d3 0x1c8c29e80cd0e9a) (w 0x219c3e4852b17c6 0x2392066c3690f62 0x104c3eb8acb099e 0x3d43d881b7019a)) (q (w 0xc043f785f702be 0x317c4c289f9041a 0x253430840cd82ae 0x3343e684cf0333) (w 0x304447489850602 0x238a066c7ef18be 0xc043ea8acb099e 0x1fbc066860b130a))) (q (q (w 0x270c51f40cd98be 0xd8450448e982ee 0x20fc474807300d2 0x317c23380cd02ee) (w 0x752066c7ef1862 0x1b4414f4361830e 0xe7c0cb82a48fdf 0x23a610681e8907f)) (q (w 0xa54139817103d1 0x1d3c6cd494d851e 0x282652a88e49387 0x214451fcacb108d) (w 0x2af45ad4c11899a 0x21ce420884b10e6 0x1c8c6c1815f06c1 0x317e52a884a86c3)))))) (q (q (q (q (q (w 0x30460668c1110a5 0x57c0c3805903a9 0x263c3918d8310e6 0x21ce42588411092) (w 0x366e0668acb10a1 0x3344288a5510e5 0x1c1466089cc90e7 0x7c3948da38cce)) (q (w 0x369620989191aea 0x21cc06c80db18be 0x3d441c87b109ce 0x21246cd884710a2) (w 0x35e4066898f1082 0x214461880cd10a2 0x2f8442840f5819a 0x3360668c1101ea))) (q (q (w 0x1e4a07ac1190f25 0x15944804873948a 0x35e6010846a9823 0x2af66a083991579) (w 0x366e4f9822b18e9 0x2832589cb831625 0x1e9c5504b83981e 0x11ec3948a150ebe)) (q (w 0x2a861ce84ed0b56 0x124c6d3cacb10c5 0x36ae56c89009b53 0x15362cb83790a99) (w 0x36226d6c4df15b1 0x34b41b04d898a1e 0x1c141cb88f90caa 0xd8645f8b5b0e52)))) (q (q (q (w 0x251232aca870ba5 0x2a1e31b834d0b46 0x1c8c392896b18cd 0x319e295836916b6) (w 0x1c2c235827f0a79 0x229213fc96b064e 0x94c13c8ca9198a 0x203c07589bf188e)) (q (w 0x35046b849bf834e 0x1b5c276896b142a 0xc4c14f88990da2 0x5b44da4ca984ce) (w 0xf9c32f814f1b5f 0x36c626284d70dea 0x13b41c989f1183d 0x36406d8db11b67))) (q (q (w 0xc5458f4db186d2 0x2fbc57b810a963f 0x9826dac94f00fe 0x16a42b2426181d2) (w 0x13b41ce8bde9b6f 0x203c6aa8a4897bf 0x1c3c5ad81549493 0x13b4275870b142a)) (q (w 0x226436886d706ca 0x1854133829f1952 0x19cc0f64ca98626 0x131466a4db98dde) (w 0x36cc6dc87211ae2 0xc4c65480db01b2 0x53a654c26705b2 0x1ae4143852d04c6))))) (q (q (q (q (w 0x342c38584d7142a 0x1b5c27684eb135a 0xc4c14f88990da2 0x98e13382d90c2a) (w 0x11ea296cd531435 0x3a456b4a1b95aa 0xa14299863295ab 0x2b5e4d687970e16)) (q (w 0x75c03f8db11165 0x278414f8231030e 0x2b5c37386d1067e 0x23bc13386150626) (w 0x2fc416c886311c6 0x2bce5f48af29a17 0x1641c9814b0e7d 0x40c4e68cab0f82))) (q (q (w 0x229c066814f1832 0x346c5014be98772 0x1e9c3a786671833 0x26d438f871902da) (w 0x229c2658be908d6 0x36406b831309ce 0xda4066866b01b6 0x2af401d86b09ae3)) (q (w 0x248c23e4dbb8732 0x197c4e68cd31982 0x132c06480d1029e 0x330418683b69247) (w 0x5ac36c8705053e 0x11ac4da87210e3a 0x36ec26584bf1246 0x2fa21dbc26706d2)))) (q (q (q (w 0x229c06680d11b1a 0x5b46d149238996 0x248c23589b50e3a 0x229c1db80d901b6) (w 0x248e1b480cd10de 0x2fa61b4895f1231 0x1ea26d1c21b0369 0xb5455b4dbd9b72)) (q (w 0x2e8c36089cc9b7f 0x36e436c82d50596 0x2a8406c80db0e5a 0x6dc189886b1406) (w 0x21ae1cb80cd04ce 0x16426e0c2791149 0x33242ea4cb5996a 0x7346a98d550a3a))) (q (q (w 0x30c2f189cf0556 0x229413c8115020e 0x33ac407810300d2 0x3ac26d87db11d6) (w 0x2b5c36841cd9226 0x185416c8263053e 0x32a2131c31304ce 0x98c5628ad79b62)) (q (w 0x228c0db81cd10da 0x73647580cd1226 0xda463386310a71 0x2d6c39283270a56) (w 0x14e6280896884c7 0x23ac44281cd122a 0x179c1d9856092d3 0x17f456c85b5172e)))))))) (q (q (q (q (q (q (q (w 0x11dc29882631202 0x25826d8c3b91226 0x5e461c81d904a6 0x3a40398db111ee) (w 0x35c407850115ee 0x73448a88eb019a 0x264445e4c39910a 0x25a461c8991929e)) (q (w 0x110c3c9496991d6 0x2eac29181191873 0x29226d8cca3101e 0x73448a88eb0a02) (w 0x244c44284db0fb6 0x133448941cd92d2 0x11343c941cd839a 0x14843f284f512d3))) (q (q (w 0x24026e2c5271b87 0x11ec1c883970f66 0x36d66da88bc8f67 0x203c26d8a370fb5) (w 0x7360e6891304ba 0x2b2c0e64dc78926 0x372e08c812e9b93 0xf7c13f89c9096d)) (q (w 0xf2c6ba87010dfe 0x53c081873900b2 0x35c56b80db1362 0x98c1cb82670a56) (w 0x22cc43188e506d2 0x33416c87b1036e 0x98e0e68c31099a 0x14c406686db1a15)))) (q (q (q (w 0x98e0e68263099a 0x22cc2fa8ca911dd 0x6dc4318c310c16 0x73413184cd0f62) (w 0x98e6e38dc9019a 0x372413184cd10f5 0xd8406b892284c7 0x22fc4438dc911da)) (q (w 0x98c6e381cd1862 0x35c443743618a62 0x22fc6e488ed1b8e 0x98c44381cd1862) (w 0xf7c36d891687bf 0x98c1b08903039a 0x17d4435891686c3 0xd8452a860b1206))) (q (q (w 0x30c445f8dc710de 0x229c6e488ed039a 0x2392131c263110e 0x30521b0ca551596) (w 0xba41a943df81ae 0x30c452a88b6896f 0x1ce652a87d68db7 0x248e0ab815903a1)) (q (w 0x35ba56bcacb11c5 0x9745658d971246 0x342e61888c09953 0x13346544d719316) (w 0x75a654c1cd04c6 0xd44111822b0caa 0x1ca43ee8705096e 0x240c1cb8919099e))))) (q (q (q (q (w 0x23b4273825d14aa 0x98c61888bf1596 0x367c6548813039a 0x32f20e6cca9039a) (w 0x311a131c39f073a 0x240225bcceb1b82 0x2fbc57b4655937e 0x54400f83ca937f)) (q (w 0xb5416586d90e0a 0x11ac4d887210e3a 0x35da00fc267136a 0x1974493893d0d46) (w 0x26d4144836b0d8a 0xf325f7c31304ce 0x3ac64a403b8076 0x3494014846a988f))) (q (q (w 0x32a64d6896b0512 0xb2c41f814f050d 0xf9c35b8711061a 0x18bc4d68c770e16) (w 0x14ac0668267039a 0x1c4606682670fde 0x12fc08986930d39 0x19c416a82cb02de)) (q (w 0xa1c144800101b2 0x133c13389ad1952 0x1a766db89008d27 0x1ca435887050075) (w 0x5ba01dcd410732 0x5be143828905aa 0x11aa6cbc4bf0e25 0x26b44b58c0119f6)))) (q (q (q (w 0x11fc014837299f7 0x2854600828908d6 0x1b4436b89ad12d6 0x1e8a1b9c267053e) (w 0xdc46d74c018fd2 0x36de0a786671b5f 0xc9c2c98ccf067d 0x1e8c0ed820f0dde)) (q (w 0x2a846bb8cad0f52 0x6dc50e84cb139a 0x1dcc18981cd0c5e 0x36c32e86a3029e) (w 0x33406480d10cd6 0x280c2658d1a999f 0x1b5c36c8a150f52 0x53c1898ccf1a37))) (q (q (w 0x333e066866b01b6 0x35da3f5c7eb08f9 0x24f450186490aae 0x197450e86a30e9e) (w 0x1c8438c816d0db2 0x36c189846b136a 0x32ba2abc66b01b2 0x26c44da82d502da)) (q (w 0x3d40a04caf84ce 0x137c0758a489aef 0x3341f184ee9493 0x24044a981cd0c5e) (w 0x228c0e689150b82 0x13be3ed84df101e 0x13742eb82811ad5 0x31dc37287a91696)))))) (q (q (q (q (q (w 0x1b4449386d9064e 0x13ac18983e7053e 0x1ccc3bd84ef09da 0x21b4133803b029e) (w 0x148c4a784311492 0x33406787db0a42 0x137c45181cd0c5e 0x2d6c32a403b91d6)) (q (w 0xda423587190e9e 0xec4758911117a 0xc4c67d87ee89df 0x1fbe13384ed09d6) (w 0xda44d882c912a1 0x254e1338521129e 0x29261b4894f0a41 0x2d2e3ed82d71362))) (q (q (w 0x21b43f789531229 0x18bc066803b09de 0x23ac26f88a3039a 0x13be4c388848077) (w 0x36c43ed4953901e 0x31de06b84df019e 0x148c4a78431078d 0x11ac38e87050a42)) (q (w 0x11e463b8a4911d6 0x33447589530076 0xeda01dc4df039a 0xe7c35843b79146) (w 0x53c6d5839f832e 0x99c31188a3139a 0x3340e68b2d10da 0x137c273891509ca)))) (q (q (q (w 0x74c08782c692a7 0x64465785e5017a 0xc2c18881870086 0x1d3c14f82a108fe) (w 0x57c16482cb0db2 0x26d44d887210e32 0x99c40788a308d6 0x188c26f8b2d10da)) (q (w 0x3342738915039a 0x44c05e870c83a7 0xe7c186865f0c42 0x734317852b0e22) (w 0x1a546d580cd04ce 0xdc466986b90d6e 0x22f403f81d306de 0x228c2678953076e))) (q (q (w 0x21b431184e109ca 0x7342738915165a 0x221205ec0cd09be 0x27320e9c80f063e) (w 0x36c06c8db71146 0x2cb443681d3017a 0xec27384e5122a 0x228c0e680cd09be)) (q (w 0x2f61338c3e8077 0x2f40e9ca7710d9 0x1b6438283cf00b2 0x245423e872d0e52) (w 0xda429184310076 0x23ac0668521129e 0x197c0b58cee858f 0x99c6dd87230fd6))))) (q (q (q (q (w 0x1704436820d1202 0xda416383331a96 0x203c4518521129e 0x73406880c90076) (w 0x23ac06680cf0fb6 0x12dc6ba8900858f 0x29dc075831f80b2 0x23ac54688bd1912)) (q (w 0x21b454688bd06d2 0x11f439686d9017a 0x140447580cd122a 0xb1e475803b058e) (w 0xd8c1b48d2f1179 0x11f4392896b08d6 0xb1e01d88eb058e 0x33c199cc050fb5))) (q (q (w 0x11ac1b48db4876f 0x11f4392896b076e 0x73406682c7110a 0xc7c08142c78076) (w 0x1fa4392431f9912 0xe5c550847b07ce 0x166c62e89010a56 0x36c427a879307ea)) (q (w 0xc4c06d814f0d1e 0x245418f886d04ce 0x73401d880f1146 0x22f41b480cf0fb6) (w 0x23ac16380d7180e 0x203c6af431f819a 0xedc44244b781ae 0x33c3ed84b7063e)))) (q (q (q (w 0xb1c47581cd019a 0x1c643a787b2863f 0x26021dbc36908d6 0x356c23587190e9e) (w 0xede06b83b7117a 0x2e8c4dc85d71acd 0x18f435f86a30b16 0x1b6449e865d0cca)) (q (w 0x5ac0b682c90596 0x26d44d887210e32 0x5b6189826708d6 0x228c0b683691321) (w 0x21b406d80d911d6 0x3340db8915076e 0xb1c475803b039a 0x33e4475416d863e))) (q (q (w 0x17060e6816d076f 0x18f4310c59d03d1 0x140425b8b4a8d2b 0x5b42e0886d04ce) (w 0xb1c47581cd019a 0x203c0e684ef063e 0x11dc2338c4682db 0x21b218fc513058f)) (q (w 0x1cb436c80bd188e 0x119c48a84b788fa 0x170628980cd08ee 0x19941cf8c811201) (w 0x99c45180c901a2 0x11ac15b85348d6f 0x1b0435b82870512 0x19cc4b58d5d0d7e))))))) (q (q (q (q (q (q (w 0x1c94185830d0622 0x99c23e87eb0e5a 0x170431f831f10da 0xade0e6862f019a) (w 0xadc44284cf0665 0xee0b6803b039a 0x362215bc469199d 0x2b642da831f9976)) (q (w 0xc345ee43338c46 0x2b644d78d88861b 0x2fa44d889010592 0xea29ac62306d2) (w 0x245201dc16d1b16 0xc4c1b9416d946a 0x11345b8437389d6 0x291a2e0c68f175e))) (q (q (w 0x78a35bcbaf0bce 0x165431a86b702e6 0x17543138d4c83c7 0x203c2ca85c1175e) (w 0x175616481348b83 0x23da35bc99111d5 0x73401d870d8b82 0x1714439471191d6)) (q (w 0xcdc32886530bc6 0x18d431c85a1141a 0x1f6c2e2c623101e 0x137c2738915099e) (w 0x1c4401d88f7039a 0x21b423b8c468e47 0x1ece388851308ce 0x184c1648dbd12f9)))) (q (q (q (w 0xc4c1338baf132e 0x23dc45181cd036e 0x36406d87230076 0x1ecc38880cd0cd6) (w 0x18d42d08d888e47 0x168648a86230b8a 0x73426787db0e46 0x13bc388803b11ee)) (q (w 0x7a201dc80f039a 0x17bc13b84ef989e 0x17163028d530562 0xdca0efc1f303bd) (w 0x4dc56a43738fde 0xd8209bc0790fce 0x2f436b8a1516b6 0x1f4a388c4931b4e))) (q (q (w 0x12b43c087ff1aaa 0x40c083807300d2 0x137c38880d7019e 0x66401d80cd09ce) (w 0x1492388c4e70076 0x17940614525895a 0x1f4c08a860b0bc6 0x1cc03484ad0f02)) (q (w 0x35c0678103020e 0x369c13383130fd6 0x1c44066803b0926 0x1ece24988668e47) (w 0x10ec6a387c30f5d 0x35d41e380590862 0x24643948705072e 0xd8c4b68a3a8f87))))) (q (q (q (q (w 0x1f242f08c370f86 0x1ecc1dc84930c16 0x2f8447847c394aa 0x1f0c15b886b0fd3) (w 0x33c0e6803b14aa 0x1c8c38880cd17e2 0x36c0a789cc856f 0x2174189866b1542)) (q (w 0x30c452a88b70926 0x1c8c0668bf10076 0x10e403042b7856e 0x19e41f383cb078e) (w 0x33ec32c86670e02 0x2fc466a801f1b5e 0x36423c801f84ce 0x13b4275837301b6))) (q (q (w 0x73431780cd036e 0x2872030cbf1056e 0x1e9c385864b0aaa 0x1c9450a861b0db2) (w 0x2a8423d801f0e5a 0x36c06c8361072e 0xc4c0cc80610fd6 0x3340db8da904ce)) (q (w 0xadc0e6803b0c5e 0x1863338358803f 0x26c460b836b06d2 0x2fa45d7886486e7) (w 0x295430587b30bbe 0xec15b849309ce 0x155a2aac01f039a 0x182a33cc4e706d2)))) (q (q (q (w 0x57c52a88f10fe2 0x36433c886b17de 0x6dc2aa866b01b6 0xec5ea82b7019a) (w 0x155600f84e7039a 0x1c2e2498c3110b9 0x2732388c03b0aaa 0x36c6d787238cce)) (q (w 0x11ea3d9c66b01b2 0x1c943d18a1d0dbe 0x2a843d986930da2 0xec5ea82b7036e) (w 0x36c189855509ce 0x1c44066801f0cd6 0x7e01d85550db6 0x1c9430983271811))) (q (q (w 0x14ac1b48b5b18ce 0x9fc3098c08856f 0x16a44f9427f864e 0x1d6c23d8c9709be) (w 0x14ac1b4827f0e4a 0x18222aac3970bea 0x295448246db929e 0xec00f8d928dbf)) (q (w 0x1c0469681028e23 0xda415b827f01ae 0x23ea3e1c3970a56 0x182c2ef87c3175e) (w 0x7c3888c311182 0x262c06681cd0076 0xda413f401f8076 0x30143ea41cd8a56)))))) (q (q (q (q (q (w 0x7345f0827f90fa 0x3342678a030e4a 0x205c4c34711872e 0x1c4430585f51112) (w 0x21fc40289868e23 0x261a388ca550e22 0x1fbe61888750fe6 0x1ffc4c347118e22)) (q (w 0x2b2c43d47f19596 0x2222388c7110fe2 0x124c43147f19316 0x21ce618882290d7) (w 0x1b144a9c9c90221 0x99c0b380270512 0x26c426583be804f 0x59469043bf84ce))) (q (q (w 0xd2c11881c312db 0xc2c18b83bf0592 0x1ab4392872b1406 0x36406d8ca90da2) (w 0xd2e013818f04ce 0x1f341dfc4af020d 0x182c2ef8c429303 0x71c367872a9323)) (q (w 0x8c41a680590616 0x260417d89db0206 0x28c406b834b019e 0x2fc42738873031e) (w 0x36c1cf434b84ce 0x1c441a58198873f 0x1f144c8882a8697 0x25b467982888d9f)))) (q (q (q (w 0x1cac137839f062e 0x73438286cf031e 0x1c9439486d90ce6 0x99c2678a030e5a) (w 0x2b2c41446cf872e 0x2724320847a90e7 0x1ffa320c9270e9e 0x177c454860d095a)) (q (w 0xd4c1a68639043a 0x71a454c2870592 0x305402c87d31022 0x1b1445480cf0206) (w 0x1ac406b86410d56 0xe5c3678873031e 0x99c5f887110696 0x59c1b489b28697))) (q (q (w 0x1d3c57f847c8d9f 0x12b41ef88a90d8a 0x18e2408ca0904ce 0x177c2fb87d705f6) (w 0x20440678a09152a 0x1d3c3898a029023 0x26c41b986c50c36 0x365c2354373850e)) (q (w 0x1b2c3a7871f1406 0x8d44b648a98d8a 0x8d639087190db2 0x1874389866f0bb9) (w 0x133c23582e5097e 0x19641ac86dd046a 0xa240f981650cce 0x36406d83731152))))) (q (q (q (q (w 0x7ce13386cf09ce 0x19cc14381df0511 0x133c18b83190e5a 0x99c0f987eb08fa) (w 0x2c1423d41df89ce 0x1644e683930866 0x53c06b84e70206 0x54a0f9cbf101b6)) (q (w 0x1b64339834d12da 0xc2c18b872d031a 0x7cc3f5847d1462 0x139c5e881df0192) (w 0x2fc4388862f1022 0x22da0a9c34b04ce 0x18342fb88e51576 0x318441141df929e))) (q (q (w 0x133c39c41f3905a 0x18411a435985f6 0x19cc143828902ca 0x722030c2670e42) (w 0x8401483530462 0xd640308d2508d6 0x1861338ca90d5a 0x8d63e68c610fad)) (q (w 0xd3431c830b128d 0x1bec20c823505f6 0x280c26784bf0996 0xa24362874f127a) (w 0x139c133806102ce 0x8d2030c0db01b2 0x1fac267830b096a 0x186273826700c2)))) (q (q (q (w 0x41c25787f31581 0xd3418587eb01ae 0x184067823505f6 0x54c0ef84e703e6) (w 0x99c5f887110696 0x18f42c5878680c3 0xe64358415388d2 0x7bc142418d831a)) (q (w 0x19cc395831712da 0x77e13386d90d6a 0x1b2c0de871f1af1 0x25b414481c3038a) (w 0x1b44356872b062e 0x63c1338bf11952 0x1441d941bd804e 0x10a42168a1080a3))) (q (q (w 0x295443f41ef8b86 0x1cb462d89cc83e7 0x63c2738a3103be 0x196436e80cf029e) (w 0x20741cf8bf101a2 0x21d211ac0c904ce 0x11ec44183970892 0x28c40ef872d09ea)) (q (w 0x14843f2852709be 0x1b7411a887b095a 0x33c06880c90cb2 0x63c133839f0c5e) (w 0x18440e8bf103e6 0xb244cb41df8e22 0x6f411ac8a9050e 0x2fc42738a3101b2)))))))))) (q (q (q (q (q (w 0x21f40c78267073e 0x494397434b804e 0x19c450a828708d6 0x1b5c27589ad12d6) (w 0x3641378a310da2 0x220a092c2670002 0x2b7429087e509ea 0x190436282870592)) (q (w 0x12b409281bd072e 0x77c013834b10f6 0x20740f9839f031e 0x1c44317826700c2) (w 0x59c5f1402797e2 0x29542fd886680c3 0x10ec57041258c16 0x77e0138124837b))) (q (q (w 0x1c2c48c81cd0e49 0xf94569886483e7 0xd2e30585df0bf6 0x77c01384e703e6) (w 0xf9431c41f3819e 0xc8a1a9c5df0bf6 0x2a5443187d305f6 0x9c06781f306a6)) (q (w 0x2fa4267834a83e7 0x77c01384e70e16 0x77e0138da903e6 0x9c0ef849310ad) (w 0x1d3435a8952804f 0x14ac0b3853b0eae 0x7fc62c41df84ce 0x1f7c17d89db0c6e)))) (q (q (q (w 0x182c2ef85f5102e 0x87c50d41f3819e 0x251436283510e9e 0xb2417c8b01050e) (w 0x23ec35880d7150e 0xe5c0308267031e 0x32dc41b881710e2 0x182c2ef85f50bf6)) (q (w 0x9c38881f31ae2 0x7ce2fa8a7c80c3 0x9e01380610fe1 0xbd4030c9890c21) (w 0x182c4c2806083ff 0x216a0ffc02703fe 0x1ca419387050ebe 0x263c501852b0e4a))) (q (q (w 0xee440c88471092 0x177c31c421f872e 0x360a1a5c60b0647 0x87e424821f07be) (w 0x87c29889410b11 0x21544258839031e 0xd2c17c82f51032 0x182c2f085f70bf6)) (q (w 0x9c38881ff0c5e 0xf4c2af41ff9316 0x193c0c885a909be 0x20ea0c8c3970c46) (w 0x9c0ff821f8f96 0x26b41938d08804f 0xd2e2ed89ba83ff 0xd4e0b383690d9e))))) (q (q (q (q (w 0x1e321acc35519a9 0xda44dc43739a06 0x156c14d864a87a7 0x1c943ad87a308fa) (w 0x213417a89848537 0x15fc2fd8869184a 0x1604273829b0b02 0x17d4487857f0afa)) (q (w 0x17ec43485f711fa 0x22e4254852087bf 0x1d6c14d8b7309be 0x15fc2be8581184a) (w 0x18dc1028c588537 0xa6c42682f5162e 0x23f443483df11ce 0x17d42fb85fb121e))) (q (q (w 0x2024440860b0bbe 0x16dc2b24027804e 0xbd60d585c48537 0x20b21efc53708d5) (w 0x12bc45b8573130e 0xf962fb88050c22 0x1fbc214c4af1045 0xf942b6856f0c22)) (q (w 0x1fa21f2c60b004e 0x2f8445a44498bee 0x18442b884af096b 0x17765f0882a8b03) (w 0x17745f084cf04fd 0x182c01384490b02 0x2f8456b427f87ca 0x21d213fc3e504fe)))) (q (q (w 0x21f21f2c56d1862 0x21fc01383e517c2 0x9e305827f0bee 0x3d6098868f01e9) (w 0x2b0204dc09b03d1 0x203c17b427f901e 0xf96035810285ef 0x2512224c06b1149)) (w 0x58185f2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,6287759922768338584462920419164164),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(15,6235476935654773530689),(19,1139547600761561152),(21,130868728892618215167950853),(23,118761551110277),(29,9150346227178059522133),(34,128450951049373550557331463),(38,963883583378350217),(39,113260906021007),(40,963883583378350223),(41,1035945575865442455),(43,7305658333200229924999),(48,136901277843508),(51,74961075566961964667256977),(56,136353871487108),(62,1117003217700716560),(77,837764099563708551),(84,792729751416569992),(87,114360954527884),(93,1270064574820999191),(94,11437553318590417379350),(99,32039670517597260518432774),(102,6235476935654773530676),(105,19949194611137382822494212),(122,1117016416337756317),(136,7261835529744121302002566739337252),(144,8191336267255731339399),(146,16710942774),(147,96716463925149483609071637),(155,76471273466662784399974454),(156,122606083825804),(167,15089819494550180372486),(168,28318010464902690997973752619012672195767316824068),(169,7221164273383223972909518378311701),(170,218259904036963),(182,139104865788030),(183,6247705145133200958469876819853316),(189,99517413433477),(192,810742502202318980),(193,1026915284316102788),(194,1026919682631049348),(197,2150190453584585897409895756611588),(198,26296830048978416192110599),(200,42374274424397844463651584764040110121),(204,16710893640),(205,10847144907794660253702),(206,10847144912193109417990),(216,819750800968704134),(217,1035923583082487942),(218,1035927981531652230),(220,6491138615640223706682639711019045),(222,99135754568056224505733137),(230,1032518461159484468185417719861),(233,16644112438),(239,32644834516288609951588393),(241,9335083926228357628054),(243,881444743842984925567394422825),(244,102266259734690),(246,3568538476257635046128936893837132156448686086),(247,76775608129641512021966998),(249,17114800329),(250,11363685274753373192237),(255,8458666062551884109352313714712596),(265,1648378493358686257),(266,767611684168205080125381959686),(268,1648378493358686271),(271,1139547607807819828),(272,9335178513917307953314),(274,122058073038998),(275,9335160513812248363170),(278,140202632142998),(279,8781474434586324025489),(282,23112548248501190784835520645193595507652033675282),(285,3300654586388159914529773949965984495220867076),(289,32038895664264827462058000),(293,106115020112017),(298,106115489874065),(299,106115355779234),(304,138548599619708),(305,2150190460839210870385628521054212),(311,1396163716931960851),(319,16644579516),(321,11363464595622852853780),(333,127007486165158),(338,257522661221262928768196198422),(339,104465886920854),(343,1107989974220185750),(347,5131707152385610465595325896106006),(348,126035017979635242799349786),(352,9408979019151762096290),(353,1108009767241474203),(354,936835043887792261),(355,9150593967493124644949),(372,869298643609600157),(377,16980025501),(378,8523220017004433129622),(379,139104865493175),(390,14905446628856175190060),(397,127005875388591),(398,16846069956),(399,9408979024653011640521),(400,5132063715992114001716446677868566),(401,16980566204),(402,1013428677844189334),(403,3416421),(406,1148522920622260386),(409,1148557009845280969),(417,15975173135897138167840),(420,33551602663459632861003820),(421,31435797935126603016470548),(423,869299194305134754),(425,31435797935129351929798676),(428,262470492295739760873408970758),(429,887298196832829572),(430,896305396087570564),(431,950348591616016516),(432,16710942816),(441,51177427936563469212387985891740778502),(442,11953940565911115702276),(453,954875284611965060),(454,1026932878649892996),(455,9335178509518388830293),(463,463918594066366471),(464,12027736546106405347334),(465,12027736550504854511622),(469,1031448024156020871),(472,1040455773166313607),(473,963883583378350214),(474,1035941177416278150),(475,1148557009844887648),(479,16711753878),(489,32644834507279763442835476),(490,125908377215123),(495,12544258903614410760212),(496,1567320847227289628),(497,1567320846488952860),(498,13490110599),(499,15053020595190753755202),(501,11342602385),(503,15089914069593136472110),(504,56829324605287432133439569433671221335),(505,119860593524899),(521,144297005627761391776149135434725418500132),(528,1144044063160664238),(532,1121515615501746216),(542,262472305868950137102397882384),(543,68916741666350639430566020),(546,1013429776952729733),(548,1117003218305491076),(551,1585320401457225760),(556,1860043277261791305),(562,981902380739747986),(578,999917878962077846),(579,69823657410009289765077124),(581,14495703049),(583,16711868629),(585,2039991),(586,16711950551),(588,16711868617),(602,1139547608344985672),(603,337597330710413526240025164230273867882518),(606,1126021967331868829),(622,7221399462647875081333732549099548),(625,122408425186410819356295234),(631,74357461319977529968476322),(635,972894631594893445),(642,136354408882380),(658,136904298971344),(662,9187302802008508219542),(666,347130056125011604703639471691848009269268),(668,17114603703),(678,125907840344228),(682,42374274431799492757339656540310282293),(683,11601795565991746268765098377302270588044626427924),(687,108202919607636518030991401),(690,130857387475110),(692,3657466509564528222527698984901562120450416661),(704,1139516821416157346),(705,2576175538225075449386119186563116),(706,1724935288440676425),(707,886458763716739087169086742566),(708,8707894651362471149736),(712,1639370194458083372),(713,1639378441399271468),(720,1139547060535795838),(723,1135037963283333292),(728,1648378493358686254),(729,1765480330611507246),(736,1139547060536352937),(738,8523220015354763034774),(739,10921089541962360733732),(746,10537238589),(780,1711436585125765173),(783,247610980104290664207699984388),(784,1139541010336301218),(789,1148555906575147164),(809,140203706269886),(810,136351724150886),(811,1148555359436914863),(812,1751936540138848260),(813,3481897),(814,1769950938648330244),(815,1787965337157812228),(816,1112514466783076520),(817,15237235799160585879571),(818,1823994134176776196),(819,1842008532686258180),(820,945855437886111891),(821,4685909891719199383574),(822,31133308234815862091358230),(825,3547445),(826,67102135280663800927461526),(827,1751958533056086060),(828,1416234810301584857626251977925713067604508692),(829,3350793),(830,3481873),(831,3547409),(832,262474118076930293647676858374),(833,14352044320389790793794),(834,14499618272979467206722),(836,3252501),(837,2435213424755130548228),(838,3252503),(839,1843407),(840,3350807),(841,38091501592240599280801997148212364096349361307654),(842,1139514072301420706),(843,3350811),(844,3416349),(846,1117001570380013670),(847,51177306242105847302383458256748167174),(848,3350821),(850,3252519),(851,136903760986196),(852,3350823),(855,3449129),(856,3210048751039303434262),(857,10957834394281592782856),(858,3547433),(859,16643784776),(860,14942340130748496445506),(861,1783483730447679532),(862,756685010740740136),(863,1819512527466643500),(864,1842030525603495980),(867,11400556238304780271652),(870,139104932503709),(873,4686022490505305563183),(876,3547447),(877,136905707225160),(879,139654687866982),(880,3350845),(881,9408979023552828940388),(887,3547457),(888,3187015),(889,139103590383780),(890,14610384314611207356482),(892,3219821),(893,2150187984958800258232302042628102),(897,3449161),(898,3481929),(899,3514697),(901,16710697014),(902,1139547060267458660),(903,14610298737421724516418),(906,900800198816596040),(907,115461003124883),(909,12581143384562709635110),(911,3514709),(913,262472607915924082622751358980),(915,3449175),(917,11437445230550093045801),(920,243207025671061508),(922,311992929976338370547801489474),(923,954843394345042004),(927,257520848090832965900962103304),(928,3514721),(929,12953493677),(931,864771401797632064),(932,1134987379439861884),(933,9372085538152712339582),(935,3383639),(936,1607853794636169276),(937,3481957),(940,13245230659421577183240),(942,3449191),(943,3481959),(950,963850593599782998),(955,819735405523927094),(958,1035908187637710950),(959,227057339220018),(960,1008886589873487968),(961,810728206269186100),(962,881506399244266231986032812052),(963,107598382910851808959569961),(964,125909249663177),(965,126034354072493372836585513),(967,8449581680390435315848),(968,125356607971496),(969,136354073264332),(971,3416445),(972,125909182521477),(973,2810153),(975,3137857),(976,136351724003460),(981,1040455772025577638),(984,1491011),(985,1416241616613740103339403075900736559091458068),(993,626429095750196590038491930677),(1010,15101264079),(1012,1139547610358268004),(1013,3468379733113528795158),(1016,136902083592256),(1018,12618144956902162440271),(1020,127008023060627),(1022,38387195256937462955900969),(1025,1855518784765788208),(1027,9150598469993240903804),(1029,130857253478605),(1030,2576175535806559587752570792615984),(1034,45640750174646680762785830),(1040,139105000071341),(1048,1540282755446136851),(1055,31435871731106798842855431),(1063,1072180899449401205105204060198),(1068,923334691171475592),(1077,136904230830134),(1081,136900472733736),(1093,139103590326429),(1094,9371972920119111884869),(1096,14899454099),(1097,11806353092076257116189),(1098,972894628373119108),(1100,4685896380920115945494),(1101,118760745910407),(1102,14295908421),(1103,1108005919353659542),(1104,1026924081281564829),(1106,136349240836228),(1109,15100272721),(1110,1720444883154198590),(1117,2150158273491163044391432973639684),(1126,3136189716049103593478),(1133,1026921332502495364),(1140,102266125434927),(1146,124833028428544996094173222),(1151,14497013896),(1156,96716463884617087231197205),(1158,272378244514577812723161440294),(1160,123708548505769),(1164,1540287703718486089),(1165,1540287703919812687),(1166,103366241099909),(1167,1720444885033271358),(1168,95118830051482),(1169,11812544675),(1170,255044061059611549399232200712),(1171,3383607),(1172,77075957791451526288654493),(1173,130857387319462),(1174,14698610901),(1175,13023973324872827199510),(1176,1116968033194614833),(1177,8301953676907440742550),(1178,16846094549),(1179,139104060375253),(1180,17114833132),(1181,17114521813),(1182,3383679),(1183,103364630306956),(1185,16980566252),(1186,106115691282594),(1188,136903760969800),(1189,14563311688),(1190,846776247426293922),(1191,14563409992),(1192,17114833084),(1194,2629941),(1195,274854729019115366590001463342),(1196,1544788004810915872),(1197,3137889),(1198,38387453493361538668937248),(1199,188571948974100),(1200,1148544913472061602),(1201,16711999704),(1202,1616848896913907734),(1203,1400652473018236964),(1204,1117016417277452494),(1205,3416405),(1207,2892097),(1208,1445708813008764960),(1209,240188780329896536974230421536),(1210,8523368657784919367830),(1211,106114684649634),(1212,140204713017532),(1213,8191327264457543041159),(1214,14093884496543291547703),(1215,1724914395571945504),(1217,2629943),(1218,16577429685),(1219,139101174309026),(1220,119309091799092),(1221,2089209),(1222,118761551667401),(1223,8412616116498780954676),(1225,136905774579798),(1226,16711876791),(1227,16980418748),(1228,139104060145843),(1229,262470492037476332793191841836),(1230,112710479200401),(1231,12617949331),(1232,16980590653),(1233,139102919516317),(1234,139104999612573),(1235,118209647976595),(1236,972890232944377992),(1237,105015844151461),(1238,3416373),(1239,16980222140),(1240,3136252770294190981140),(1241,3136252766445698842644),(1242,3136252767545411797012),(1243,14563328072),(1245,31435797993682745161973780),(1246,139100503318685),(1247,136353938743447),(1248,9076770979995400429718),(1249,562164084513662868524595261468568260329476),(1250,16980082797),(1251,14497259667),(1252,3383655),(1253,2941285),(1254,15053020599039514230850),(1255,116010759012502),(1256,13171443699621292458022),(1257,1139532766213980314),(1258,17114800344),(1259,140202833805520),(1260,77078171409751418980286596),(1262,38385793119740276106379296),(1263,118760745910417),(1264,11437553318590417354790),(1265,1855518784765788192),(1266,257511175503540295367743766536),(1267,9371954918370892693659),(1268,76775054650753708889129102),(1269,1031448573777617060),(1270,972894631259349128),(1271,1540340480276619286),(1272,210562785665094),(1273,1148557009711120606),(1274,38387896201690914952200230),(1275,886458763938104537795170590758),(1276,1139514621721690274),(1277,15101313225),(1278,1387141674270367780),(1279,13134635782615975370788),(1280,12282405028),(1281,1540300898059345990),(1282,31435207585274149434720264),(1283,1139536614974398660),(1284,136904230879328),(1285,1396149973036736550),(1286,1139514621251829917),(1287,107598235332395619655786537),(1289,1107986125795115158),(1290,3514711),(1291,170979897163798),(1292,89464348029142593159110694),(1294,11437553318590417379366),(1295,107598124629397786098835497),(1296,106115154329757),(1297,1589806406750928928),(1298,19647332235247982129479712),(1299,19647332235247982129446932),(1300,1071976571437711533),(1301,15973613741),(1302,1135037963283595468),(1303,1148555905367113890),(1304,3468379729264902455318),(1305,257515709381291302889053274120),(1306,17114833125),(1307,106114684567709),(1308,7748194942241065255946334895611948),(1309,8412616117598292582454),(1310,103366375415972),(1311,136901278040116),(1312,12617949347),(1313,851279847053607069),(1314,140202431103133),(1315,139103590695076),(1317,229253879201812),(1318,12148162733),(1319,103364630290565),(1320,9335083936124767641762),(1321,186930197864468),(1322,2040039),(1323,1720444882952634419),(1324,1391648023146627120),(1325,14497259589),(1326,1148557009711120574),(1327,819740900598652982),(1328,1031448573777313925),(1329,89464237222577360865640456),(1330,12617752723),(1331,29319919505397767626555414),(1332,936843839980814476),(1333,125908578640005),(1334,9371909852130196578344),(1335,9224480046622218576019),(1336,945853788819996819),(1337,1148553160883421371),(1338,2109625644956453574011460675485704),(1339,1499272),(1340,936828446616682629),(1341,16712122581),(1342,16712122569),(1343,2941225),(1344,16711868599),(1345,114360551874702),(1346,14698381469),(1348,9298023808193998979227),(1349,125355601207437),(1350,15101141161),(1351,16711753897),(1352,11806208974137992675345),(1353,58035486812987758201815196),(1355,19647332212727234408218646),(1356,139101174407330),(1357,136901949841586),(1358,13134568226422339821604),(1359,1396163717401862163),(1360,4685941425714160590910),(1361,2040023),(1362,12953567407),(1363,936845491261546632),(1364,3137895),(1365,1121523316177813670),(1366,38388006954235494054682697),(1367,139104999022653),(1368,4624835079179773564950567679475732),(1369,1107994922022486151),(1370,103365704196253),(1371,314470321470415540720478142508),(1372,1013428676904648840),(1374,31435281372249343888785415),(1375,118759403962501),(1376,12953551010),(1377,123709958062287),(1378,136354542723144),(1379,9076870067985173766183),(1380,1107986125592780823),(1381,2040033),(1382,16980082869),(1383,16980082875),(1384,1139506374780403869),(1385,139105000005820),(1386,100065692647478),(1387,136904499298400),(1388,140204511650014),(1389,15235195044),(1391,1040457422434017446),(1392,99135754491495030840434705),(1393,257522661221276439567078309910),(1394,999903582626168977),(1395,208924121587772),(1396,9298023808193663434908),(1397,125906229543045),(1398,139103590326441),(1399,1116971876787560489),(1400,76473819180408546650243222),(1401,314473646274736963223181312038),(1402,1040435979809628310),(1403,16644235396),(1404,1013406682913538184),(1405,103365167259781),(1406,13208332683068834390054),(1407,15101263967),(1408,1139516821281816738),(1409,1108016365720871110),(1411,1769655),(1412,1720444885033402430),(1413,9408947485158747242658),(1414,1950094376940470304),(1415,17114259637),(1416,1130533264211607716),(1417,1148553159809269922),(1418,108202698242201285109932073),(1420,11437229051169969717255),(1421,8412674679794329682077),(1422,972895730905170070),(1423,115464222261428487545389103),(1424,1720444882952527919),(1425,37480722203628425615786028),(1426,4575283472122610466865),(1427,732917933985560745725237952520),(1428,139101979844796),(1429,12617965749),(1430,140204712902839),(1431,1139542110049312935),(1432,1441255788969967664),(1433,11437229051170506792998),(1434,13208337187768711176199),(1435,6896281737849483868225790921842694),(1436,108202698242201286787850313),(1437,140203236393136),(1438,13134568226422474448964),(1439,980480551227314684194674253890),(1440,1639370194458026028),(1441,968378385771675814),(1442,139100838863012),(1443,210015244607582),(1444,519972560299795235629690440237428496515116),(1446,1071983720075550921),(1447,16980590701),(1448,108312969494662),(1449,10920940888539839766533),(1450,1720480069539807326),(1451,1603340298196131908),(1452,1720444884026400827),(1453,1540287703248609302),(1454,140204712566957),(1455,113811265822860),(1456,269902968788186869195566759980),(1457,11363649245956354228265),(1458,14905446628855839596585),(1459,1108012517094252719),(1460,38387896201692564689485856),(1461,9408947493957323702462),(1462,38387453479834795660148768),(1463,9335115446478148223133),(1465,108202919607636519910301769),(1466,1720506457818873950),(1467,8523368657784785150088),(1468,136354073288905),(1469,9335178503470605254818),(1470,8412697195593711812805),(1471,9408947493957592137926),(1472,2941239),(1473,9408979023550211178653),(1474,4685896367176019271718),(1475,1400689310483333182),(1476,77078245480477032680317118),(1477,1135007168165748790),(1478,19647332235249081641074710),(1479,8523395679932774949014),(1480,68916741666347340694356100),(1481,373896278838049340145084588064),(1482,1720444885033402462),(1483,1148556458747240655),(1484,112712559599761),(1485,17114833101),(1486,140204511772847),(1487,815249400767201437),(1488,1067478469435760772),(1489,11437445232199360462895),(1490,13208337187768711651407),(1491,14020088513050138124341),(1492,8302021203960930631814),(1493,999888188255453334),(1494,16711950519),(1495,16980590821),(1496,125907840303268),(1497,17114800353),(1498,13135149190774271000644),(1499,16980082861),(1500,14496702597),(1501,7785431311700773118084),(1502,75264118746180302954217619),(1503,14496628871),(1504,1769607),(1505,9150593984538441228311),(1506,1724914395572043824),(1507,7674638263315883761800),(1508,1139548160047677613),(1509,14698586308),(1510,125909249466541),(1511,227055460081686),(1513,129757876101284),(1515,10067517573),(1516,129757876101316),(1517,15237474531176885067814),(1519,314470019275912684101796749334),(1520,16980582629),(1522,3800484189480675475476),(1523,15200585535083281694728),(1525,103374078517964623246032903),(1526,1387141674270367764),(1528,67),(1529,17114579119),(1530,1860056471602651206),(1531,15101239506),(1532,118761551634565),(1533,15101313169),(1534,9076870067985174880457),(1535,1013423728363954326),(1536,1724948482848677938),(1537,139104060186781),(1541,1031443076219551945),(1542,17114456254),(1543,140204713099439),(1544,1117023562760503398),(1545,2924853),(1546,16711950486),(1547,4501446939737518915604),(1548,555404300388668855364121599219730037096510),(1549,92919873806472),(1550,11806353092076256960529),(1551,14093884498192558989367),(1552,15680200877151237996552),(1553,15385134050507932082197),(1554,1878068121399910453),(1555,1950087779065298964),(1556,9335007374382420426884),(1557,15101264077),(1558,13245334237813953413158),(1559,314467903397401868480129982505),(1560,2040009),(1561,115457101809195093984813111),(1562,1761493),(1563,1384583),(1564,1117016417277452492),(1565,139103590383803),(1566,1071986467646464175),(1567,11437553318590417354774),(1568,2695489),(1570,8412688185644134318230),(1572,16711852215),(1573,762645420148287538240942415892),(1574,125909249401001),(1575,1108012517094187174),(1576,11806479192865823432736),(1577,9408654726442077364369),(1578,3456759802610970310560007358970267057571020804),(1579,38388006895667805359087654),(1582,9335115477814028288157),(1583,136901278089268),(1584,16711999689),(1585,1148548762367180998),(1586,59489605699247644798192750719882567717),(1588,136905708282069),(1589,1531279404348022804),(1590,8707894651363075195048),(1591,136904567070889),(1592,14564368470),(1593,959366236768223379),(1594,1139548157497426082),(1596,9150593984538441072785),(1597,107598235323386772274618404),(1598,100617059352726),(1599,139103724937380),(1600,140204712976574),(1601,16577372324),(1602,136903493329060),(1603,12618144960200965808201),(1605,2040021),(1606,123709958062225),(1607,17114800341),(1608,16711999701),(1609,1843401),(1610,9150593984538441228438),(1611,108202919607636520111628361),(1612,16980025517),(1613,255046176679795867854066466838),(1614,15101239432),(1615,123155436830816),(1616,215421516141055859897210675204),(1617,15101313229),(1618,3969701442674456415904330652360672586038820868),(1619,122060287959175),(1620,69288037731720674820629983799281860614),(1621,9298059812248247607377),(1622,252559716987521837668862312452),(1624,56494339979131811298546385280551002118),(1625,981897982156128310),(1626,32947139744644019507281964),(1628,2150098845719447346883892655210500),(1630,262470492037476332790507159556),(1631,1000352269719158943043713048608),(1632,99135754568063921825587268),(1633,11363649242107862130708),(1634,96768366002309),(1635,15101255888),(1636,15906218141),(1637,267426484283635815526437519368),(1638,130305081458861),(1640,19949194611138482535448580),(1641,119687567288493311217205314),(1643,14295834757),(1644,89464348029149190027550728),(1645,89464348029142593159110664),(1646,1108016365720846471),(1647,117110270566547),(1648,107598235323386772274356229),(1649,1108003718115508390),(1650,17613609726801645310645872814238875652),(1651,99135754586074471910154310),(1652,13208422760010325221414),(1653,11342626949),(1654,119989097627488584571437060),(1656,945856537599066259),(1658,119989023840511190087385094),(1659,17614319630945720442027993338986151940),(1662,17114603665),(1663,14020088513049668362285),(1664,6004321182859828938078344638955526),(1666,14093884496544365289527),(1667,11806208974138462560295),(1669,139654687866952),(1670,11363649248705133256724),(1671,140204712976559),(1672,2150158270771006118239627001348102),(1673,127005875363985),(1674,1035947774888738918),(1675,27716837426),(1676,11363487112520941248532),(1677,67796935928886255279394121666041233470),(1678,89464532510089730620424200),(1679,144294679154188313281223648958407906746374),(1681,140203236565190),(1683,140203236565158),(1684,99135754523020228232028167),(1685,138004548853956),(1688,1148557008100040866),(1689,139100368961693),(1690,981897982156013608),(1691,77078356178959722744291490),(1692,13134568226422474448932),(1693,1148522920823586978),(1694,14905446628856040955950),(1695,9408979019701920637090),(1696,1540278906215915527),(1697,1482915),(1698,13134550211474074664996),(1700,1139540459775082653),(1702,102266461036706),(1703,1139506374109274257),(1704,1031427681043259561),(1705,105015642783906),(1707,1148557008301367458),(1708,140204712927413),(1710,11363649248705133297709),(1712,1144000075715584085),(1713,17114603736),(1714,8523287577046359048361),(1716,123708548235399),(1718,15101313231),(1719,106114214805661),(1721,31435539689719520391888904),(1722,31435871762645741338132488),(1723,74961592098329422049026198),(1725,136349911851093),(1726,1013429223639982165),(1727,135252212621474),(1728,96218609942663),(1729,3800484190580187119638),(1730,136349911621717),(1731,1117016417613070540),(1732,140204377366732),(1734,2150175607069896720337864199553028),(1735,815247201072857245),(1736,136904231075936),(1738,136902620463176),(1740,215421516141055864845348560917),(1741,77078356178969068593209506),(1742,103372455857528427296514121),(1743,138555176239228),(1744,136902688022692),(1745,1035927981732978822),(1746,649855940775864581857919540781276209951488083643489992710),(1749,1148555360577765478),(1750,140204511649887),(1751,3726625139097782616069),(1752,1117016417545461910),(1753,38388006850639506874834999),(1756,589385676195812714953657517110199597547526),(1759,21103746035594396545697033529974014005),(1761,136354543108305),(1762,16644841688),(1765,14698127500)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b5432d875f0221 0x25122eec26702ce 0x9c13f4641901e 0x2c043208aa484ff) (w 0x9c407827f05f2 0x1e4c220806684ff 0x4d408c81150112 0x25141a740678262)) (q (w 0x11062b98352869f 0xa2a14dc3a70535 0x1c943398a4b0a6e 0x9c44246418e5a) (w 0xde4503402784fe 0x1e4c1d3822684ff 0x7a2113c80f0c4a 0x177c11343a7959e))) (q (q (w 0x89e63089af0c72 0x1a52337c3331229 0x18e42f3862716ce 0x1a5619781e88ce3) (w 0x25e46408d0f0b3a 0x1b7652a88bc8d9f 0x318447b4227844e 0xc0c07582f48e23)) (q (w 0x203c26787db141a 0x1c4e1278aa685eb 0x1efc22ac07b08aa 0x99c1898a250296) (w 0xbd43ed886d141a 0xccc48a86b7099e 0x3184407885102ce 0x89c38882c9004e)))) (q (q (q (w 0x171407d83b2844f 0x28340d5868f0aca 0x89e11386dc81f7 0x1e4a17ac39117e9) (w 0x4c409a8119011e 0x1d3c49e8c188667 0x36bc14486670d8a 0xc4c44c80d904ce)) (q (w 0x1d422445c589ce 0x1b762db8bfc8893 0x177c31b858b03bd 0x21c42b784af0c12) (w 0x18de46088fb120a 0x21740efc56f03bd 0x162c25788b5116e 0x124c31b89d512f2))) (q (q (w 0x230425488ee8c6f 0x18de11386368953 0x2154388c98913a9 0x177439546378c6e) (w 0x29f239cc3130e5f 0x21723c6c6390bbe 0x1f2e45a88b70e72 0x1f2a3efcc9310c5)) (q (w 0x89c01384930f1a 0xc8c30446378c6e 0x18de31b89890647 0x283418185bd0581) (w 0x1fbe2b78d388f1b 0x18d4364858b0ea6 0x280a408c1670516 0x1d3c26584bf04c6))))) (q (q (q (q (w 0x98e06480d10e9a 0x24122e3c5c70205 0x70a40ec8b703e6 0x315436482390cb6) (w 0x1774068839f050a 0x21c44088267031e 0x18244ea85df121e 0x15bc0b387b1004e)) (q (w 0x133c5c187cc9077 0x12bc3f988c10bea 0x23ea42dc2c91076 0x207442d88b503e6) (w 0x23ec254883a83e7 0x7cc40e86db0bea 0x277c3de41f38592 0x19ac51280d70296))) (q (q (w 0x59c43382670626 0x98c5a787ee8953 0x20440b387b110d2 0x177c25487390592) (w 0x9c16484af0c12 0x52c4ef87ba8953 0x19ac4ee80d7095e 0x23c44328267031e)) (q (w 0x9c3e582c90952 0x1b6e64988e48953 0x9c36d87390fbd 0x1b6c64988e28db7) (w 0x124c0f987cb0952 0x7ce31b8227004e 0xd04254c79f14ad 0x1eb236dc31313ba)))) (q (q (q (w 0x283436d814b08aa 0x9c27384cf0f8e 0x20e442087e30592 0x1154649884688ab) (w 0x20e40c7871110aa 0x7cc420884b0926 0x2cb20f9c2270c6e 0x7cc4d784559b12)) (q (w 0x18dc3c68d848c6f 0x24541db81f3101e 0x2c8c3f743b783e6 0xa2436484bf0ea6) (w 0xb54165823b04d6 0x59c4dd836f06e2 0x2c8a11dc56f0a56 0x26b41938785097e))) (q (q (w 0x246c020823b0d5a 0x26ec1b7862f1406 0xb542b7852b02ce 0x9ac32c423b804e) (w 0x1d7c144876b166a 0x1c94394867303fe 0x14ac2b781670e5a 0xd1c0a5806283ff)) (q (w 0x2c8c592867b19b2 0x305c3f7861b139a 0x9ac32d87530dce 0xa2c34586c9135a) (w 0x280c48d823b0082 0xdbc1b8862f03fe 0x15bc29581671376 0x2f7c5914063804e)))))) (q (q (q (q (q (w 0x34643c282cb156e 0x12fc33983270516 0x18c23e872d0e4a 0x9c31789bb06de) (w 0x139c295856f02ce 0x98c2348a0e80c7 0x15bc451890700c6 0x240414b83b70d6e)) (q (w 0x7cc42888f7044e 0x1b1425f89c280c7 0x36bc4da828906de 0x1b1c6ae41ff84ce) (w 0x7fc0688c550472 0x17741cf826f0d6e 0x18c4368267031e 0x23dc48081670ade))) (q (q (w 0x7cc48388a310a2 0x2b4a031c027044e 0x16542ef85e118da 0x7fe03181f38c16) (w 0xc0c2c485e7175d 0x8ee2ca8997044f 0x8ec3ed84cf0d6d 0x18ea031c1ff00c6)) (q (w 0x10a430441ff8c4a 0x29c435e423b8bf6 0x35c082807500d6 0x178c2f288370cd6) (w 0x10a43e2860913aa 0x9c11d881b099e 0x208c64988291046 0x15a2031c0631066)))) (q (q (q (w 0x22340e683970e02 0xee447d8905121e 0xc3c55b406b97e2 0x18e211dc6470c86) (w 0x133c3ea8b9d141a 0x200447d86230bea 0x254403542638882 0xcbc69d436f8ae6)) (q (w 0x17d42b8819106e3 0x200447d886511e2 0x646131859d06de 0x25e447d857300d5) (w 0x1ae1318a550322 0xa1459b826710d1 0x19cc38f8cc11a52 0x1e2c3ab87550e02))) (q (q (w 0x15cc0b383690a82 0x2e0c3ea41918f62 0x1c8a1b7c80111f6 0x15ec3808cc11a52) (w 0x15cc1b481910f16 0x64606480d10f62 0x64447d85f506dd 0x1ac13180cf0592)) (q (w 0x24646608a3880d7 0x24f468b87070c26 0x1d343aa86390e9e 0x15cc01384e70a82) (w 0xb544e2836902ce 0x15cc1a9819104fa 0xe5c6174263804e 0x9f452a88f084fb))))) (q (q (q (q (w 0x1ac131836f90ca 0x6441a94263804e 0x98c164836f0ae6 0x1592035c02700d6) (w 0xe444f085a9030e 0x24f45018a570c92 0x1c8438c86d90e9e 0x360a0c8c31309ce)) (q (w 0x104c2678ab11b32 0x21343d8884b031e 0x295442485731072 0x1ae031849300d6) (w 0x283418185b901f5 0x26bc3f2874a81f7 0x98e47784ad0c72 0x218c189872f1411))) (q (q (w 0x98e013895104c6 0x124c13184ad0645 0x23bc2aa8a0884c7 0x258c41d89048647) (w 0xb2419184ad13aa 0x15cc035849304c6 0x14a4627432380c6 0x23943a985f7143e)) (q (w 0xa1408881870d92 0x1f4c1338a1d141a 0x1b440b387ff10c6 0xb243c5875b0d5a) (w 0x122c15b436f8ae6 0x99c5b288670392 0x1d5c339828504d2 0x18d42c5878707c2)))) (q (q (q (w 0x12b44b186090bbe 0x1ab406781670c5e 0x1ccc06880c90cca 0x1e2c3808d29029e) (w 0x15cc1a987b106d2 0xb24191836f004e 0xd4c1b480cf04c6 0x1ac24980270ae6)) (q (w 0x17d4371426380c6 0x285457f847a856f 0x23c41cb872b0dae 0x23ec18984ad12c6) (w 0x98c43288e3056e 0x1ac03180270926 0xade5d6884684c7 0x3292191c4ad12c5))) (q (q (w 0x36c06c84d9064e 0x2bf46c18ca10eb6 0x63c0b181691562 0xc8c42584130a56) (w 0x211c2b982b71072 0x213441e8849131e 0xee4317806b04c6 0x354c0a1406b80c6)) (q (w 0x1ae0f9806a84c7 0x103c31c86251a69 0x19ac0c880db166e 0x20bc4d786cf106e) (w 0x9c1b4881f0fc2 0x278215bc4931036 0x36c0a78cad1a36 0x20dc53683130cd6))))))) (q (q (q (q (q (q (w 0x83460780d10192 0xadc1648a0d1362 0x20bc23b854f0bee 0x99c1b4881f0fc2) (w 0x206c01384cf0f8a 0x280c41b42b78926 0xe5c0e685550e4a 0xadc41643538ada)) (q (w 0x137c29242b786a6 0x1c941e3847b0862 0x15b41cb81cd0e02 0xadc4148323105a) (w 0x20aa0e6c81906d2 0x18c03581cd03e6 0x33046948b3680d7 0xda42b987070e3e))) (q (q (w 0x15cc0a98440839b 0x287c2ed82850592 0x73436583690eaa 0x54e0b389071146) (w 0x19c4407847701f5 0x23ac1dc8605101e 0x110406787db02a6 0x16c4189864a81f7)) (q (w 0x175c48a84dd07c6 0x287c68787330ef6 0x1b246948753029e 0xa1410687010f46) (w 0x18bc1648a0d0f16 0x59c2b9880f1146 0x110406787db06d2 0x736133854f004e)))) (q (q (q (w 0x21b40e689af01e9 0x1f6c0a988eb01f6 0xf1a07ac441019e 0x1d3c383847b1156) (w 0xe5c0f3874d0eaa 0x54c47580f51202 0x23da07ac57306d2 0x89a07dc0f5132e)) (q (w 0x3ec07a88f70b2a 0x18c03588511066 0xc14100854682a7 0xcec5d785e70c4e) (w 0x3d447b8595004e 0x20cc0a9885101f6 0x4b2031c06300d6 0x1c945f5406b8416))) (q (q (w 0x8344cd40f58d5a 0x1e6c0e040fb881e 0x54e30989a0825b 0x2a6a0e6c6130c69) (w 0x7ce6a981e904ee 0x295a105c1610509 0x12a45134227927a 0x30425d8464856f)) (q (w 0xc1602d81c68183 0x632191c0651149 0x9c4575418d81b6 0xdbe0758ad486a7) (w 0x2d9a1dbc56f141d 0x2fc406943e18c0a 0xd561aa861e81a7 0x33420f3c57303cd))))) (q (q (q (q (w 0x290c49443e397e2 0x10a60078ba88827 0x284a232ca411299 0xd5c37d448b9a86) (w 0x3e00781208953 0x20fa090c5bf03dd 0x15bc48641ef81b6 0x13666a18a928977)) (q (w 0x3192001c0030429 0x59c08842158ada 0x13761cc8d1e8223 0x1842292c301133d) (w 0x15b464b449f893e 0x3e1f6800e8aab 0x4da1abc35709b9 0x6ec5ed413781d6))) (q (q (w 0x31ac5f28a050e32 0xe5c1dc88fb111a 0xc044c243ed8ae2 0x342c5f083ec89bb) (w 0x2dea1f6c905106e 0x262c1f6432f865e 0x1c6c63543ed94aa 0x162626787cc8ad3)) (q (w 0x239430fc4cf0fad 0x19c617985888c6f 0xbfc55f81830521 0x253c30685e5130a) (w 0x18c6188be10ce2 0x2f940dd85688ce3 0x238c26787d48cf7 0x15cc33d8d748d17)))) (q (q (q (w 0x219451d886709ce 0x2f8452a849310c6 0x1a2a33dcacb0772 0x1b3431b818f0ad2) (w 0x19ee33d8be114aa 0x33844dd818919ed 0x17642eb861d13c2 0x176c0dd89e08d8f)) (q (w 0xf9c1fd83d30a82 0x28141e3805d0cce 0x1c8436c857306d2 0x31ac38e87530e0a) (w 0xf4e0c785688377 0x20aa33dcacb0cf5 0x1c944b58be118d6 0x295441684e71232))) (q (q (w 0x19c433d88730cf6 0x23021f6c06307da 0x19c61f6898b151e 0x18e431e86270c41) (w 0xf742e24621941a 0x1ec43d985570a6e 0x19ac06d84e7052e 0x22e400f84b50a6f)) (q (w 0x12d601381b71862 0x25ac65483df0511 0xf7e39687250ce6 0x19c438584b50331) (w 0x1622030c06107da 0x66461884b58d9a 0x2d5c00f406180c2 0x1b7c2b6801e8333)))))) (q (q (q (q (q (w 0x9c4c58557921e 0x23ea2e2c3ed00c2 0x17162e2898b17c2 0x19c62498be110c9) (w 0x49233dc49310d1 0x19c633881258ada 0x9c338867b003d 0x317c33c83608ce3)) (q (w 0x6dc3388bf10ada 0x1c743a98199004e 0x19ee013836918d6 0x36e2367ca550fd1) (w 0x1cb41cf80d91342 0x139c50182670fd6 0x182c56b88490bbe 0xc4c5f881b717c2))) (q (q (w 0x19c43678397004e 0xfb403085c50cf6 0x23ec2ab80268b8b 0x34cc52a86368aaf) (w 0x76c591853f02be 0x132c34287750b62 0x25f432483930bae 0x139c50188ad168e)) (q (w 0x1d4c49e83690c5e 0x9c189856d0e3a 0x31ac38c874f17e2 0x155c092856d1412) (w 0x1d4c0cc898b18de 0x9c1b48c6b0e3a 0x494366868a824b 0x1842e28acb18de)))) (q (q (q (w 0x196c088406187da 0x13d46c341259392 0x18c03082c68333 0xfb62b68654858f) (w 0x22f41f681e311ed 0x203c07582c71222 0x18448380630076 0x6dc29b866e83c7)) (q (w 0xec0f1886d10a2 0x184475890700c6 0x36b429a42c7804e 0x22f433c89150c46) (w 0x18c0db88a3058e 0x78c43688eb04ce 0xb1e0308851004e 0x199c1ef891b1399))) (q (q (w 0x99c1cf856d1b5e 0x11f44d0864087db 0x14fe5f986208a6b 0xec407853509be) (w 0x3643118061120e 0x240429b891507da 0xec0db88a3058e 0x133c3ed890700c6)) (q (w 0x9c0f1886d11d6 0x1a72163c06110a2 0x19241c881870aa6 0x1b443d18a03143a) (w 0x99c451869307be 0x36406d84e70626 0x57c37943df8cd6 0x8d41ef43ed8592))))) (q (q (q (q (w 0x6dc451866b01b2 0x9c13389070076 0x23dc2d0806111ee 0x23ac26787db058e) (w 0x78c436806310a2 0xb1e649823580c2 0x26bc06b81991b61 0xb5c36c87db017a)) (q (w 0x31ac4d887210592 0x8d416388bd06d2 0x78c4368267004e 0x36aa0f1c06110a2) (w 0x188c35b85010ada 0x18c01d81e3122a 0x8d42898061120e 0x18403182350e1a))) (q (q (w 0xd8c695863a83c7 0x26f46c2423588d6 0x23ac03081e3058f 0x1ada1efc06110da) (w 0xf7c1dc851300c2 0x2404302848a87bf 0x14d623e891901ae 0x89429bc9f91599)) (q (w 0x1d3c29a84df01d6 0x78c4078c6b0e32 0x1841ef88bd10da 0xa340be8af0844b) (w 0x2eba1efc27115a6 0x1e841ef82ff15e2 0x89447b83df86a6 0x18443681e3101e)))) (q (q (q (w 0x354c5728674844b 0x154e2558b068a6b 0xc0409a8a8b1689 0x78c26787db0b43) (w 0xee435b80610a62 0x2f0c33545c580c2 0x18de233847711d6 0x2292320c3b91589)) (q (w 0x24744cf84651b02 0x119626787db0602 0x171403f864111d6 0x25f22e2c06103c6) (w 0x1b6449e87530d8e 0x64452985448c83 0x184c4be41918a5e 0x8d438c863b127a))) (q (q (w 0x2454112802709ce 0xc042e288f70b2a 0x1846c2806103c6 0x8d603083b90d6e) (w 0x1c8438c86410e39 0x17161b48c6b0ae6 0x171447b85950321 0x18dc419827d1202)) (q (w 0x8d445e88a3120e 0x19ac06d80d909ce 0x1844758027122a 0x16e44fc4191844a) (w 0xe2c2268b290b96 0x14bc5e9854502fe 0x213c38c45c58b2a 0x2b843df45cb8e42)))))))) (q (q (q (q (q (q (q (w 0xa4a31bc43108ae 0x197c35d820d13f2 0x14f4670815f02c6 0x241c13285db04da) (w 0x15cc3a9880f1146 0x58e1b48c6b0e3a 0x33642a084030b25 0x197402e81690056)) (q (w 0xae2b986b50df2 0x16c410b81630539 0x78c23d864b0726 0x241c2b986c7127a) (w 0x1d3c6a0802b0eea 0xc4c36c8a9f0e32 0x1c743a98225122a 0x22f41b48c6b0e42))) (q (q (w 0x1844518027046a 0x58c14f402b8c5e 0x13b427581bb08f2 0x78c45189070056) (w 0xc4c39086d9153e 0x1d3c6a08915004e 0x22f463582250e32 0x8941e98061046a)) (q (w 0xae0308235117a 0x58e19080d7100d 0x78c317802b1066 0xd62015c0610322) (w 0x172c06c846b098e 0x63c0f78aa1054a 0x1f6c48083970ae2 0x2bb444585c51066)))) (q (q (q (w 0x241c233802b11ee 0x89418981e3101e 0x8d445e8915004e 0x44a015c0610322) (w 0x58c47b4113856a 0xb020b1c62f15da 0x2d7440789511a7e 0x6ee6c48d308323)) (q (w 0xac311880f0442 0x88603088bd03c6 0x188c687832f1901 0x2bf451a88f6844b) (w 0x63c48c87290ebe 0x21b440782251202 0x1840f1802b0322 0x15a469b88f6846b))) (q (q (w 0x137c56c8901031e 0x188c4078221046a 0x78c015819110da 0x15b447b419180c2) (w 0x203c1128aed1202 0x20cc483803b0442 0x1840f1802b0322 0x18608c81408057)) (q (w 0x1ab20c8c2b70681 0xbcc6b041e38f16 0x8961798a5e8443 0x1b342c4827d0c3d) (w 0x8d652a8027044a 0x36c1b4856d1b49 0x208c416881b1056 0x2fc405b8235105e))))) (q (q (q (q (w 0x2f8452a84e704f6 0x9c3358224846b 0x31a110c221046a 0x8d60f782259542) (w 0x1b3447287d30ae2 0x239c4598bf114aa 0xd12152c0270626 0xa944314127824e)) (q (w 0x124c110882911de 0x8860158c3100c6 0x3614152c5a100c5 0x4b215ac22111d6) (w 0x173c0c38a030462 0x103c090829b0742 0x9fc3b287930de2 0x14c42a7852f0aea))) (q (q (w 0x4865bc83b90b2a 0x7043df823100cd 0x1ea437786b5183a 0x63c61785510c92) (w 0x36c06b81211202 0x21b427383131132 0x16540ff80270676 0x1b742ef838e80cf)) (q (w 0x14bc13f85450f26 0x23d2090c59503fe 0x63c0e286ab124e 0x7403381211202) (w 0x48c18083e3004a 0x226406d827b0056 0xb1c43684e70626 0x30a42a24067804e)))) (q (q (q (w 0x22f413e89010a5e 0xc04233859500ce 0x133c1f1801b0fb6 0x226401580db04f6) (w 0xb1c273886d0626 0x245403182b5004e 0x19e110883311d6 0xc044a841219316)) (q (w 0x4846c2806700c6 0xd4c52689d88243 0x412096c80f04e2 0x262c47541c180de) (w 0x1832033c0670242 0x2af2090c4ad0cc2 0x48403341ff80b6 0x15c4571412180c6))) (q (q (w 0x2f840904221831e 0x1f3406788408243 0x212c06787d684ff 0x203c6ab80668537) (w 0x18a15ac0630242 0x5141a142b7959a 0x2fec31b87bf0e12 0x17c6b942c18a46)) (q (w 0x86c2b587bf0722 0x17442ef85e7049e 0x66428e859b0c6a 0x16e4090883300ce) (w 0x2fec57782c0858f 0x20cc2b987db058e 0x23dc289894f06d2 0x19c3c8886d0626)))))) (q (q (q (q (q (w 0xad448a8027054a 0x18c15b89f90592 0x31a15bc121101e 0x245448382b709da) (w 0x1e4443681ff056a 0x253c2b9836900c6 0x23dc41980670a26 0x228c01582a50fb6)) (q (w 0x89448040c78242 0x21b418981ff018e 0x18c45189070f22 0xad448a80270fb6) (w 0x253c1b488330ae6 0xac15280670a26 0x2b0a063c12111ee 0x31c6e241ff8332))) (q (q (w 0xf7a063c12100ce 0x1d7c2c34225901e 0xa9639687290db2 0x89443683130469) (w 0x1f6c2b88d59122a 0x18c2e2888b1202 0x228c483802b08ce 0xee40638833101e)) (q (w 0x19c28986b7004e 0x2e1c5d140638242 0x36e2033c3130b5a 0x2f842ab40c79a7a) (w 0x30c4031898b1b2a 0x18c338870a8243 0x30dc5388714844b 0x35c2f185e519d6)))) (q (q (q (w 0x22cc13f866b0c16 0x30dc538877c846b 0xa6c33580d719d6 0x9fe2f285e311ca) (w 0x280c03380c70e59 0xc4c47188f309ce 0x1f0a063c267073e 0x2f84063429b8ada)) (q (w 0xe5c1cf86650536 0x3245f88063036e 0x894133802b01a2 0x9fc30540c7804e) (w 0x29541128235018e 0x30c401380630056 0x15b442440c78242 0x3344208be118be))) (q (q (w 0x18c61880c7109a 0x14c5c840c79596 0x4246d08175087e 0x12bc630807f14a2) (w 0x12d445940539a86 0x18c233847700a6 0x15b40664053818e 0x1f643eb87d50243)) (q (w 0x4844714225899e 0x137411288e706c2 0x31bc13d8a550c16 0x2b2c0298063018e) (w 0x31e407862080a7 0x16f419b831f0ca5 0xac06787db018e 0x11dc5e140c780a6))))) (q (q (q (q (w 0x245427384b708ce 0x9c2338477018e 0x214445e88eb00c6 0x1fc232402780a6) (w 0x14c45e88eb00c6 0x26fc64a4027804e 0x119c23b83b90962 0x9e013805300c6)) (q (w 0x167456881e51ac9 0xecc2b6890118ba 0x17043478c3711ee 0x11dc54688bd101e) (w 0x33c3ed89070076 0x14c0158063004e 0x9a015c05310a2 0x14c015806302c6))) (q (q (w 0xf44202838a804f 0xee4fc83a68057 0x14e0ee82cb0d3d 0x8ba031c167184d) (w 0x344c31040c7849e 0x58e22f8a708243 0x24e2112c62514dd 0xab2117c6231042)) (q (w 0x50a0adc15b02b2 0x107c05842358132 0x61213fc0990286 0xa6e0e88cc5040a) (w 0x23a210ec21d03d1 0x4d469e81170116 0xad600d86650262 0x1afa15bc5f718d1)))) (q (q (q (w 0x1afa160c2cd05b6 0xe32163c2d105c2 0xbac12b42d1880a 0x136026856485c3) (w 0x17ac3098b7507e1 0x1d3c49e8b550bce 0x8fc0e4431f8c26 0x4c00b835a8643)) (q (w 0xcbe1c4838307e6 0x2df400b835f08e5 0xd0e1f98013001a 0xd860ac81ab0c41) (w 0x29e053867f0e89 0xcba0e4c9090391 0x1e344d7438f88ba 0x1bbc35a81c88743))) (q (q (w 0x196434380d48393 0xf4600e83a797e2 0x113c28d84c3167d 0xf7e269899a87a7) (w 0xd0c53c842b0a3d 0xe140198389088a 0x1284237845d08ea 0x2ae04a80aa87c7)) (q (w 0x11b21f8c0db1631 0x5c1f9835f06b6 0x24b42268013001a 0x100e25085270fca) (w 0x10160b38a9d16c5 0x1e2a21fc89d0f15 0x16741a7444594b6 0xd3e31c863d0c4e))))))) (q (q (q (q (q (q (w 0xb1c06280cb0cc9 0x119652c8b62858f 0x2b62236c26716c5 0x12d65cd86231b12) (w 0x50a25bc43719cd 0x25c13f813d13ce 0x251412b8350898f 0xd3c40782f905d6)) (q (w 0x2e6c0dd42eb901e 0x7ec2e841bb901e 0x14765fa874c85f3 0xaa415581871029) (w 0x77c5578b628553 0x29fc531452784ce 0x13cc56c454195fa 0x15460c78afc89e7))) (q (q (w 0x37122abc50f17e5 0xdb429e45698942 0xd3a0b4c57302d2 0x2b2457e42fb85f6) (w 0xe5c3a789c90902 0x15d61948c0c869f 0x170c0d683af0ad5 0x16262f184728b0f)) (q (w 0xd7a2d0cc4910ad 0x155c34a43f387e6 0x8341604557981a 0x1ae464c803b197e) (w 0x146c22784330986 0xb0465f403b8292 0x16c611983448583 0xc82160c2c10622)))) (q (q (q (w 0x117c5dd431180be 0x129466b846f020a 0x170618e86348643 0x11d407480e306b5) (w 0xc8666b84a50642 0x7a22d8c3150b61 0x17a45a745c3849e 0x1016193843f080a)) (q (w 0x146a21fc0650205 0xd1a2e2c74f0fea 0x190a2e8c2db0472 0x10425442198432) (w 0x131a254c47b08fa 0x1bc38a45eb849e 0x18de01283a68c3f 0x23f2320c0d919d9))) (q (q (w 0x16ca325c57d0aaa 0x155457e8685042e 0x117452245b38c96 0xf1c1fd8b228c97) (w 0x25942ae43fb967a 0x194e5548b728abb 0xeca029c26900a5 0x19562b0856300aa)) (q (w 0xa4a05bc0b7074d 0x77c42845438a86 0x20ca32cc8f71202 0x322c45e46619916) (w 0x198464586588cdf 0x2d8c10882c68cb3 0x16c3958a191986 0x1f6c36c86b50ce6))))) (q (q (q (q (w 0x99c60187630a82 0x22142b78551031e 0x23dc419890110a2 0x162c5f8866f1916) (w 0x2d8a108c6590af6 0x21b2163ccc3058e 0x844645888505ee 0x19cc31185268423)) (q (w 0x154413e8763122a 0x23dc419890110a2 0x84464588eb117a 0xbde5cd84548423) (w 0x170222ac3970a39 0x14f43f783630b16 0xbdc48a845588aa 0x15bc0b3852b10da))) (q (q (w 0x23dc42888331202 0x115228ec8eb117a 0x21c42b8852b02ce 0x20e440d885d10ca) (w 0x3124647886310ce 0x22b2108c2110a3a 0x27fc4be44559802 0x1b14364893d0ea6)) (q (w 0x90433b86c28a3b 0x84620182108483 0x278a29ec80f1531 0x1624154834f0616) (w 0xb2417987db0292 0xa445a88271051e 0x236c1388009000e 0x24542738c2f10da)))) (q (q (q (w 0x23dc29e88850376 0x844330839711d6 0x322c48040079916 0xc3c4cd4007800e) (w 0x1e003866e8013 0x1e003849f0ad2 0xad41a185871149 0x1f6c31089af14ca)) (q (w 0xb5c2ef85e70c4a 0x241c45182c91342 0x7344be4211901e 0x1b1428e893d0b16) (w 0x36c06c8211050a 0x139c47b82670cd6 0x8463398404839b 0x340215ac7450e7a))) (q (q (w 0x15cc1cc83bb03c6 0x844392434382ce 0xf041a142118e5a 0xf4c35282111406) (w 0x139c2b982b50a36 0x84648388a305ae 0x1cec15a831f1341 0x10ec06387be856b)) (q (w 0x18842dc82b50a36 0x153c10887db06c2 0x73443684e7101e 0x23dc2b9885102ce) (w 0x4843df40c7917a 0x31c0a4814b0fb6 0x12d448a81cd10da 0x15cc40782eb110a)))))) (q (q (q (q (q (w 0x21440b38007117a 0x25f2063c83311ee 0x1bbc49e834102a6 0x54e18987450e76) (w 0x280c5a483c119b1 0x10cc3a7893d0d5e 0x146c22786e50dd2 0x8340a9803b0986)) (q (w 0x139c0a485730a6e 0x1f6c40789071146 0x203c6bf403b85e6 0x245401d886d0c0a) (w 0x23dc29e88850376 0x22f400380c71066 0xee0038c9111d6 0xb5c1a3895516c5))) (q (q (w 0xadc00340c78292 0x1e01d85690076 0xee30e83170c8d 0x2a8455b836707f5) (w 0x15b41cb803b0c92 0x54e22c874d0dfe 0xfec1b3836d1175 0x1e943ae85550b56)) (q (w 0x1bfc3a68d5d02a6 0x19ac22a84590d8a 0xe5c13384e70626 0x4220a9c56d0a56) (w 0xda45ab41bb80ea 0x8462db8b02839b 0xe9a15ac18919c9 0x197c38786f50992)))) (q (q (q (w 0x52c28d42b797e2 0xc640ca8af285d7 0x10ac02380a0863f 0x11e0808141027a) (w 0x158c2b080550361 0x95e17382568143 0xb9e0b2836b1365 0x2112115c22b0671)) (q (w 0x2cf219cc843004e 0x3b4085434386d2 0x331c55189688217 0x125c29084f10fca) (w 0x16fc1d68c62869f 0x1d4071801886c3 0x38c30f401980f6 0x41c5e080190f6a))) (q (q (w 0x1546934019821a 0xb8c10540559a46 0xd9e08e83088417 0xdb61ae835f0905) (w 0xeee430802710bd 0xea40ac815d0acd 0x31ea1e0c7fb0c06 0x2e042a843fb9826)) (q (w 0xb6440144058e56 0x8c4273815308b2 0x1f8456589230ffe 0x20243f68313080a) (w 0x17ec1b7815a82a7 0x4400580150eee 0x54c61887f282b7 0x9c645873682a7))))) (q (q (q (q (w 0xdbe008800b002a 0x1d1c40b815302b5 0x350c3c18aa30ff6 0x54e00a800b0022) (w 0x1d6c2d98b391231 0x1e2c26b84c50e4a 0x15b41b4801f0d7a 0x30c453d87150fee)) (q (w 0x1fb41b7881305b2 0x2c00887831012 0x18fc295854f002a 0x1fec3a381530bea) (w 0x2c0088d431546 0x258c4074153802a 0x16dc1d984af100a 0x20142fb85670ac6))) (q (q (w 0x2a8c0ae815902a6 0xeca0a9c011101e 0x2aac2b185b718c2 0x5740ac80110bee) (w 0x29f453d838a82b3 0x15242a384090016 0x7b21b7c15d02ae 0x287454f872b032e)) (q (w 0x1e7437786d90ce6 0xc4c30a82670c66 0xdbc2fa881702b6 0x204c16c81590efa) (w 0x20042a3858b0b2a 0x1fb40ae815702a6 0x1e0c55187fb0e8e 0x2c008880f1a86)))) (q (q (q (w 0xe541e34153802a 0x3440024159974a 0x33d2002c2670192 0x2a8c407415b8192) (w 0x2c00880150eda 0x5740ab89ea8023 0x65e645880e82bb 0x204c56584cd0ffd)) (q (w 0x440cb87f7004e 0x10741da4011901e 0x1b1409286c8832f 0x3fc29a412584ce) (w 0x125c076832483db 0x152c1008ab4864b 0x129c238436f9992 0x10262508474876b))) (q (q (w 0x2a42007c4ff001d 0x133448b442b8296 0x234a22ac027089f 0x842238c9151916) (w 0x81421043ad875a 0x1ac20fcc1e103f2 0xc32102c18f072e 0x322c48a4421847a)) (q (w 0x13942198a66893f 0xd441008944896b 0x2dba12ac25504b6 0x14bc3d544c98b2a) (w 0x147616982b489e3 0x4d229bc115025d 0xdd229ec12f1512 0x63c4e8437587ee))))))))) (q (q (q (q (q (q (q (q (w 0xede2b7852b076e 0xfde133812516c5 0xac22a4c38308e9 0x15640c383911382) (w 0x322c19c45558ab6 0x2ba19cc85308ee 0x3dc1b640af88a2 0x27da07bc48701fa)) (q (w 0x211207ec6d90eba 0x31aa1b6c339093a 0xdb4306448792d6 0xce619c88450bf2) (w 0x1e92060c0c10585 0x3f632287a901fa 0x169a161c61110a1 0x129c161436d8b72))) (q (q (w 0x93417442c390a2 0xce2126ca371582 0xb0c4218851099a 0xeb2161c851147e) (w 0x165c5ec43ad8c06 0x348c02a83b28ab3 0x159e03a8bba8ab7 0xdec2b4c08d0819)) (q (w 0x14242ff89f28b0f 0x86432345098b76 0x9e407c82ac8433 0x114405545898c0e) (w 0x188c6cd86508157 0x16ee1898c1c8b67 0xe2a2dfcc7108dd 0x17121c5c0330816)))) (q (q (q (w 0x7ec10e45c189ce 0x13c09e41fb8576 0x87613b81170562 0x252a2c2c4e70b09) (w 0x306a2c2c585099a 0x108c5c445c580f2 0xff41aa44238766 0xaec147435588d6)) (q (w 0x2fc57a42bb84e2 0xafc59540bf8576 0x14bc30280bf0be6 0x2f340f440bf84e2) (w 0x2fc00a852f0356 0x151c10482928357 0x2fc0d584ef02fa 0x9c42978605002a))) (q (q (w 0x6bc55987aa802b 0x2fe138852f0c0a 0x5405f84931149 0xe1c2a5401586a6) (w 0x9c46e40bf82fe 0x9dc4d541ab919e 0xd741ad83d68527 0xafe074843e8577)) (q (w 0xb7419f81f10c65 0xa8e50b82a283e3 0x12f216ec4a10209 0x55c12a435d88ba) (w 0x3de30180f682af 0x44212ac57d0691 0xe4c25a411184ce 0xf8e66b83e28693))))) (q (q (q (q (w 0x1552173c0d105cd 0x2fc4002443f8c0e 0x12d6255851e800b 0x173c2b1821b0141) (w 0x13be31484f28143 0xcb6300832d1615 0x179c517821b0ac5 0x110c217421b8bfa)) (q (w 0x13ce0f08ae8885f 0x152e047859f0819 0x2820e1cb330385 0x15840bf81770056) (w 0x2f645e9852f0c06 0xf341ba83ca8057 0xdd628380608143 0x336a2aac95f16b5))) (q (q (w 0x275448b45618ae6 0x13ac27683588b3f 0xd2e1a589b28be7 0x6e22fac49b171d) (w 0x244a0dcc6d90dde 0x28dc3ee46019596 0x187e52a89128c1b 0x240a310cc31117d)) (q (w 0x30c445f8a550ae2 0xd5231fc8351226 0x1c7c13781c50042 0x1b2436589270cb6) (w 0x63c4d982890d8a 0x167a010c267073e 0x28c445f84e7095e 0x244c30088ed040a)))) (q (q (q (w 0x18844894355831e 0x245c18b81508b3f 0x99c485872b1316 0x229c0b2816702c2) (w 0x132c669891882a3 0x167c0a886d7142a 0x242c1aa80d90c82 0x23b4133839f114e)) (q (w 0x20d448981650c02 0x35c081415190a6 0x196c0e2805906aa 0x20d40c7863f0daa) (w 0x5960a8885304ce 0x2b0444382d50619 0xd56409890b0592 0x27f4364865b0b8d))) (q (q (w 0x229c068866506aa 0xd946c6845886ab 0x444010436586d6 0x1b244e4865b06ca) (w 0xd544d982890d8a 0x59439582a101ae 0x63c31f88a71216 0x214c133839f106a)) (q (w 0x5960a8860111da 0x32410285dd0041 0x5440b280d904de 0x99c31f8835031e) (w 0x187c481402190a6 0x2792010c02102a3 0xefc4894165847e 0x30bc6cf426f81ae)))))) (q (q (q (q (q (w 0xe5c489860111da 0xf341258caa86ab 0xd54443810300b2 0x22fc1cb84590dfe) (w 0x23b440980d704de 0x20d40a8863f0c02 0x19b445f40218042 0x30c40a88021106a)) (q (w 0x262c48940219226 0x23b401084e7122e 0x124c43740218c02 0x244a010c9130042) (w 0x133c30641518926 0x7c443825d1026 0x8430088ed1216 0x61c06d80448497))) (q (q (w 0x11ac2e28093029e 0xf0c6558a8307ce 0x25642188433078a 0x132c25f88a71216) (w 0x139c0a8886f0496 0x244c0108c31117e 0x25ac394860111da 0xef465840458e4a)) (q (w 0x25ac02283990726 0x12fc453890b0e4a 0x30c445f824b0996 0x367430088ed1226) (w 0x22fc30088ed09ce 0x244c6cf89131862 0x96c0ab81d8808b 0x51c44387c100f2)))) (q (q (q (w 0x23b401080450292 0x35c33541478c02 0x69c3a4886f19d6 0x1f0401083eb0352) (w 0x11430088ed0296 0x14b450e886e82a3 0x5e40b986d904c2 0x15b448c88f90e5a)) (q (w 0x204c27381511206 0x7c4898a8f117e 0x1804476890b0042 0x97c0ec8d9f030e) (w 0x52c3e080790b8a 0x180447689130042 0x35bc443401f808a 0x1f740108813003e))) (q (q (w 0x15b447c401f828e 0x240c61888bf18de 0x244c19c860b0bee 0x242c010801f019a) (w 0x8622e8bf6803f 0x3072022cc8b1225 0x17245a641478dde 0x3c424d889a82a3)) (q (w 0x237c551891282af 0x11602288d1003e 0x10f2125c98b11c1 0x275a12dc4c509ae) (w 0xe1423a426188a6 0xce612c85c284df 0x16ea1aac4251459 0x1d121b2c7a90dde))))) (q (q (q (q (w 0x1d042e04147828e 0x30ca1c9c6e50dda 0xc4c449436586ca 0xefe0438a68877b) (w 0x156a1e1c4330a35 0x95c1a843c58aea 0x1ad40e14257869a 0x35b20e1c1890db2)) (q (w 0x14bc5e643eb89fa 0x9b418b82b8884b 0x178c24542b98c3a 0x19cc0dc89fc887b) (w 0x14b631582c28373 0x7a2adc585123d 0x26dc2cfc027099a 0x17063088949129e))) (q (q (w 0x170e46f801f11a1 0x171613381251985 0x263225ec4f50979 0x1d455c44f58956) (w 0xa9a1bdc37b0956 0x160a024c04b0092 0x824035458389a2 0x32035c9210a8e)) (q (w 0x7243844209870e 0x72602f814b037a 0xe1e3e780270fa1 0x9a4165830f08c9) (w 0x704032835e8b8f 0xc345c641c1820a 0x172616c8bec861b 0x177606d83990901)))) (q (q (q (w 0xa24002c03f0009 0x1b6433980bd143a 0x5ba01fc2670626 0x1414e416f98d6) (w 0x1642002c267053e 0x1dc40ed823308ca 0x100420d86b912ae 0x18cc60f86450966)) (q (w 0x6e43ce87a915ce 0x99c14b87b10c2a 0xfc416341b985b2 0x1ec436c86730386) (w 0x76e0b38267052e 0xa5c3d882e30a39 0x3b458e4233850a 0x6e618981b8858f))) (q (q (w 0x2e9a147c28f0585 0x18bc0dc440193fe 0xfce00683f28373 0xfca232c5f10a85) (w 0xb2c51343f38026 0x14763408a1c8967 0x1b6433982330541 0x1e74200423384ce)) (q (w 0xa1436486730ea6 0x7d431942a185b2 0xc4c51341f585c6 0x1b64505440184ce) (w 0x164607681068a87 0xb1a11ac50f0469 0xd32163c3a50936 0x2ca170c35105c2))))))) (q (q (q (q (q (q (w 0x30f432740b388a2 0x143458943518b7a 0x143627283c2874b 0x322c41284cd1069) (w 0x9d613a82c28b7b 0xb0a137c4a104dd 0x5c416142fd85fa 0xa3614682c282e3)) (q (w 0xb0a148c2910585 0xabc161417b82f6 0xa5614a82c2855f 0xb0a0bac1750585) (w 0x9cc161427184e2 0xbb617682c284e7 0xb0a177c2ef0585 0x5f4161417782ee))) (q (q (w 0x5fe0bf82c282fb 0x6120c0c27b0301 0x9ec183418584f6 0xc0618082c2860f) (w 0xb0a17fc2ff0585 0x122c16145f7947a 0x180652182c28917 0xb0a306ca010585)) (q (w 0x2c3c161461f8e86 0x18ae52682c28c43 0xb0a31fc9f90585 0x2b6c161464f95d6) (w 0x19664d382c28ca3 0xb0a336cb2f0585 0x26941614671973e 0x19e64c282c28cef)))) (q (q (q (w 0xb0a33dc8a10585 0x19a4161467f988a 0x1a1e63982c28cd3 0xb0a345cc530585) (w 0xd4c161468f990a 0x1a4e69882c286a7 0xb0a209c4130585 0x267c16144d989b2)) (q (w 0x1a766a882c28d2b 0xb0a34fcd8f0585 0x34cc16146af9906 0xbce17982c28d63) (w 0xb0a26ec4dd0585 0x4b416145258a4a 0xa6e13d829a825b 0xb0a13dc27b0a79))) (q (q (w 0x2fc1614015802a 0x14f65e682c2817f 0xb0a015c02b0585 0x10f4161425784ae) (w 0x109621282c2887b 0x2322161c4650585 0xf32232c8cf14aa 0x250a0e3c1c7158e)) (q (w 0xbb4146429b8536 0xc1433242ed84e6 0x2b2c4674305856a 0xa742ed8b148d77) (w 0x140c326429d9392 0x234a326c5ff0c52 0x7a35ec8cf1316 0x58468e401f804e))))) (q (q (q (q (w 0xb9437087728d87 0xb5434042e58b26 0x14e33980531b72 0x1a9a363c18f18ad) (w 0x21842fd8609099a 0x1b3646e88270d8e 0x1b3446c8a5511b9 0xb842c08ac08d9b)) (q (w 0x160656588dc85c3 0x3f42ec8c2d19d1 0x1d7c67446cf8626 0x3f636a80fd0daf) (w 0x133436fcc8b1185 0x1b862c088d511ba 0x1d5c0c386d91439 0x162c6a683430536))) (q (q (w 0x18e431a87d105e2 0x264c2ef87fb099e 0x295446c88d70ada 0x2f84305858111aa) (w 0xa6e46e8611136e 0x1374178c4cf0fa1 0x160446a860b0536 0x1b8446f887911ba)) (q (w 0x237214dc8dd0dbe 0xa6c43084dd8926 0xa6c3fd89868537 0xa6c37088de8537) (w 0x29740fd85cc8537 0x235c09285268c6b 0x2364470862317c2 0xa6c41388dd14aa)))) (q (q (q (w 0x235a092c4dd10c2 0x196c3af811117c2 0x63c0928a1d0daa 0x295446c84dd10c2) (w 0x49614d882711ba 0x49446f86cd0495 0x237414d858111aa 0x16c42e88008824b)) (q (w 0x19ea004c1491126 0xbc414d81250602 0x230c5f0858111aa 0x1b8446e88df1916) (w 0x92e180828e824b 0x1b5214dc6df11b9 0x3f439542f18dae 0x133c14d40fd831e))) (q (q (w 0x93214dc58111aa 0x1f4409288790ff6 0x9d40b141258536 0xa6e6a982a682c7) (w 0x5742b384a50f1d 0x130c1ef44dd87aa 0x101c20e83f287bf 0x12941be854507ae)) (q (w 0x5742b3845d0bda 0x129460584dd07aa 0xdf62f08b6a82bb 0xf560c3818f1821) (w 0x26b409480230515 0x16f441940238d32 0xa2e19782d08253 0xa3201ec03d0ccd)))))) (q (q (q (q (q (w 0x10ec175417d82fa 0x1a2c0428b5e85d7 0x194078810287e7 0x32d420d8b58880f) (w 0x2a8c419441b96c2 0x137626d801e883b 0x20ca293c2d70801 0x3e424645819596)) (q (w 0x282a07cc60708c6 0x4a2246c3190326 0x4a62c088290c5e 0x209400f841d104d) (w 0x2832094c1290cc2 0x112c2cd89af06a2 0x175c5da863a86a3 0x295468a441d8c26))) (q (q (w 0x100c0d5444b8f26 0x16f61a78acb0b03 0x73645c81cd11e5 0xa5c3d883050d7d) (w 0x229420f82c4860b 0x50c08c81150a22 0x1ec00342c5827a 0x17fc1d2441f80f2)) (q (w 0x22f44db897a874b 0x4a2288c0f108ee 0x4a21d8c5730762 0x17c0b245d18d3a) (w 0xd0e2b6834282cb 0xf3c1e3801d0079 0x19865c5885e807b 0x295448984cd08c9)))) (q (q (q (w 0x3614232467b8a9e 0x238234cc54f14aa 0x2ec234ec8d3004e 0x55235fc00d0412) (w 0x1c3c29982b7073e 0x30944fe8ba7098a 0x18544d6879709ae 0x324068826705b2)) (q (w 0x10e405183c882ab 0x1a6c3878359029a 0x25f432084eb08f2 0xd0419f80bd1a82) (w 0x1b4438087250f46 0x34406481550dce 0x133430a84db05b2 0x7c45a040a39b66))) (q (q (w 0x1dac635846b174e 0x1a0c38f86e70f3a 0x135c36589ad0ce6 0x36cc0518bed098a) (w 0x1ee2051c2d90c2a 0xf2a05ec7b7004e 0x12ac130414d8086 0x7660ec812882ab)) (q (w 0x9862c8849d11d5 0x4a21cfc5ef051d 0x9d4148417782ee 0xaee1e082ba8873) (w 0x104a1e0cb811629 0x14ce389868b178e 0x233a1f2c0e907c9 0x187c4a246838926))))) (q (q (q (q (w 0x4a212bc01104ae 0x9343e9406980d2 0x936008824c8c3f 0x187a34dc18f1465) (w 0x2b2c26d859f0022 0x1b2e55181248c3f 0x39c5de461f8c3e 0x1b2a366c49d14aa)) (q (w 0x170a30fc61f003e 0xb9236bcaa31916 0xacc0fb83ff03b6 0x10140ef83b70ec6) (w 0xe5c094855107ee 0x2f8446389870ada 0x1194249885f0b82 0x49436b8c8b1196))) (q (q (w 0x4412b833b1546 0xc2c66641db8c3e 0x16a448f85cd0b4e 0x2314556858509ce) (w 0x1844565825d0d4e 0x11940ed862f0d7a 0xc12159c5c10c3e 0xb4c35a81c30486)) (q (w 0x1d8c06c805d00be 0x154464d854107ee 0x59c0c7856d04ce 0xacc09481df0b1e) (w 0x76c12b833b0a62 0x124c42f84651196 0x70e30f86cb0b82 0x1b1418b81f50b05)))) (q (q (q (w 0x116455689f50f2a 0x139c30a8267031e 0x974008897683eb 0x23140fa8129189a) (w 0x262c2f088d31596 0x1b2c0e188c70c16 0x76c12b8bf10b82 0x187c249885f08ca)) (q (w 0x75409441c39916 0x11dc3fc82ba83ab 0x295447541db8936 0x196420388a483eb) (w 0x1b0212ec0ed17ae 0xd041a3830f0472 0x2da11cc5b107de 0x5143df40b7804a))) (q (q (w 0x12c15685fb0fb6 0x40c075827100ca 0x18ac18442b381d6 0x6ac334811d0d2a) (w 0x125c250833b114a 0x2c9a08ec06f095a 0x1834315815f1aa6 0x4743df42bb84e2)) (q (w 0x10f425687db028a 0x3ac1598a77160e 0x18ac6a9411d84e2 0xaba159c2710092) (w 0x5ec0168d530d5e 0x10f467882b3114a 0x54c0758c150206 0x122a08ec11d0676)))))))) (q (q (q (q (q (q (q (w 0x3ac475817b8bf6 0x5243ed42af823a 0xb4e07582af02f6 0xacc19880970589) (w 0x9c424886710f7e 0x52c08e833b02a6 0xabc0bd81070206 0x54e169862101d6)) (q (w 0x54c3df825d18f1 0xabc0a5817b05a6 0x1dda08ec0eb023a 0x3b44488bd7080e) (w 0x5ee588863a82a7 0x32cc03280890155 0x2f5a055c9a30a16 0x4543bb425d81da))) (q (q (w 0x224055812f04ba 0x54c4d1850b1966 0xeec253886c8157 0x4be0328bbf0156) (w 0x1ddc1c48137000d 0x11bc4e384750382 0xeec190886d094e 0x2ac09787e710c2)) (q (w 0x2ae008835a800f 0x32d2097c4d7003d 0x16b418f41378af6 0x7062be895682a7) (w 0x7a12ec57b16c1 0x32c01142af9b66 0x876195821c8047 0x2c7a12dc4cd04b5)))) (q (q (q (w 0x2c1f942b38c2a 0x72611f81c88017 0x14ac1a186311845 0x1c1410a8129019a) (w 0x14c40e687290ebe 0xc9c6a285550772 0x7c2b68b5b0e4a 0x94409440cd86d2)) (q (w 0x8561298128839b 0x4a20b8c1710251 0x97c0944245848a 0x926124812884a3) (w 0x4a2123c2470251 0x1fc094407980f2 0x1ce039812880ff 0x4a2036c06d0251))) (q (q (w 0x67c094417582ea 0x6860d08128833f 0x4a20d1c1a30251 0x69c09441a98352) (w 0x5ce0b98128834f 0x4a20bcc1790251 0x72c094407780ee 0x6960d281288397)) (q (w 0x4a20e8c1d10251 0x75c09441cf839e 0x6c60db81b08253 0x60a0d9c1b70365) (w 0x6dc0c04183836e 0x2060db80808303 0x126c0dbc07f07ad 0x2bf44e58c7a83af))))) (q (q (q (q (w 0x88c0d842538a56 0xb1602d8cb884bf 0x2292169c271051d 0x167c3b642e58c22) (w 0xed439b82e5093a 0xd7c0558acb0f02 0x2332055c8a50022 0x3343c5834b01ea)) (q (w 0xb641fb816706d2 0xb963038ce281eb 0x2ca182c1a50155 0x295447e40b384a2) (w 0x13a44e6431f920e 0x26dc242432b8a36 0x70c43f434381da 0x8540ec434b94aa))) (q (q (w 0x85412481e886b7 0xda42ea878a86bf 0x4441d143b58ae6 0x16240a7886d0dfa) (w 0xf2c0c380430822 0x1c043ad81c5079e 0x15cc0b383690d5a 0x5c04483b48087)) (q (w 0x2c8c098840f0236 0x1e1c26582c905aa 0xc9c3c584cd097e 0x1bc03280ab0086) (w 0x125c4758bf100b2 0x1f6c2b98369024a 0x233c4db8441019e 0x203c090404398e2)))) (q (q (q (w 0x293c03881028223 0x1e2c16481c90f7e 0x1f6c2b9836911d6 0x286208dc441019e) (w 0xb162b98a63058a 0x1efc06781110fb5 0x244c2b981670622 0x240415a886d05b2)) (q (w 0xb5435682c50316 0x34448380c90596 0x5340e241118882 0x53638086ad00b6) (w 0x1e1c1d183dd0b25 0x1b24266875303ce 0xda40ee8269050a 0x35220c5c57302ce))) (q (q (w 0x14a42c5856b0b72 0x1d4c4898a1f0f0e 0xda440786c9099a 0x341c0ce41e78ae6) (w 0x240430181e708da 0x33c3ed8125072a 0xe4432e86a30dce 0xb140c3866516ca)) (q (w 0x1dbc0a786fd0316 0x59c2b9814d02b6 0x344356811106d2 0x2fc448384410192) (w 0x534220814f139a 0x241c1b481670ae6 0x10cc4e640cf97e2 0x5340a780cf078e)))))) (q (q (q (q (q (w 0xda44838bf10e02 0x33e220857302ce 0x46c02181c90f7d 0xda42208573019e) (w 0x23ac63888cf136e 0x422021c125092e 0x33e03f849b01e6 0x5c009800d0155)) (q (w 0x4e0188180801b 0x2aa00bc0731939 0x38c05540d180d2 0x1b4055411181d2) (w 0x12244d4846300ee 0x1de0ba860c80db 0xd7a08dc3c10e55 0x536172812904ee))) (q (q (w 0x73a0c5c1750529 0x19120cec18702be 0x29d446241e792fe 0x9e41568c49030e) (w 0x1a4039878101ca 0x15b42fd839700b2 0x43213bca5511ca 0x368c0ea42b580e6)) (q (w 0x327c0bc83a383b2 0x33447180eb01d2 0x295447280d70202 0x184425388c51166) (w 0xab41498128876b 0x1a41ad4293854e 0xede0f08a55036a 0xedc10ac21503a1)))) (q (q (q (w 0x151c2f68716876f 0x238c26e85990fa6 0x6943c0835b04ee 0x231445983b7042a) (w 0x2aa10ac611094e 0x9cc13a81e90342 0x7a13bc7ff0522 0x67c0f940a38146)) (q (w 0xede18980a283e7 0x21ec473889704ee 0x129c46288b30386 0x8540f988630c22) (w 0x7520f9cd910ffe 0x7cc21c80ab00d2 0x11c1b888ee84ef 0x7441188249101a))) (q (q (w 0x1a403c8781022a 0x225c26d87d303aa 0x21ec52a88e50ffe 0x129c462801f0386) (w 0x9dc0f982150c22 0x11c14d8862808f 0xed43ff821503e6 0x3344668be4808f)) (q (w 0x5cc05588e3006e 0xab46a9827104f2 0x1ffc43185fb054e 0x7ce0af8a5511ca) (w 0xa14295856d07f5 0x5cc16c826711c6 0x2aa10ac15f02e2 0x50c08a81170136))))) (q (q (q (q (w 0x28c477409b8282 0x137c04d830b06e2 0x1f4c362874f08f6 0xb6413384db050a) (w 0x21ec47387ff112e 0x295447283970386 0xfe439a4141803e 0x185430b83c702b2)) (q (w 0x27243bf870708f6 0x1d343aa82990e9e 0x3341b48c7b04a6 0x5dc471852b0ada) (w 0x239c44b82150282 0x22cc1cb81c310f6 0x231400f8a5511ca 0x57c1da8611094e))) (q (q (w 0x72c0814141808e 0x22cc023814103e6 0xed430884a7118a 0x1cc1da8102808f) (w 0x2862023cc31008e 0xfdc19e87630d6a 0x15c40c784050aa2 0x3bc07280aa8283)) (q (w 0x566075848a81df 0x1acc5a941cb8bf6 0x136c069801d803a 0x7bc06c835908d6) (w 0x172c00f82af0442 0xe5c18982a5190e 0x2d6a0f9c18f0ae2 0x2314253810701ae)))) (q (q (q (w 0x63c18982a503e6 0x21ec47381cb10c6 0xe5c02385710386 0x29544728c311166) (w 0x23b20e5c98b11de 0x1724143828907da 0x6fc05041f384ce 0x34f437b812713fa)) (q (w 0x2d4c3328667074e 0x1b942af85ad03e6 0x26b432d87050ebe 0x1b5449380db01b2) (w 0x238c05182050da2 0x5041898267143a 0x15c44738897031e 0x21ac52a88e5072e))) (q (q (w 0x22cc4c588ef0396 0x70c43d80471862 0x2860bb860c808f 0x23aa051c17903a9) (w 0x1e40814047808e 0x11fc20b847c824f 0x5e614981d48283 0x6fe18a85ad1611)) (q (w 0x1d442c7816b0a75 0x7620b5c2e30b1e 0x68402581e902e2 0x6865db832c8097) (w 0x2aa0e5c0350301 0x86a0f9c7990756 0x8562da8b3b1456 0x32025c04b03a1))))))) (q (q (q (w 0x1284290421b8886 0x168c0b9854684a7 0x9de03980aa82e7 0xa6613c829380d2) (w 0xa6e17f81710bed 0xf2171c04711a9 0x1a7a01ec0c908d2 0x216400642ff82e2)) (q (w 0x26bc18183a4865b 0x12c13b81d8867b 0x10e434f82ed0492 0x264006404b82ee) (w 0x18a423084bc84ef 0x17fc27c85b285db 0xbfe17f841286b3 0x14244d183510019))) (q (q (w 0x6821a8c5ff0c46 0xe843c6800d0a06 0x8d400641a18a12 0x5c41ad423586ea) (w 0xd6e311867682e3 0xdd6255807f0219 0x1fc0eb838103b5 0x6a656f81a90752)) (q (w 0x75e0d3892b05c9 0x8541b0844d0019 0x13bc27c8ad90bce 0x434071829283b7) (w 0x2e6c326800c85cb 0x3618a12 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,93702598165064096694992915),(2,93694924242954495960981525),(3,1139510771820142646),(4,3568292112821534100119627774984186879459794973),(5,9408771809036131672116),(6,14631420108),(7,123708950937735),(8,163),(9,774709855079800873),(10,127008962437172),(11,123709353402408),(12,14496104464),(14,257513593650417501797993324549),(15,8322211925),(16,15101288661),(17,126032730542822310992363525),(19,16979255381),(21,589330793846625478553500041268),(23,118761551110277),(29,1720444882952609847),(30,8296317647994512029655755561279509),(31,1072094460589134904923127193636),(33,74961407157945844504109097),(34,2064508),(35,15033172055),(36,104465886683271),(37,1031413385646211112),(38,71939609626716073085943945),(39,113260906021007),(40,963883583378350223),(41,324018750575533299625196843059971100861293675057135622),(42,140203236565127),(43,7305658333200229924999),(48,999919526551462038),(49,15975335260535250034708),(51,38387195225417763256680495),(52,9195020328),(53,1031448571092902042),(54,609131789255689585358728773672),(56,136353871487108),(57,9195003944),(59,100614239846440),(60,9731907624),(62,1117003217700716560),(63,13490004008),(64,7379346223155702169641),(77,67102393526068135712702596),(80,125906362728488),(81,1031415583260844072),(83,106690655276233193636855816),(84,792729751416569992),(85,9798992004),(87,112711687086220),(89,923317647600320552),(91,3099219652964123844614),(93,1270064574820999191),(94,1139528367697166352),(95,8707894651364148551732),(96,9076816015442857910427),(99,250093206785087918140614320157),(102,3800484190580992712726),(103,118210990366760),(104,80273543823400),(105,1918587496001439842308),(119,12282159236),(122,20771297059784266967695996777220448297),(123,8523395679932774629508),(124,999917328065290387),(125,512560070679870683213390626860),(126,314470019275912664308439752745),(133,14497276040),(136,1237124),(137,1270064577035599899),(141,257522661627091298389806456873),(142,100609676443681),(144,9335092933427142566033),(146,1753174),(147,10067517480),(148,96768164429864),(150,1148554259790749748),(151,5839167565),(155,4021840609816753848364),(156,122606083825804),(160,188022327468054),(163,13023838200941087367185),(166,7932924201697253851176),(167,15089819494550180372486),(168,8523413693781125963953),(169,38387896246749454301323311),(170,17114603721),(171,14430052487),(172,16510279732),(173,14647097636781151133702),(174,15369674953),(177,959353042360229940),(178,257513593465923039463133675537),(180,13134536697924534214661),(181,37783433336941040000999469),(182,139104865788030),(183,462835200212988105709557064533191193427972),(184,95116883034152),(185,1139536614974136360),(186,90718635196456),(187,125905154768936),(188,9076622334266440745000),(189,9335115476716328812708),(190,1031427680707649588),(191,125905155432500),(192,774709854475821097),(193,1026915284114505769),(194,1026915284114505781),(197,103363018915880),(198,3210062261838185570311),(200,314465182133603519358027694100),(203,1035942826683719814),(204,136354543165644),(205,10847144907794660253702),(206,792708303892570149),(207,100617059360808),(208,9408979006507378294941),(209,127005338427432),(210,100616522227752),(211,127005875298344),(212,1040457422434017320),(213,139104865665236),(216,819750800901324841),(217,1035923583015108649),(218,1035927981531652230),(219,972888033719779368),(220,38388006918185803495940137),(221,118760745910405),(222,99135754568056224505733137),(223,14093884498193162969135),(224,33551455035463848864268334),(225,2040001),(227,3657725147760045242221036917539506038908461064),(228,2109610781212800345787967090106385),(229,887303695665373225),(230,106114751766568),(231,792724804889280552),(232,96768164659240),(233,16644112438),(234,91270472073256),(235,1071983719337091112),(236,96768030212136),(237,1148544913673740450),(239,3984960646211910934569),(241,89766579484054497595400233),(243,38387896273750158727315488),(244,102266259734690),(246,67103315912816914985099409),(247,3837386685926122905607),(248,114859759342613973703311405),(249,1031448024156020882),(250,15503982688),(252,139653413183653),(253,105016045478050),(255,1117016417143218380),(258,31133049917338539434254358),(260,1031444175261311109),(261,11363757328498919055401),(264,1108012517295775942),(265,1648378493358686257),(266,1148555909192614050),(268,115465919361883271307444302),(269,123709689569484),(270,74356538807131808749240464),(271,1139547607807819828),(272,31133049917342388060495894),(274,76473634906643487004221587),(275,1860056471401119795),(277,9372022455321329352886),(278,140202632142998),(279,17114833069),(281,71947000835518941093781409164471451652),(282,9408758316379996864657),(284,1012731670886960647221872500768),(285,63473212966837899587181743815665393708),(288,32038674262801896899411984),(289,32038895664264827462058000),(290,106114751782952),(291,97318524297256),(292,11879702568),(293,139100167577652),(294,1581213),(296,11879456808),(297,15101313237),(298,4095636594410358423596),(299,1581108),(301,37782842955551291916959760),(302,32946918338680239438708780),(303,860287595594170409),(304,15034146912),(305,8191178622027722571918),(311,123709353992325),(312,12282388532),(313,12550823988),(314,12013690932),(315,119860458823823),(317,9298023798846606377013),(318,314467903397401870129397424169),(319,7637807827212045525128),(321,11363464595622852853780),(325,65894316423338275531956356),(326,103366039732276),(327,12617924660),(328,11946721332),(329,9799016488),(330,12617809972),(332,100617327550504),(333,1139511322648936488),(334,8377402720568368475406257415856166),(336,309517654655852330344134361124),(337,3210048754887929675798),(338,103669226418631032005124134),(339,104465886920854),(340,4989943235028163120981304092057673),(343,38386604889082705694171191),(345,115464222261430136812830767),(346,14496604200),(347,309517049233599217014361079812),(348,15385156547615750807578),(349,732915817590613169029119287304),(351,1187975),(352,1000352269719158940293994381341),(353,8744788131264694026292),(354,3300654585889090928969156612836980741860638724),(355,14430101705),(360,1026935627428962436),(361,12617965620),(366,123709353541768),(368,16980123810),(369,15034138720),(370,14496751656),(371,3136275284443835736069),(372,869298643609600157),(373,12986944728737325260817),(374,1148541614736203933),(375,139100906020916),(376,11474428817081627369510),(377,16979828788),(378,1860096056034598999),(379,140204713115831),(380,1071986467646447789),(381,139101174251677),(382,103915459944500),(383,9408623192998012157992),(384,139100905775156),(386,824250550828695592),(387,9298023808194401632309),(390,8194355942810861777645007618179094),(392,89464347903048400192700433),(397,127005875388591),(398,16846069956),(399,876646),(400,14295834786),(401,1116972981668618372),(402,15101255878),(403,3416421),(405,8276094666464844360088008698380320),(406,8043708254428163350664),(407,1031444175731146949),(409,1117005969903427741),(412,102266460979345),(414,9408979006508854689949),(417,999917328064495688),(420,3579060206902842753046),(421,16710942784),(423,1843415),(424,9408979006508586254493),(425,125906363392052),(426,9298185948227756982471),(427,2150158273491089243907087965470759),(428,1148557008301645986),(429,140204712370228),(430,1126021967331893405),(431,102266460979240),(432,140204713033943),(434,314474552489409746191140593681),(435,76169411036720840517574803),(438,9298199470019674759340),(439,1031448572636536989),(440,140200551743650),(441,51177427936563469212387985891740778502),(442,15101141032),(445,123708817088645),(446,1148548762098712766),(451,1139528367697264668),(453,116561655931021),(454,1026932878649892996),(455,1031441426817859781),(457,11843381705806361255968),(463,15235252276),(465,8486322019207656554536),(470,127008962699471),(472,69823804979414295523401801),(473,963883583378350214),(475,2576128489249363496369355745583157),(478,96718751479049958212427805),(479,936843840786145422),(481,12986944728737727979552),(482,9408879935014238224577),(488,3099179116718851170310),(489,8032705744873831707113114852130845),(490,9150657026126594252839),(495,262472607657615617999122038813),(496,127008761110703),(497,123709353500805),(498,1646727),(499,15053020595190753755202),(501,17114603727),(503,15089914069593136472110),(504,11437373169107428777991),(507,3800484175735572308009),(512,38385793119740276307656724),(513,1843413),(514,255046176679795871702692831273),(516,15101239492),(525,4259615214474626482376950595803867541219426348),(526,107603732844947650472878148),(527,9335079439119793856599),(528,122105418783589787157012497),(529,631424986976031819071848169606),(530,127008962355252),(532,1013430322749137040),(533,11806353092076122742801),(535,8781663611061588770958),(540,11007057972),(542,116010758881332),(543,59487334344221021694586083048166318178),(544,3726625148993387438100),(546,1032507282617047744532183425065),(548,136352931922057),(549,119860593524838),(551,1144052852273717333),(554,1143983581094928469),(556,1860043277261791305),(562,14227914836),(568,17046683732),(579,1878056575655550996),(581,135252212367412),(582,11437553313092724973575),(583,16711868629),(585,2039991),(586,16711950551),(588,16711868617),(591,17047396478),(596,6936846558568276579038940359131208),(601,19647332230744382502076436),(602,123709957996745),(603,99135754586083817758990406),(605,33249260523574189116170278),(606,1126023616599310493),(611,5152286701149666042906178862850184),(612,9335083921280756629661),(620,7084410009701508677684),(622,5839167517),(625,122408425186410819356295234),(631,140203236532443),(632,1040457421293019302),(633,1135012671898640540),(634,123709353992393),(635,972894631594893445),(642,136354408882380),(644,140204712845519),(646,12986944724889437282336),(648,1117014767808077896),(654,3456788386828982334556920073784169579965382662),(658,139098758209588),(659,38385793097221177249865748),(662,1148555906574942260),(665,77076695575636734089691188),(666,67102135271651103778979985),(667,10537296012),(668,17114603703),(670,125909249400884),(671,1148557008099885213),(673,1950092727203307558),(676,125908578640077),(677,936861435589664925),(678,125907840344228),(680,108202661339699891323461673),(681,15101141175),(683,140201625485474),(684,127008962617540),(685,537304365056777746304146792510),(686,257522661627167865631792218134),(688,89464237222577361335427080),(690,130857387475110),(691,950370033166598281),(692,8707800064226497896581),(698,17114456257),(704,139104865755350),(705,314474553005990655441970348076),(706,115762653687054612489314391),(707,8707800064226833440901),(708,118209782268051),(712,1769687),(719,6510272597),(720,1121513418089037878),(728,11806488200064071442464),(729,1148557009710989474),(733,96718751479049957876768785),(734,2072801),(735,14295908438),(737,138552828133500),(738,3800484172986658922516),(739,38387121307833780555612201),(740,11363757335096324431892),(741,103064763508823717417771046),(744,1031427681042202664),(750,12617996332615961337863),(757,628941247698933842576762085512),(761,2576128491667288976621953020477446),(762,1040453574143320214),(768,851275997957562420),(774,12282265652),(780,1711436585125765173),(784,17114259508),(789,11946795060),(794,77078356160950272976724130),(795,3099219652963989602310),(799,1139514621251829812),(800,14647106643980540108804),(805,140202431127709),(807,125906027847732),(808,15235055668),(809,115758705980227952252215369),(810,74357719596934553090506952),(811,1148555359436914863),(812,118208037281844),(813,3481897),(815,1787965337157812228),(816,1135023666544517174),(817,15237235799160585879571),(819,1842008532686258180),(821,4685909891719199383574),(822,1139542110049198132),(823,14295826504),(824,801736402056486964),(825,3547445),(826,67102135280663800927461526),(828,16577429556),(829,138553968984161),(830,3481873),(831,8412688185643932762164),(832,262474118076930293647676858374),(833,14228578388),(834,14499618272979467206722),(835,959351393092788276),(836,3252501),(837,9408636703796895031348),(838,3252503),(839,136903493189684),(840,3350807),(841,1148557008099885108),(842,12617670708),(843,3350811),(844,127007821365345),(845,2109625638609076444636702149255176),(846,1144053407936053374),(848,3350821),(850,3252519),(851,136903760986196),(852,3350823),(855,16577232948),(856,139099228053556),(858,3547433),(859,16643784776),(860,14942340130748496445506),(861,15101231188),(863,1031444175261040773),(865,89464532510094128935411720),(867,314474552710815711071929016361),(870,136903627702419),(871,38387453524891682856165414),(873,4686022490505305563183),(876,3547447),(877,38386863053417298511839264),(878,1108012517094449353),(887,3547457),(890,14610384314611207356482),(897,3449161),(898,3481929),(899,3514697),(903,14610298737421724516418),(905,114360954527880),(907,115461003124883),(915,3449175),(920,243207025671061508),(927,257520848090832965900962103304),(928,3514721),(935,3383639),(940,13245230659421577183240),(943,3481959),(964,125909249663177),(966,9408978992213727133853),(969,136354073264332),(971,3416445),(972,125909182521477),(975,3137857),(976,136351724003460),(984,1491011),(1016,136902083592256),(1020,127008023060627),(1022,38387195256937462955900969),(1029,130857253478605),(1048,1540282755446136851),(1068,923334691171475592),(1096,14899454099),(1097,11806353092076257116189),(1098,972894628373119108),(1100,4685896380920115945494),(1103,1108005919353659542),(1106,136349240836228),(1117,2150158273491163044391432973639684),(1126,3136189716049103593478),(1151,14497013896),(1164,1540287703718486089),(1167,1720444885033271358),(1170,255044061059611549399232200712),(1171,3383607),(1174,14698610901),(1175,13023973324872827199510),(1176,1116968033194614833),(1177,8301953676907440742550),(1178,16846094549),(1179,139104060375253),(1181,17114521813),(1182,3383679),(1183,103364630306956),(1186,106115691282594),(1189,14563311688),(1191,14563409992),(1192,17114833084),(1194,2629941),(1197,3137889),(1198,38387453493361538668937248),(1200,1148544913472061602),(1203,1400652473018236964),(1205,3416405),(1207,2892097),(1208,1445708813008764960),(1209,240188780329896536974230421536),(1210,8523368657784919367830),(1214,14093884496543291547703),(1217,2629943),(1221,2089209),(1226,16711876791),(1228,139104060145843),(1229,262470492037476332793191841836),(1230,112710479200401),(1233,139102919516317),(1238,3416373),(1239,16980222140),(1243,14563328072),(1251,14497259667),(1252,3383655),(1254,15053020599039514230850),(1255,116010759012502),(1257,1139532766213980314),(1258,17114800344),(1259,140202833805520),(1263,118760745910417),(1264,11437553318590417354790),(1266,257511175503540295367743766536),(1268,76775054650753708889129102),(1270,972894631259349128),(1271,1540340480276619286),(1272,210562785665094),(1274,38387896201690914952200230),(1277,15101313225),(1278,1387141674270367780),(1281,1540300898059345990),(1285,1396149973036736550),(1286,1139514621251829917),(1290,3514711),(1294,11437553318590417379366),(1296,106115154329757),(1297,1589806406750928928),(1300,1071976571437711533),(1306,17114833125),(1307,106114684567709),(1315,139103590695076),(1317,229253879201812),(1322,2040039),(1328,1031448573777313925),(1330,12617752723),(1331,29319919505397767626555414),(1333,125908578640005),(1336,945853788819996819),(1337,1148553160883421371),(1339,1499272),(1341,16712122581),(1344,16711868599),(1346,14698381469),(1355,19647332212727234408218646),(1359,1396163717401862163),(1361,2040023),(1366,38388006954235494054682697),(1371,314470321470415540720478142508),(1381,2040033),(1388,140204511650014),(1403,16644235396),(1404,1013406682913538184),(1405,103365167259781),(1406,13208332683068834390054),(1411,1769655),(1412,1720444885033402430),(1413,9408947485158747242658),(1414,1950094376940470304),(1421,8412674679794329682077),(1424,1720444882952527919),(1432,1441255788969967664),(1434,13208337187768711176199),(1441,968378385771675814),(1443,210015244607582),(1444,519972560299795235629690440237428496515116),(1448,108312969494662),(1449,10920940888539839766533),(1453,1540287703248609302),(1455,113811265822860),(1457,11363649245956354228265),(1460,38387896201692564689485856),(1462,38387453479834795660148768),(1463,9335115446478148223133),(1467,8523368657784785150088),(1468,136354073288905),(1471,9408947493957592137926),(1474,4685896367176019271718),(1478,19647332235249081641074710),(1480,68916741666347340694356100),(1481,373896278838049340145084588064),(1482,1720444885033402462),(1483,1148556458747240655),(1484,112712559599761),(1485,17114833101),(1488,1067478469435760772),(1489,11437445232199360462895),(1491,14020088513050138124341),(1493,999888188255453334),(1495,16980590821),(1497,17114800353),(1500,14496702597),(1504,1769607),(1506,1724914395572043824),(1508,1139548160047677613),(1509,14698586308),(1511,227055460081686),(1515,10067517573),(1516,129757876101316),(1520,16980582629),(1523,15200585535083281694728),(1528,67),(1529,17114579119),(1532,118761551634565),(1535,1013423728363954326),(1542,17114456254),(1551,14093884498192558989367),(1552,15680200877151237996552),(1557,15101264077),(1560,2040009),(1561,115457101809195093984813111),(1562,1761493),(1564,1117016417277452492),(1565,139103590383803),(1567,11437553318590417354774),(1568,2695489),(1572,16711852215),(1573,762645420148287538240942415892),(1576,11806479192865823432736),(1589,1531279404348022804),(1594,1139548157497426082),(1598,100617059352726),(1599,139103724937380),(1603,12618144960200965808201),(1605,2040021),(1606,123709958062225),(1607,17114800341),(1609,1843401),(1617,15101313229),(1619,122060287959175),(1630,262470492037476332790507159556),(1631,1000352269719158943043713048608),(1637,267426484283635815526437519368),(1641,119687567288493311217205314),(1643,14295834757),(1646,1108016365720846471),(1647,117110270566547),(1662,17114603665),(1663,14020088513049668362285),(1666,14093884496544365289527),(1670,11363649248705133256724),(1672,2150158270771006118239627001348102),(1676,11363487112520941248532),(1681,140203236565190),(1683,140203236565158),(1694,14905446628856040955950),(1696,1540278906215915527),(1703,1139506374109274257),(1705,105015642783906),(1713,17114603736),(1716,123708548235399),(1723,74961592098329422049026198),(1725,136349911851093),(1726,1013429223639982165),(1730,136349911621717),(1732,140204377366732),(1759,21103746035594396545697033529974014005),(1761,136354543108305),(1765,14698127500)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4a21c0c5fd16fd 0x28a21d0c2490346 0x29cc4b0838106be 0x13bc2da85fd0a02) (w 0xe9657d828c8703 0x195a0bec2fd02f9 0x135c09b41398272 0x15412f43a78c66)) (q (w 0x99c105425f9a4e 0x8d607582348757 0x2e005806f0659 0x16d4277880b0019) (w 0xed62c38180865b 0x1862059c0890165 0x76a0eec1dd04ba 0x1fc4f641db8022))) (q (q (w 0xf341c880f88777 0xa4a07cc0590526 0x5360d3814d0b12 0x2c21e0c0f30205) (w 0x944058c85904ee 0x44170427780f2 0xf3e223800c85c3 0xf5e12888590162)) (q (w 0x1c3d743dd9346 0xa4c1e0400790de 0xfb630382ab04f2 0xfce09881150525) (w 0xf7207cc0f90781 0x354c62543dd80f2 0xfe600881eb05aa 0x34620b9c17316dd)))) (q (q (q (w 0x2bc00643fb807a 0x7b409e850b0256 0x28341818331012e 0x25e00889a301fe) (w 0x2641df850b04c5 0x26600880ff088e 0x145c057c2391399 0xfec4e640ff89d2)) (q (w 0x132c25f85ab156e 0xdbc009817a8257 0x18ec09a85e70716 0x268c5cc800c8027) (w 0xa1a04bc099012e 0x38413586630226 0xf341b5839b0cce 0x1a5c25f805f037a))) (q (q (w 0x26621d803d0d22 0x3861058b63026d 0x42a089c2690965 0x902085c6cd0526) (w 0x25740338b6d086a 0x12033c31309d2 0x5ee18983411306 0x2db43d4820f0a85)) (q (w 0xc4c27485af0c92 0x1b6401c851c83db 0x10643a2892f0e7e 0x10cc4ae832b156e) (w 0xfbc69e899b09c6 0x100416a83130226 0x65417886d28417 0x6561338ab71746))))) (q (q (q (q (w 0x1b9c4d6896b02dd 0xf5c3df8237068a 0x37c05a80010526 0x14bc0b9400184ce) (w 0x1b5206fc0110b2a 0x123401c80411842 0xe44d180008073 0x61b4831308ee)) (q (w 0x414f84870da1 0x23da000c31304ce 0x654480800101be 0x7b44e686a10d22) (w 0x44c16a820b041a 0x2a8c45189070802 0x618984bf0996 0xfc21987450655))) (q (q (w 0xb2c16a83ef1336 0xf428a8b20807f 0x1b6454b87050f52 0x12340c980390daa) (w 0xfc0f689cd029e 0x4234817b0502 0x2a8c451890708ee 0x618984bf0996)) (q (w 0xe60a583dd0f7d 0x1412020cab700cd 0xea430185f500da 0x19c2188b9280cf) (w 0x138c020890116ee 0x228c4838d3d1336 0xb5403f831304ce 0x4cc25c848280cf)))) (q (q (q (w 0x2e445bc803308c2 0xea40d48b77036e 0xa22036c07f0c06 0x1b643398a1d033a) (w 0x19245b687a90462 0x2adc0ca8d3d09c6 0xb2416a806d1202 0x228c48384010226)) (q (w 0x37e03f831304ce 0x1b403381951201 0x5ec16482d50596 0x44db88bd01be) (w 0x228c23384770072 0x625f84cb1546 0x14244d1833d0f25 0x2a8c4368001122a))) (q (q (w 0xc2c1f640018022 0xfe44cd406781e6 0x64437384e9135a 0x44c45189070682) (w 0x2adc0eb890080db 0x138c219895d0b52 0x1b416a8d3d1336 0x3cc30388a3120e)) (q (w 0x137c07c406d8226 0x1bb438187410a36 0x10ec11b83450dd2 0x37e03380970f7e) (w 0x1b207cc0110299 0x68448a806701be 0x12fc2658aa30002 0x10ec01e406d8022)))))) (q (q (q (q (q (w 0x1ba404b87030f7e 0x228c48383ef0682 0x10cc2d5895c807b 0x37c01e413389d2) (w 0x240409989cd00da 0x68448a806701f2 0x2a8c45189070002 0xfcc1e0403d8022)) (q (w 0x3cc1f68331141a 0xf445e40678022 0x2c43df403d9546 0x33c01e406d80fa) (w 0x60008aa30072 0x2de4118823700d9 0x16e4480403d9346 0x26bc2b68a0d0c6a))) (q (q (w 0x268c47b87930b36 0x442ff8a350a12 0x15dc243873c80db 0x138c21980410a36) (w 0xfbc69e899b0ed2 0x241c200811305aa 0x1f618982671146 0x1f40bd8281007d)) (q (w 0x132201fc8a3120e 0x15b430988f71792 0x441068a0d0da6 0x1d141098b0c80fb) (w 0x1efa058c51b12ba 0x37e218843b04ee 0x249c4b5800518d5 0x8dc1a286e50dce)))) (q (q (q (w 0x224414983d70f7e 0x15dc06f80b109be 0x1d9c3bc89a300fa 0x11dc01f81ed0d72) (w 0x228c48384cb097e 0x1b448a83130072 0x16033886d0002 0x15e201fc17b0801)) (q (w 0xfbc4cd87690082 0x228c48384cb097e 0xfc16582d504ce 0xf41a2403f88ee) (w 0x15e45d189270dca 0xfc0f686b90ece 0xd4413389150626 0x241c26584bf10da))) (q (q (w 0x22f400080391146 0x22f40678011000a 0x233a000caa3000a 0xe60008005986a) (w 0x423b86a70c11 0x12000c0390bf2 0x2a8c00087db099e 0xe626680048003)) (q (w 0x42a000c0011226 0x60008499093a 0x234a01ec54b0769 0x1a0c33086c713aa) (w 0x14353848f08ca 0x423b862f099a 0x1060088350807f 0xf61bc803d0a99))))) (q (q (q (q (w 0x19e467845b0b7d 0x3b423b8043020d 0xd418181808087 0x31fc2ca8bd90026) (w 0x119c489804311ee 0x55c0dd80aa8027 0x4c3fc849b01da 0x133c3ed803f0002)) (q (w 0x1412009c901000a 0x2ac4488115133a 0x1efc07682bf17ae 0x1f6c00085710392) (w 0x142348013099e 0x10c4db85908087 0x1bbc057404388ee 0xbac39f8745072a))) (q (q (w 0x1b621d805f0ae2 0x27344d687030131 0x13a437286e70dd2 0x25c3df806d01fe) (w 0x228c4838477052e 0x4c2b884cf0fb6 0x110447b8a35122a 0x244c0008043000a)) (q (w 0x44c6df406d807e 0x21b418980fd0802 0x132c25f88a300da 0x28d448a80130ae2) (w 0x10c002844111ee 0x1b601f89130002 0x18744d687050255 0x3f44fa86d10daa)))) (q (q (q (w 0x99c0c783131416 0x145c3df809710da 0x2454036814b0a32 0x15c422088f7146a) (w 0x244c45189070002 0x1426787db007e 0x18a036c0430026 0x10fc5a1876304ca)) (q (w 0x2db425d830b030e 0x8e2031c52b0ade 0x2adc4e68d0d12aa 0x1f626584bf0b56) (w 0x137c44885110155 0x8fc2e3807d00c6 0x21b404b87bf0296 0x166c01e88f70b8a))) (q (q (w 0xb1c5bc800d0376 0x10448a89a301da 0x10c03688bd136e 0x228c483800108ee) (w 0x133c3ed803f1226 0x1512000c013000a 0x2ebc2f38a470396 0x2a8c00040138b2a)) (q (w 0xfac651800c8003 0xfe03c80b2807b 0x106551834f11d5 0x133444340018002) (w 0xbea021c87710f6 0x91c05440638022 0x1f622788d280db 0x25e32d8705038d))))))) (q (q (q (q (q (q (w 0x1426780630fb5 0x23ac00088851226 0x426680668003 0x2a8c1a7847711d6) (w 0x18e5af87928003 0x2512033c01103d1 0x4451b40998022 0x2be00886008153)) (q (w 0x18fa058c01105d1 0x4458540b38022 0x3e60088670819f 0x1a2a07ec01118e9) (w 0x445b740ff8022 0x44e0088baa8217 0x354a095c0110d25 0x4433a41338022))) (q (q (w 0x53e0088534829b 0x353a0abc0110f19 0x44190416f8022 0x5ee0088a2082e7) (w 0x3da090c0110241 0x441b840f78022 0x64e00885668323 0x7ea0cac0110b65)) (q (w 0x4419c419d8022 0x6a600888948343 0x14ca0dbc0110a7d 0x442ab41bb8022) (w 0x72600882ba838f 0x12a04dc0110135 0x4417f404b8022 0x75e00883588397)))) (q (q (q (w 0x8520f4c01106bd 0x441c041ed8022 0x11dc26f83428023 0x82e170888483f7) (w 0x233a107c4db119d 0x13543ed4213899e 0x2dda120c913042b 0x227c4ba8b790326)) (q (w 0x1fe4301849b01da 0x26604c834c8327 0x91e15f8bd71149 0x26605481cd0131) (w 0xef20e6c49310bd 0x175c4fa426385ae 0x6e4481411b8236 0x169420641b990ce))) (q (q (w 0x328c6bb408f811e 0x2e6c6c481b684cb 0x55e0ab8950836f 0x2a143168207060d) (w 0x2ffa103c35d1b96 0x109c02842778662 0x7e40c2428193d2 0x82e1058912830b)) (q (w 0x2a404c82450161 0x2a62cf88ce8133 0x1b1431984d101c1 0x93410a40b18f2a) (w 0x15c422c8be681c3 0x2bdc0834245872e 0x2214070820a8513 0x82e149810281c3))))) (q (q (q (q (w 0x5ba093c1270f7d 0x63c08d429f898e 0x46e13383970ae2 0x91621d805f0489) (w 0x1cfa15dc9f10c85 0x233a163c3970ae2 0x25c413142e1899a 0x186c65e42e98292)) (q (w 0x2da41c984370196 0xb5c13182e90a4e 0x36418984e70292 0xbaa065c66b01b6) (w 0xf22131c14b1446 0x1b1437f828307a2 0x2872141c39708b2 0x1c22174c26712ce))) (q (q (w 0x1da42bb83c700a6 0xe44174819b0d52 0x57c14189010aca 0xd8c1c68531039e) (w 0x214218845d08e6 0x1c4c1eb822b0446 0xa7c0f2820d00da 0x9440b7803f00f2)) (q (w 0xa5c27382630f7e 0x35c00f831304ce 0x6ac33580db01b2 0x22f406587db1226) (w 0x237428988a3120e 0x2454070833b0002 0x287411b8680807f 0x1bbc36c8459068a)))) (q (q (q (w 0x52c17587450e76 0x2a1414983d70f7e 0xb2416a82cb14ca 0x36c18984e7007e) (w 0x22f406587db0cd6 0x446e88a3120e 0x31fa01fc91501c2 0x2f5c20f81e10302)) (q (w 0xbaa029c10302de 0x240402987bf028e 0x32c3ed803f04fa 0x228c45e866b01ae) (w 0xc4c46e84e7120e 0x244c0d5891501c2 0x244c0d581730002 0x36c05b403f8002))) (q (q (w 0x19cc33585c9050a 0x30cc26a87a90b3e 0x384133803f05b2 0xfe00088dd122a) (w 0x69c156829902f1 0xbac09340538c0a 0x245427384590e76 0x3ac0298901117a)) (q (w 0x21b400088dd01c2 0x337c105406d807e 0x10ec163412781d6 0x139c22c414780be) (w 0x245400088dd117a 0x130c28683e682f3 0x1b9439d823909a6 0x25bc215419b8292)))))) (q (q (q (q (q (w 0x31406e41cf85d6 0x11f42ec8399050e 0x1b9c10c89ad1406 0x1a1434680090eea) (w 0x134c1e984c30a1a 0x1d3c16b814909ce 0xdca004c19b127a 0xe6423d40c58e62)) (q (w 0x19cc00d8bcf018a 0x1d14377874f0b62 0xfc0cd81790012 0x1b416b88a3120e) (w 0x139c0708149117a 0x6e00088dd122a 0x23da02bc1af00ad 0x61c011832f058a))) (q (q (w 0x11cc158810f023e 0x2d422f82790186 0x9fc00d80570156 0x240430284dd119e) (w 0x8c418786b50e7a 0xc2c1408149068e 0x243a286ef1126 0x228c483819b02f2)) (q (w 0x1efc01f886d01d6 0x22f403682d7039e 0x245407088dd09ce 0x2aa00dc0010a26) (w 0x14bc108832f044a 0x1bc032859517b2 0xc2c140801b083e 0x243a286ef1126)))) (q (q (q (w 0x240430281cf0f7e 0x244c075819b02f2 0xb5c26e84d5119e 0x245427389071146) (w 0x237445e803f10da 0x38403685130002 0x6e03783228013 0x9ec12c885900c5)) (q (w 0xcc42f540239b96 0x38419d802280af 0x25408b813c8047 0x21c452813300ce) (w 0x15c0b78023010a 0x167c4678cdf0036 0x139c0e787bf01d6 0x22f401f886d122a))) (q (q (w 0x1b4289800111ba 0x15e00487db01c2 0x52c175823f014d 0x1efc041805f0876) (w 0x24542738121026a 0x1b445e803f10da 0xb6448988dd0592 0x1f6c00080e100ae)) (q (w 0x52c0a340638012 0x68419884c68107 0x4c408b816f0036 0x20c3df80eb14ca) (w 0xb6448980631202 0x243ed80570592 0x38428988bd00da 0x446e891509ce))))) (q (q (q (q (w 0x74a004c03f10da 0x15e004807f007e 0x1d3c222856f0951 0x1b9c1c984d30986) (w 0x524273842b0dca 0x277c3df406385ae 0x57447b806300db 0x241c26e88cf1296)) (q (w 0xee400088dd122a 0x3ac07080570012 0x41202bc03f10da 0x233c4a58cdf0892) (w 0x167c031c0eb0772 0x446e80570fb6 0x26004803f10da 0x19c3c982bd13a5))) (q (q (w 0x3f411785e3181a 0x2e6c3118951032a 0x1354489403f97e6 0x2562f280ce80af) (w 0x15c5cd8d89007d 0x10841a340578012 0xa053c2d918a2 0x9432080d516b6)) (q (w 0x1d3c4d685c913fa 0x29c37286e7124e 0x334c35c86890d4a 0xe27284e105b2) (w 0x18da012c07907ad 0x17244fe88310bba 0x1d1439d86730e9e 0x943df80030a36)))) (q (q (q (w 0x119c32580df09a2 0x22f400489071146 0x237416c80570fb6 0xe17080e10002) (w 0x17244fe80b70619 0x249c4d683f10756 0x99c65f86e50dce 0x134435c40a785b2)) (q (w 0x228c27084e5016b 0x244c0018467014e 0x21b400487db036e 0x446e80e100ae) (w 0x14dc12340b7920e 0xd243c980d70112 0x13043df80b5081e 0x192c05380b7039e))) (q (q (w 0x22f448388a308ce 0x6dc489800305b2 0x2446e80570fb6 0xb84070886d0002) (w 0x1f6c00481b71226 0x2244123400380ae 0x1bc0428022814f 0x3840db814b0f7e)) (q (w 0x1be00480570fb6 0x29c08a899d1b11 0xafc0378af7114a 0x1efc02b87db0012) (w 0x384001806f8296 0x15c3ed81270007 0x19f404980a4810b 0x10ac26f86eb0286)))))))) (q (q (q (q (q (q (q (w 0x17c21d823f039e 0x6c04480228127 0x337c04987bf046a 0xb6445e833501d6) (w 0x1f6c00181571226 0x384042800900ae 0x1bc00088dd0152 0xfc120400381c2)) (q (w 0xc25283bb1b12 0x1ec08640238012 0x8c063823f0f7e 0x21b413380e10fb6) (w 0xc0ae88f7094a 0x1d41bf83da8047 0x192c0838b7915ee 0xc25280090046))) (q (q (w 0x8e00088dd0152 0x2401182f70481 0x8c001846700c6 0xe00088dd0152) (w 0x23ac00b84a10511 0x1f6c489820f0013 0x26400188eb0b7a 0x1cc57b4017910a)) (q (w 0x23c04d4023820e 0x370c4eb403f8ad2 0x100c47540578942 0x30e428f40638006) (w 0x9bc01981991b96 0x44a019c4090942 0x1be280803d0232 0x241c45183b7122a)))) (q (q (q (w 0x136c3ed800311d6 0x7c4368017117a 0x446e8063119e 0x6d405188f680eb) (w 0x35c57b80e9019a 0x2fcc008890100ea 0x228c1db89150a02 0x2374483800311d6)) (q (w 0x21b400b88bd0002 0xa4a03ac063119e 0x136c3ed80751122 0x228c1db89150a02) (w 0x21b400b801f120e 0xc4758063119e 0xdd445e800111ba 0x2c1a00bc00311d6))) (q (q (w 0xc47580758942 0x29dc00b407b802e 0x15b43ac8afc810b 0x4cc03588f706d2) (w 0x17b44e782ab030e 0x1f6c08a80c30bc6 0x16403d88cf09ba 0x14c480839704f2)) (q (w 0x5c042829301ca 0x14e45e800111ba 0x14c255807f11fd 0x5e00188eb002e) (w 0x1a6a029c6410de9 0x664129406b872e 0x934442407b9856 0x241c4518915076e))))) (q (q (q (q (w 0x21b445e84db0fb6 0x237403188cf003e 0x15d413240858002 0x1c3a047c5010652) (w 0x1cb4262814109ae 0x1104064815b0466 0x24041e288f702ce 0x7c48388a3040a)) (q (w 0x99c45e818d05ce 0x237403188cf10da 0x26604280170002 0x1f6c04c80d7011d) (w 0x18c467801f09b6 0xc475800111ba 0x15c4035408f810a 0x17c11f890100d7))) (q (q (w 0x148c3df84ef0862 0x22142808cfd007a 0x21b4042808f007b 0x23ac00b800111ba) (w 0x233a042c8bd0006 0x446e84a109ba 0x233c03d800311d6 0x1f6c00088dd09ba)) (q (w 0x4d203dc00311d6 0x10b4055808b05f2 0x22442218143013a 0x9dc27f814d0b32) (w 0x221407a88f701d6 0xc475807b02f6 0x18c467801f010a 0x22f400b89010ae2)))) (q (q (q (w 0x2e9a047c00111ba 0x1e5c0978c8704ba 0xcfc37286e70e9e 0x5340f5808f0616) (w 0x8fc20784ff04ee 0xb6430a88a301ea 0x221400088dd003e 0xc475807b02f6)) (q (w 0x15c403188cf01d6 0x245445e80171202 0x23345ad408f810a 0x1bfc01b8a4b0e9e) (w 0x8241e588a50e02 0x11342cb803f06c6 0xe5c14b80610f26 0x237445e80170ae2))) (q (q (w 0x3ac00188eb0002 0xde03d8891010a 0x321c0df841b174d 0x24f422c8797025e) (w 0x7ac37286e70e9e 0x18541858133067e 0x8ea01fc01f05b2 0x1e9c18884c502c2)) (q (w 0xfd43968a150d6a 0x228c26f81991232 0x18c467801f0c2a 0x237445e80170ae2) (w 0x1ec0bd88850002 0x186042800311d6 0x23dc02f808f006d 0x8fc00f80f5007e)))))) (q (q (q (q (q (w 0x21403d817b110a 0x228c483800111ba 0x15c403188cf00c2 0x245448088bd002e) (w 0x337c00d82dc806f 0x23ac03d808501d6 0x96457c403f8006 0x22440a7801b010e)) (q (w 0x105412d406181d6 0x1e9c1b183c70c86 0x1ca450a840d0e0a 0x66448c80890b2e) (w 0x3d447b806109be 0x241c451803f119e 0x24542c089130c2a 0x21403d817b110a))) (q (q (w 0x15c400088dd072e 0x115c45e80171202 0xc47580370f7e 0x81c221828a806f) (w 0x128420480330a3e 0x1ec2c0808502f6 0xfe000800311d6 0x24cc0fe819d0269)) (q (w 0x1ec10885990b9e 0xfa404280eb0c0a 0x16dc00188eb0886 0xda40f14087806e) (w 0x532047c5730ac2 0xdc29783e1010e 0x21e04280eb00f6 0x26619f879f1611)))) (q (q (q (w 0x50c028804f09e1 0x19542d480990616 0x23c47b852f010e 0x181416c803f119e) (w 0x8fc45e805f006e 0x160448987bf01d6 0x1ec0bd88850002 0x245400188eb002e)) (q (w 0x1e5c1d3403f810a 0x2e5418a830f0f46 0x19c2d481eb0132 0x23dc29783e10caa) (w 0x87403188cf011e 0x185416c84df09fe 0x22f402f80370c0a 0x244c3df80eb047e))) (q (q (w 0x5ec44280010b02 0xc475801700f6 0x5e01f8085122a 0x267413d813b077d) (w 0x5ec03081990112 0x403d8581010a 0xc475801708ae 0x5c29c8084802f)) (q (w 0x23ac649800311d6 0x70c44040038006 0xde0e18888802f 0x21f201fc1c3110d) (w 0x70c43b404f8386 0x186172810680a3 0xc0c0094063894e 0x2d1a009c5950c7a))))) (q (q (q (q (w 0x1ee2be857f0ca6 0x4da042c4510019 0xacc48f86c3061e 0x1e5c3d38ba707fa) (w 0x1c9450a86ef0d6a 0x15c449284810e5a 0x21e30a82d9072e 0x13b42d5839d0575)) (q (w 0x295403188c88113 0x322c02840638006 0x18dc4fe408f8006 0xa04cc267050e) (w 0x1b1404c409b9916 0x19ac22c80d901b6 0x49427384d505b2 0x6140ec40998002))) (q (q (w 0x1edc03c8bd704a2 0x234439d8be105d6 0x19ac04c845901ae 0x26c46981cd09ce) (w 0x49452a8063011e 0x90a031c0030002 0x1ff40fb83170632 0xfdc12281df080a)) (q (w 0x139c001834b002e 0x70c2d08001024a 0xe240c040178006 0x17842a3854503f2) (w 0x295401f8a7b0b2a 0xc5c2c1403f8006 0xfc55683ab0236 0x265442b84590d8a)))) (q (q (q (w 0x70c2538017009e 0xdc273834b17e2 0x14400081250006 0x2d2200bc0630006) (w 0x163436284c1127a 0x139c5f882a116c6 0x59c16c8001024a 0xdc1348582806f)) (q (w 0x18545f8852b02d6 0x346201bc5ab0b5a 0x97432f80b10172 0x1344260870f03ba) (w 0x1d3c33987970c66 0x16c02e872d0e4a 0x139c5f880870902 0x16ac2d6861505b2))) (q (q (w 0x4941cb8aad006e 0x280a01bc5710002 0xfe0008125072e 0x2c43d3830f123d) (w 0x139c01f874f142a 0x2ab42d6861505b2 0x2e8201fc001024a 0x41449b8475005e)) (q (w 0x32c06b87d70026 0x2fc424988670cd6 0x49400b80630772 0x295447e84a70002) (w 0x2c1c0dc40138006 0x5c0318a550026 0x66a009c003094e 0x2fc400387c908b2))))))) (q (q (q (q (q (q (w 0x15c403d808304fa 0x3124000812509ce 0x130468840078006 0x1ca43af84d1166a) (w 0x176c13585ab1406 0x1c01b803f155a 0x15c41cb827d00f6 0x5c0318bf10026)) (q (w 0x1e000812509ce 0x2954464827d0399 0x18c00180070027 0x11c40008125002e) (w 0x1c4c58002800f 0x252c3088002800f 0x2b2c1714007800e 0x40018007002f))) (q (q (w 0x5c00081250b3e 0x86a000c0030002 0xf0c35c4003889a 0x52426984c309c6) (w 0x22c400f88ae800f 0x13f40f68ad8802f 0x12da017c32d0886 0x9201bccd308f2)) (q (w 0x12846b140258c96 0x11d41c7846e807f 0x5dc3288a46809f 0x3cc245405b8002) (w 0x4180863a80c7 0x1ec18082c280f7 0x33745a840838002 0x42c53285df0b72)))) (q (q (q (w 0x21e000807b0602 0x16e437282f507a9 0xb2405983bd0db6 0x23e000814909ce) (w 0x130c16d82cd01f5 0x2da43c9806709a6 0x18ec30986250c4e 0x21c3ed8149011e)) (q (w 0x109463f8bd90706 0x139c5f889010a5e 0x9f418f83130b2a 0x402d815d0cde) (w 0x1aac02c81c8810f 0xd4c3d084590206 0x139c00a89010ae2 0x21c436808f8002))) (q (q (w 0x16c0ae866f1916 0x16c645816c80b7 0x20c007405b824a 0x11bc49a8a6b0352) (w 0xb8c250804f08ea 0x87c442400f80b6 0x95c0228c35001e 0x17c4146400f8002)) (q (w 0x13e000830108de 0x16e00082ef1875 0x4025853d0611 0x194414a829104e6) (w 0x40bb800f0c5e 0x492041c00104ae 0x40b14087986a 0x13543ed82470133))))) (q (q (q (q (w 0xd9444c87bf01ae 0x3c04dc4e70626 0x7fc00640a3910a 0x11c25085490042) (w 0x95c04180870146 0x21641e740a38002 0x26405580650376 0x192c07f800b0222)) (q (w 0x8fc035400b8002 0x1ae21d806580be 0x852052c9270539 0x245403587bf0016) (w 0x29e0008257110a 0x2c6000817f14c1 0x2bdc45280990a59 0x97c2fe84230162))) (q (q (w 0x24042978d2300aa 0x95c14b800f014e 0x11dc1718915117a 0x21c02b800102ba) (w 0x3e0518083122a 0x18a02ac0010871 0x12202bc0010c0e 0x6940e881d5033a)) (q (w 0x57404788bc80c7 0x15c46e89150142 0x4007886d025a 0x20c03a82e28107) (w 0x3e007886d00ae 0x3e00784a70c22 0x63c10285db0ab9 0xa41e54075872e)))) (q (q (q (w 0x1bfc355805d038a 0x2ac03983a28053 0x52400382c080bb 0x2e641e78712800f) (w 0x20e000830102de 0x21e3778741000d 0x233c047c4cd0089 0x266412540a1801e)) (q (w 0x28e00085950602 0x28c3ed800f0425 0x17bc0be40a18142 0x112051c0010a7a) (w 0x282053c0a117c2 0x13543e740b19862 0x22bc46980130096 0x2a8c092800f00a2))) (q (q (w 0x2c42cf80011316 0x2845518125014e 0x2f045dc80aa80a3 0x29e00f81248143) (w 0x14400786bb1189 0x2d600082fc8163 0xa4205bc0010519 0x414740b98002)) (q (w 0x31e0008274818b 0x9ca064c00104e1 0x40bf40cb8002 0x3560008300819f) (w 0x2ba06ec0010915 0x431040af8002 0x396000862a81c3 0x1942059c0010165)))))) (q (q (q (q (q (w 0x432c40e98002 0x3d6000866c81e7 0x19fa07cc00101f1 0x434340fb8002) (w 0x34e00080d281fb 0x87a07fc0010d1d 0x41a9410b8002 0x44e000812a821f)) (q (w 0x1a5208cc00109b1 0x433c411b8002 0x48600086b0823f 0x562093c0010a49) (w 0x405f412b8002 0x560008014817f 0x1832015c0010055 0x421e412d8002))) (q (q (w 0x4de0008424825f 0x92a09dc00105e5 0x4357413d8002 0x53600081768283) (w 0xe7a0a7c00104ad 0x40ba41578002 0x476000811c82b3 0x1742025c0010095)) (q (w 0x4169415b8002 0x586000818a82bb 0xa6a0b1c0010395 0x40b841678002) (w 0x1de000807682d7 0xe920b6c0010c9d 0x41ad416f8002 0x7c02081248003)))) (q (q (q (w 0xb8a020c0510162 0x32c05c417184c2 0x17403481d903d2 0x5d60a6854f00aa) (w 0x35ea0b8c05102e1 0x5de55181f301e6 0x13ec65381970a3d 0x5dc2a78497064a)) (q (w 0x4fc04f80ae82ef 0x2440cc800d127e 0x45406185ed0f12 0x277c05580c70852) (w 0x12ac30880a31ad2 0x35ec048c7990222 0x2d4a04fc4ab0c22 0x135c15b87090d6a))) (q (q (w 0x17cc02c83cb08d6 0x7bc06b80d9020a 0x1d415285cb08f6 0x22f42b88397055e) (w 0xc4c0c78611120e 0x135c00e82b68147 0x172c23d85f308d6 0xe5c06d80d9054a)) (q (w 0x22411089070ae2 0x18540c784ad129e 0x494189809f0146 0x18440aa8914803b) (w 0x358c48a409f8956 0x35c03740a38c22 0x253c48a857100ea 0x1efa037c0a3095a))))) (q (q (q (q (w 0x275c646843100ca 0x184445e89150a02 0x28e0c780a480cb 0x27c0378d7d00c9) (w 0x5dc0928051003a 0x2c4020817502e2 0x745658884803b 0x14a00ec14f02e2)) (q (w 0x22418980a30052 0x1d41cb818f0c2a 0x7d447240418ae2 0x19a029c01d00a2) (w 0x3c09b802b0b72 0x49402d84951202 0xae022801f0b2a 0x227c07b80cf0d7d))) (q (q (w 0xeb424b80ed09f6 0x57c05b405b8c06 0x125402d890080cb 0x2b2c0258d7a80b7) (w 0x2bdc53880aa8097 0x10ba037c5e50bc6 0x13fc2db809d075e 0x16e40d6804c8113)) (q (w 0x2bdc03780af0206 0x156420580bf026a 0x2404297844b0b2e 0x177c2f184bd1596) (w 0x2240b6806e809b 0x2b2c48085e5009a 0x2bc0608130809b 0x3c32a85b900ce)))) (q (q (q (w 0xa8a007c1370a5e 0x6c4111814301ae 0x158c1c88427030e 0x16dc27f82110112) (w 0x14bc048804d001e 0x12c01789150626 0x35ec02d8acb1202 0x2c4015805b024a)) (q (w 0x22140298acb003a 0x3e029814f1596 0x3c4318acb10d9 0x2843df400f80a2) (w 0x1a5c05d8c3e803b 0xf9c13682cf0572 0x32c033402b9336 0x12e56588bc805f))) (q (q (w 0x53408780550155 0x56c0a68063001e 0x1e8406e404d801e 0x1460078607021e) (w 0x14e05684470109 0x23740078a8100a1 0x372028c00f0926 0xa9c0d984f300de)) (q (w 0x39408181330092 0x5406487a1018a 0x43c013833b009a 0x38448a4015801e) (w 0x14400a80b0804f 0x221200ac00f0926 0x124c00a804d829e 0x1b74006400f801e))))))))) (q (q (q (q (q (q (q (w 0x5640688102802b 0x146076812101e6 0x2c6a002c0050249 0x2e202ac00f01aa) (w 0x2cc062405b82b2 0x59c09982a7033e 0x1fc08440638192 0x5445bb406f8936)) (q (w 0x56402e81d901d2 0x1bc07880e700e2 0x1b2037c49b00fe 0x3b424d886d0b76) (w 0xe440fd822680db 0x1b9449380a313c2 0x64c480818f00da 0xee4475886d0626))) (q (q (w 0x64c480406d80de 0x23dc037806d0ade 0x144047406d801e 0x268c04140519b0a) (w 0x23c037c0f30036 0x63c0b287bf0107 0x6f2042c86d0626 0x19ea047c5bb1882)) (q (w 0x119c042890100de 0x23dc1b4808f0f7e 0x1a037c00f10da 0x3612003c6e70e7a) (w 0x1f6a037c05100de 0x1efc03781490106 0xda44368051011e 0x2aa028c00f11ee)))) (q (q (q (w 0x49c0b081570762 0x240433d857301aa 0x1a6400788f70ada 0x119c028856d1202) (w 0x1b445e800f11ee 0xea002c8eb000a 0x221201dc51b12b6 0x1646e8057000a)) (q (w 0x14608d81610155 0x16551814f0009 0x49202bc18f0d9d 0x3c47b4005800a) (w 0x1c4c059805080db 0x10c43df841f057e 0x116439d851b05d6 0x22140a48173117a))) (q (q (w 0x14273813b0fb6 0x11400f88cf001e 0xd54006406f800a 0x1fc1dd8b7907b2) (w 0xbac00e4083801e 0x24b404188bd138e 0x1e9c2c28741003b 0x18bc00284e71866)) (q (w 0x1bc442859f119e 0x32c062406f800a 0xe840b580b300ce 0x95420783b28107) (w 0x68c2dc823d0aca 0xec4ae8973041a 0x22f421d82c90166 0x1a403f87bf00a2))))) (q (q (q (q (w 0x5241898083083e 0x4ec3ed88851202 0x1403784e708ee 0x7c02288cf001e) (w 0xbc07c403b800a 0x1efa017c3a102d6 0x7403c894b05d6 0x1d0410a8467005e)) (q (w 0x22144808c1f0f4e 0x76317800509ce 0x74041c59f08c9 0x76037803b000a) (w 0x21b403b80ef00c5 0x11ba01dc01d008a 0x67c153830b0ab6 0xc12031c12f09ce))) (q (q (w 0x46415e82a701fa 0x3bc031806701f2 0x32403b815d01ca 0x752031c86d05c2) (w 0xab43d0815900e6 0x18c48081a70c0a 0x1401d886d0192 0x67c63e401d803a)) (q (w 0x18e645801c8077 0x174c09480f50c71 0x146c12880790862 0xe1c1758149017a) (w 0x252c22c813d0e76 0x182c30885df0bca 0x18c2e1846510ee 0x11dc00e80a709ce)))) (q (q (q (w 0x27bc5c8406f800a 0x50407d815901ae 0x183c00785e500fe 0x1a5c05d4077895e) (w 0x12041f382cf0572 0x321c67f85ab156e 0x231c4658aad072e 0x1dc2cf88af08ca)) (q (w 0x1e943cb872709a2 0x139c60f84d50f46 0x3c14b87b10c2a 0x1dc2cf887680ef) (w 0x1bc00e8063000a 0x1e626681cc80ef 0x74037807700c6 0x18e2f1846e803b))) (q (q (w 0x13c037c59d0305 0x13e0078bf9126e 0x17b422e83770029 0x2404031846f08ea) (w 0x16ac16d83de802b 0x15c5c286db0b5a 0x524189818f0ade 0x129402787db002a)) (q (w 0x5600788f7120e 0x1ec05b816f00dd 0x35402a85e90be2 0x17c4032404f801e) (w 0xd8c2c584730a76 0x184c2eb841d0c76 0x134c1c988ba80ab 0x5a41648341171a)))))) (q (q (q (q (q (w 0x17642eb861b00aa 0xc9c0a485730626 0x21c3d34007800e 0x1f6c003897d0f52) (w 0x139c00a88bd009e 0x3c00288f7120e 0x14c11482a8800f 0x3242398bcb0bc6)) (q (w 0x23dc0a387bf049e 0x3c45e815d0166 0x5418d8900802b 0xd4018802d19ae) (w 0x4b407280b30306 0x21b4064811d02ba 0x2fc40228885000e 0x3c002801d09ce))) (q (q (w 0x1e002801f119e 0xd423985e30255 0x32409680e50306 0x3c002809b10da) (w 0x1e003801d110a 0x1e00380a90009 0x47c53d40159916 0x80427b81828063)) (q (w 0x29ec07f80310bc6 0x5a018c00f0946 0x11dc0538c310026 0xd942578018802f) (w 0x5400b80790772 0x66002801d000e 0x642668013115d 0x1c00e8005002e)))) (q (q (q (w 0x42c0214013802a 0x53c00380150026 0x1c0238004800f 0x142508060800b) (w 0x4e5658004800f 0x1200ac00f11ee 0xaa00bc125069e 0x1c042c786d9098a)) (q (w 0x1641e58ccb0e12 0xe5c06680d70206 0xda4091852b02a6 0x7c00a861509ae) (w 0x34200cc017055e 0x58457b81030236 0x3c124836c803b 0x35c01d886c806b))) (q (q (w 0xd448080cd0032 0x12c00e80af016a 0x2fc400a800506ea 0x221423b81ab120e) (w 0x5c00388cf029e 0x1c467801f1af6 0x2d401a4019802e 0x24046bd801d015e)) (q (w 0x7c00c86b70ada 0x144c00388cf0356 0x5c23b8015000a 0x3941b380fc800f) (w 0x6602d80510156 0x5bc05b82030305 0x1200ec00f026a 0x27ea00fc4770b02))))) (q (q (q (q (w 0xd600284f50332 0x24c448f82c91789 0x17c416e84df003a 0x2bdc16880ab0a3e) (w 0x2214019840908de 0x1425089c7029e 0xf8c57b4033801e 0x5143df801b05ba)) (q (w 0xb7c30a800516d2 0x147a01dc14f110a 0x1f6c001803b09be 0x8401a89c70066) (w 0x7c02280050942 0x22141898017000e 0x2cc45324003829e 0x4143df8449047e))) (q (q (w 0x6641bd8af713be 0x1f6c0a78885096a 0x137c25a402188a6 0x7c02286150c8e) (w 0x21b40a788850626 0x1445e8453002e 0x1ea437780208067 0x144c45e894f0066)) (q (w 0x53c4428313000a 0x2aa010c00710da 0x19c04583330112 0x22440988135022e) (w 0x13ac0e0820d015e 0x143238d0509be 0x135c15787db0626 0x8402089010c2a)))) (q (q (q (w 0xc467814f110a 0x7c022890710da 0xce4518017000e 0xac069818916a5) (w 0x2a7c63584c51a82 0x25ac3cb872703e2 0x1e9437786d90d6a 0x135c01987a90f46)) (q (w 0x241c0108573055e 0x11400a86151146 0x53c4428313003e 0x1c4368003119e) (w 0xc46784db002e 0x5c00f804510da 0x8620180048007 0x13ac38183570795))) (q (q (w 0x79c32382170dd2 0x502015c9e5068a 0x1241558081005a 0x1e7c015402d8192) (w 0x8fc016830b068a 0x16408e82970f7e 0x6c38b8d7a8057 0x15cc1b484d70056)) (q (w 0x3ac025812f0206 0xc01088cf0aa6 0x221400f80450c2a 0x5c00a8005029e) (w 0x72001c907000e 0xa002cb1b0be2 0x8c08640038026 0x41c15a8070800f))))))) (q (q (q (q (q (w 0x3428381128027 0x565cd822f038e 0x5e4898003122a 0x4a00dc8dd0072) (w 0x237400d88eb092e 0x38c0ac805c8027 0x1fc1f2810315ee 0x264105401d8a9e)) (q (w 0x299c26f8094803f 0x9406f87bf0296 0x192c0b1833703c2 0x2bdc02d8003122a) (w 0x12c445e801f01ae 0xe5c23b8513000e 0x1e009801d117a 0x35c280822d02c5))) (q (q (w 0x23ac20188cf019a 0x2454009806d000e 0x1e001801d117a 0x1c3ed84d50011) (w 0x1c3ed820f002e 0x1e0018027002e 0x1a40d48101003d 0x62004c02f00e6)) (q (w 0x1a408880ab018e 0x30d433d401380e6 0x76c47585b506c2 0x1c480891511ba) (w 0x2448040178006 0x2bdc0814009800e 0x5ac03380cb00b6 0x245400a80130742)))) (q (q (q (w 0x2419d80071202 0x1c00b80830006 0x1c00889008013 0xc00488eb122a) (w 0x26001849e800f 0x2a8c004869d00f9 0xc0038acb11de 0x2452003c0071316)) (q (w 0x1c02640098006 0x53c00180070fe2 0x234c0188914800f 0x4600380031182) (w 0x4e4678c31115d 0x4e00981731179 0x275200bc21511d5 0x4600880131296))) (q (q (w 0x24a009c00308e1 0x52c16480b50322 0x3c0024019800e 0x2bdc00c8005800e) (w 0xc7409c401d8772 0xe1404680af0032 0x192c1dc800d000a 0x1bac1be80968033)) (q (w 0xb2405a842b0322 0x7400c850f000a 0x1ac48085fd0b6a 0x17c21d823f0ae6) (w 0x23ac47b886d024a 0x2c647893b0f7e 0x1600780070772 0x540228c8f002d))))) (q (q (q (w 0x3840098011000a 0x323c02640058026 0x2462002c0050026 0x28540148641006e) (w 0xe5c3b089c90e0e 0x275435380750aa2 0x223c46588d3119e 0x11940c788c70ada)) (q (w 0x7340078003000e 0x4400288cf118a 0xfc5d988ce800b 0x23aa002c0050026) (w 0x14475859f0036 0x2445e81550017 0x328c5cb800c8023 0x2c27c800105da))) (q (q (w 0x244a000c00f0012 0x46bd400d83ae 0x14004800b001a 0x401e88dc8003) (w 0x2c004886d0022 0x240058539000e 0x2382003caa30003 0x14001800708aa)) (q (w 0x44c5800311de 0xc56580008007 0x29e 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  intro h12 h15 h28 h41 h44 h46 h58 h59 h64 h74 h76 h79 h80 h92 h116 h120 h122 h128 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4002,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1107 85),(R u46 (R u37 Z1913 37) 46),(R u121 Z3038 121)⟩,⟨⟨Z190,Z4073,Z190,Z190⟩,Z1305,(R (R Z2195 u44 44) u59 59),Z3401⟩,⟨⟨(R u76 Z600 76),(R Z4151 u60 60),(R u76 Z600 76),(R u76 Z600 76)⟩,Z1545,(R u79 Z2418 79),Z3653⟩,⟨Z930,Z1754,(R u37 (R u21 Z2720 21) 37),Z3835⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4021,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1159 85),(R u101 Z1987 101),Z3129⟩,⟨⟨(R Z349 u69 69),Z4090,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1365 u28 28) u59 59),(R u76 Z2262 76),Z3496⟩,⟨(R Z669 u69 69),Z1584,(R (R (R Z2484 u80 80) u110 110) u128 128),Z3715⟩,⟨Z968,Z1788,Z2796,Z3881⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4038,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1205 u56 56),Z2044,Z3231⟩,⟨⟨(R u65 Z450 65),Z4113,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1487 85),(R u46 Z2332 46),Z3525⟩,⟨(R (R u79 Z773 79) u80 80),(R (R Z1629 u28 28) u64 64),(R Z2567 u58 58),Z3762⟩,⟨(R Z1010 u28 28),Z1825,Z2850,Z3916⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4055,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u120 Z1228 120),(R u121 Z2102 121),Z3322⟩,⟨⟨(R (R Z537 u12 12) u15 15),Z4132,(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,Z1517,Z2383,Z3604⟩,⟨Z894,(R u101 (R u65 Z1704 65) 101),(R Z2641 u116 116),Z3791⟩,⟨(R u85 Z1060 85),(R u37 Z1876 37),(R u121 Z2936 121),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4007,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1111 85),(R u101 Z1937 101),(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨⟨Z288,Z4078,Z288,Z288⟩,(R (R Z1312 u28 28) u58 58),Z2220,Z3415⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u92 92),(R Z4157 u60 60),(R (R u76 (R Z615 u74 74) 76) u92 92),(R (R u76 (R Z615 u74 74) 76) u92 92)⟩,Z1550,Z2425,Z3660⟩,⟨Z941,Z1758,(R u101 (R u85 Z2746 85) 101),Z3861⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4025,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1169 85),(R u101 Z1998 101),(R u121 Z3143 121)⟩,⟨⟨(R Z400 u80 80),Z4100,(R Z400 u80 80),(R Z400 u80 80)⟩,(R Z1389 u92 92),Z2266,Z3506⟩,⟨Z692,(R u79 Z1589 79),Z2488,Z3721⟩,⟨Z972,Z1799,Z2806,Z3886⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4042,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u120 Z1215 120),Z2048,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z469,Z4117,Z469,Z469⟩,Z1500,(R u46 Z2339 46),Z3568⟩,⟨Z793,Z1634,(R (R Z2591 u116 116) u122 122),Z3773⟩,⟨(R Z1015 u28 28),(R Z1840 u44 44),(R u120 Z2895 120),Z3945⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4059,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u57 Z1242 57),(R u46 Z2135 46),Z3328⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4136,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,Z1529,Z2390,Z3616⟩,⟨Z899,Z1726,(R Z2645 u116 116),Z3800⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1889 101),(R u121 Z2940 121),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4013,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1131 21),(R u37 Z1959 37),(R (R (R (R Z3104 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨(R Z296 u69 69),Z4082,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R (R Z1338 u74 74) u92 92) u122 122),(R u76 Z2253 76),Z3430⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z4161,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,Z1558,Z2429,Z3666⟩,⟨Z946,Z1765,(R Z2776 u56 56),Z3871⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4029,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1182,Z2011,(R u46 Z3166 46)⟩,⟨⟨(R Z404 u80 80),Z4104,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1393,Z2270,Z3512⟩,⟨(R (R (R Z720 u74 74) u80 80) u110 110),(R u79 Z1596 79),Z2541,Z3746⟩,⟨Z983,Z1811,(R Z2829 u56 56),Z3904⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4047 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1219,(R u120 Z2053 120),(R Z3260 u128 128)⟩,⟨⟨Z479,Z4122,Z479,Z479⟩,Z1506,(R u46 Z2343 46),Z3574⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R Z1657 u80 80) u92 92) u128 128),Z2600,Z3778⟩,⟨(R (R Z1037 u92 92) u116 116),Z1845,(R (R u120 Z2909 120) u128 128),Z3951⟩⟩,⟨⟨⟨Z180,Z4064,Z180,Z180⟩,(R u121 Z1265 121),(R (R Z2167 u74 74) u122 122),Z3338⟩,⟨⟨(R u76 Z547 76),Z4141,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1536,Z2409,Z3620⟩,⟨Z920,Z1732,Z2657,Z3816⟩,⟨(R u21 Z1080 21),(R u101 Z1901 101),(R u121 Z2944 121),Z3993⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4017,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1144 21),(R u37 Z1970 37),(R u57 Z3112 57)⟩,⟨⟨(R u79 Z335 79),Z4086,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1355,Z2257,Z3452⟩,⟨(R u79 Z648 79),Z1571,(R u46 Z2450 46),Z3707⟩,⟨Z957,Z1774,(R u120 Z2792 120),Z3875⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4034,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1193,Z2024,(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨⟨(R u1 Z414 1),Z4108,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1470,(R u101 Z2317 101),Z3519⟩,⟨(R u79 Z763 79),Z1601,(R Z2562 u58 58),Z3757⟩,⟨Z990,Z1818,(R u120 Z2839 120),Z3908⟩⟩,⟨⟨⟨Z141,Z4051,Z141,Z141⟩,(R u120 Z1224 120),Z2059,Z3317⟩,⟨⟨Z528,Z4126,Z528,Z528⟩,Z1513,(R u46 Z2347 46),Z3579⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R u1 Z1678 1) 37),(R Z2615 u59 59),Z3784⟩,⟨(R (R Z1041 u92 92) u116 116),(R Z1869 u116 116),(R u57 Z2925 57),Z3955⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4069,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u121 Z1277 121),Z2188,Z3351⟩,⟨⟨Z554,Z4146,Z554,Z554⟩,Z1541,Z2414,Z3642⟩,⟨Z925,Z1750,(R (R Z2672 u56 56) u60 60),Z3824⟩,⟨(R u85 Z1103 85),(R u46 (R u37 Z1907 37) 46),(R u121 Z3028 121),Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4003,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1108 85),(R u37 Z1915 37),(R u121 Z3039 121)⟩,⟨⟨Z247,Z4074,Z247,Z247⟩,(R Z1309 u28 28),Z2217,Z3403⟩,⟨⟨(R (R (R u76 (R Z612 u74 74) 76) u80 80) u92 92),Z4152,(R (R (R u76 (R Z612 u74 74) 76) u80 80) u92 92),(R (R (R u76 (R Z612 u74 74) 76) u80 80) u92 92)⟩,Z1546,Z2420,Z3654⟩,⟨Z932,Z1755,(R u101 (R u85 Z2736 85) 101),Z3840⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4022,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1166 85),(R u101 Z1995 101),(R u121 Z3132 121)⟩,⟨⟨Z370,(R Z4097 u60 60),Z370,Z370⟩,(R (R Z1366 u28 28) u59 59),Z2263,Z3500⟩,⟨Z671,(R u79 Z1585 79),(R (R (R Z2485 u80 80) u110 110) u128 128),Z3716⟩,⟨Z969,Z1791,Z2797,Z3882⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4039,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1206 u56 56),(R u120 Z2045 120),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z455 u74 74),Z4114,(R Z455 u74 74),(R Z455 u74 74)⟩,(R u85 Z1490 85),(R u46 Z2333 46),Z3545⟩,⟨(R (R u79 Z775 79) u80 80),(R Z1630 u64 64),Z2586,Z3763⟩,⟨(R Z1011 u28 28),Z1830,Z2851,Z3941⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4056,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1229,(R u121 Z2106 121),Z3323⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4133,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,Z1518,Z2385,Z3613⟩,⟨Z896,Z1712,(R Z2642 u116 116),Z3792⟩,⟨(R u85 Z1064 85),(R u37 Z1879 37),(R u121 Z2937 121),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4008,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1112 85),(R u101 Z1938 101),(R (R (R (R Z3100 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨Z290,Z4079,Z290,Z290⟩,(R (R Z1314 u28 28) u58 58),Z2221,Z3424⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u92 92),Z4158,(R (R (R u76 Z616 76) u80 80) u92 92),(R (R (R u76 Z616 76) u80 80) u92 92)⟩,Z1553,(R u79 Z2426 79),Z3661⟩,⟨Z943,Z1760,Z2753,Z3866⟩⟩,⟨⟨⟨Z61,Z4026,Z61,Z61⟩,(R u85 Z1170 85),(R u101 Z1999 101),(R u121 Z3144 121)⟩,⟨⟨(R Z401 u80 80),Z4101,(R Z401 u80 80),(R Z401 u80 80)⟩,(R Z1390 u92 92),(R u76 Z2267 76),Z3508⟩,⟨Z705,(R u79 Z1591 79),(R u57 Z2490 57),Z3722⟩,⟨Z980,Z1800,Z2823,Z3899⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4043,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1216,(R u120 Z2049 120),(R Z3237 u59 59)⟩,⟨⟨Z476,Z4118,Z476,Z476⟩,Z1501,(R u46 Z2340 46),Z3569⟩,⟨Z797,(R (R Z1654 u92 92) u128 128),(R Z2592 u122 122),Z3774⟩,⟨Z1018,(R Z1842 u44 44),(R (R u120 (R Z2906 u116 116) 120) u128 128),Z3946⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4060,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u57 Z1245 57),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3333⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4138 u60 60),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,Z1530,Z2394,Z3617⟩,⟨Z901,Z1727,Z2646,Z3810⟩,⟨Z1076,(R u101 Z1892 101),(R u121 Z2941 121),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4014,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1133 21),(R u37 Z1960 37),Z3105⟩,⟨⟨Z300,Z4083,Z300,Z300⟩,(R (R Z1339 u74 74) u122 122),Z2254,Z3441⟩,⟨⟨(R (R Z642 u5 5) u15 15),(R Z4165 u60 60),(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,Z1560,Z2435,Z3668⟩,⟨Z953,Z1770,(R Z2777 u56 56),Z3872⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4031 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1187,Z2016,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z405 u80 80),Z4105,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u21 Z1449 21),(R u46 (R u37 Z2278 37) 46),Z3514⟩,⟨(R (R Z722 u74 74) u110 110),Z1597,Z2548,Z3749⟩,⟨Z985,Z1813,(R Z2830 u56 56),Z3905⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4048,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u120 Z1221 120),(R u120 Z2054 120),(R Z3261 u128 128)⟩,⟨⟨(R Z480 u12 12),Z4123,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1507,(R u46 Z2344 46),Z3575⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z1658 u80 80) u92 92) u128 128),Z2604,Z3780⟩,⟨(R Z1038 u116 116),Z1855,(R (R u120 (R Z2910 u116 116) 120) u128 128),Z3952⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4066,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u121 Z1268 121),(R (R (R Z2168 u74 74) u110 110) u122 122),Z3339⟩,⟨⟨(R u76 Z548 76),Z4142,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1537,Z2411,Z3632⟩,⟨Z922,Z1735,Z2663,Z3817⟩,⟨(R u21 Z1081 21),(R u101 (R Z1904 u69 69) 101),(R (R u121 Z2945 121) u122 122),Z3994⟩⟩⟩,⟨⟨⟨⟨Z35,Z4018,Z35,Z35⟩,(R u85 Z1156 85),(R u37 Z1972 37),(R u57 Z3117 57)⟩,⟨⟨(R u79 Z343 79),Z4087,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1358,(R u76 Z2258 76),Z3471⟩,⟨Z651,Z1580,(R (R Z2460 u44 44) u64 64),Z3708⟩,⟨Z959,Z1775,(R u120 Z2793 120),Z3876⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4035,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1194,Z2029,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨(R u1 Z417 1),Z4109,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1475 85),(R u101 Z2320 101),Z3521⟩,⟨(R u79 Z765 79),Z1606,(R Z2563 u58 58),Z3758⟩,⟨Z992,Z1819,(R u120 Z2840 120),Z3910⟩⟩,⟨⟨⟨Z151,Z4052,Z151,Z151⟩,Z1225,(R u121 Z2093 121),Z3318⟩,⟨⟨Z532,Z4128,Z532,Z532⟩,Z1514,(R u46 Z2348 46),Z3591⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R u65 Z1692 65) 101),(R Z2616 u59 59),Z3786⟩,⟨(R u21 Z1044 21),(R Z1870 u116 116),(R u57 Z2927 57),(R Z3958 u60 60)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4070,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1288,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3359⟩,⟨⟨(R u79 Z555 79),Z4147,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1542,(R u79 Z2415 79),Z3645⟩,⟨Z926,Z1751,(R u37 (R u21 Z2710 21) 37),Z3825⟩,⟨(R u85 Z1104 85),(R u37 Z1908 37),(R u121 Z3029 121),Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4004,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1109 85),(R u101 Z1932 101),(R u121 Z3040 121)⟩,⟨⟨Z284,(R Z4076 u60 60),Z284,Z284⟩,(R (R Z1310 u28 28) u58 58),Z2218,Z3410⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u80 80),Z4153,(R (R u76 (R Z613 u74 74) 76) u80 80),(R (R u76 (R Z613 u74 74) 76) u80 80)⟩,Z1547,(R u79 Z2421 79),Z3656⟩,⟨Z934,Z1756,(R u101 (R u85 Z2742 85) 101),Z3841⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4023,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1167 85),(R u101 Z1996 101),(R u121 Z3137 121)⟩,⟨⟨Z378,(R Z4098 u60 60),Z378,Z378⟩,(R Z1367 u59 59),(R u76 Z2264 76),Z3501⟩,⟨(R u46 Z681 46),(R u79 Z1587 79),(R (R Z2486 u80 80) u128 128),Z3718⟩,⟨Z970,Z1796,Z2798,Z3883⟩⟩,⟨⟨⟨Z113,Z4040,Z113,Z113⟩,Z1213,Z2046,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z465,Z4115,Z465,Z465⟩,(R u85 Z1493 85),(R u46 Z2335 46),Z3563⟩,⟨Z791,(R (R Z1631 u28 28) u64 64),(R (R Z2588 u116 116) u122 122),Z3764⟩,⟨(R Z1013 u28 28),Z1837,Z2852,Z3943⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4057,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1235,Z2112,Z3325⟩,⟨⟨(R u76 Z541 76),Z4134,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1524,Z2387,Z3614⟩,⟨Z897,Z1723,(R Z2643 u116 116),Z3793⟩,⟨(R u85 Z1066 85),(R u37 Z1885 37),(R u121 Z2938 121),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4011 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1129,(R Z1957 u110 110),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨Z291,Z4080,Z291,Z291⟩,(R (R Z1336 u92 92) u122 122),Z2222,Z3425⟩,⟨⟨(R (R (R u76 (R Z617 u74 74) 76) u80 80) u92 92),Z4159,(R (R (R u76 (R Z617 u74 74) 76) u80 80) u92 92),(R (R (R u76 (R Z617 u74 74) 76) u80 80) u92 92)⟩,Z1554,(R u79 Z2427 79),Z3663⟩,⟨Z944,Z1761,Z2770,Z3868⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4027,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1171 85),(R u101 Z2000 101),(R u121 Z3150 121)⟩,⟨⟨Z402,Z4102,Z402,Z402⟩,(R Z1391 u92 92),(R u76 Z2268 76),Z3509⟩,⟨(R (R Z718 u74 74) u80 80),Z1592,Z2511,Z3724⟩,⟨Z981,Z1808,Z2824,Z3901⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4044,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u120 Z1217 120),(R u120 Z2051 120),(R Z3258 u128 128)⟩,⟨⟨Z477,Z4119,Z477,Z477⟩,Z1503,(R u46 Z2341 46),Z3570⟩,⟨(R (R Z799 u12 12) u15 15),(R (R (R Z1655 u80 80) u92 92) u128 128),(R (R Z2593 u116 116) u122 122),Z3775⟩,⟨Z1021,(R Z1843 u44 44),(R (R u120 (R Z2907 u116 116) 120) u128 128),Z3949⟩⟩,⟨⟨⟨Z177,(R Z4062 u60 60),Z177,Z177⟩,(R u57 Z1248 57),(R (R Z2164 u110 110) u122 122),Z3335⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4139,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,Z1532,Z2399,Z3618⟩,⟨Z903,Z1728,Z2650,Z3811⟩,⟨(R u21 Z1077 21),(R u101 Z1895 101),(R u121 Z2942 121),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4015,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1140 21),(R u37 Z1961 37),(R u57 Z3106 57)⟩,⟨⟨(R u79 Z331 79),Z4084,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R (R Z1340 u74 74) u92 92) u122 122),Z2255,Z3446⟩,⟨⟨(R u79 Z645 79),(R Z4166 u60 60),(R u79 Z645 79),(R u79 Z645 79)⟩,Z1562,(R u46 Z2437 46),Z3670⟩,⟨Z954,Z1771,(R u120 Z2790 120),Z3873⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4032,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1188,Z2020,(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨⟨Z406,Z4106,Z406,Z406⟩,(R u21 Z1455 21),(R u46 (R u37 Z2284 37) 46),Z3515⟩,⟨(R (R (R Z723 u74 74) u80 80) u110 110),(R u79 Z1598 79),Z2551,Z3752⟩,⟨Z988,Z1814,(R u120 Z2837 120),Z3906⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4049,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1222,(R u120 Z2056 120),(R Z3262 u128 128)⟩,⟨⟨(R Z481 u12 12),Z4124,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1511,(R u46 Z2345 46),Z3577⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1666 1) 37),Z2607,Z3782⟩,⟨(R (R Z1039 u92 92) u116 116),Z1866,(R (R u120 (R Z2911 u116 116) 120) u128 128),Z3953⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4067,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u121 Z1271 121),(R (R (R Z2169 u74 74) u110 110) u122 122),Z3341⟩,⟨⟨(R u79 Z550 79),Z4143,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1539,(R u79 Z2412 79),Z3637⟩,⟨Z923,Z1737,(R (R Z2668 u56 56) u60 60),Z3820⟩,⟨(R u21 Z1083 21),Z1905,(R u121 Z3026 121),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4019,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1157 85),(R u101 Z1985 101),(R u57 Z3118 57)⟩,⟨⟨(R u79 Z344 79),Z4088,(R u79 Z344 79),(R u79 Z344 79)⟩,(R (R Z1363 u28 28) u59 59),(R u76 Z2259 76),Z3488⟩,⟨(R u79 Z656 79),(R u79 Z1582 79),Z2466,Z3712⟩,⟨Z962,Z1782,(R u120 Z2794 120),Z3879⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4036,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1196,(R Z2035 u56 56),(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨⟨(R Z429 u41 41),(R Z4111 u60 60),(R Z429 u41 41),(R Z429 u41 41)⟩,(R u85 Z1481 85),(R Z2325 u110 110),Z3522⟩,⟨(R (R u79 Z771 79) u80 80),Z1608,(R Z2565 u58 58),Z3759⟩,⟨Z995,Z1821,(R u120 Z2841 120),Z3911⟩⟩,⟨⟨⟨Z157,Z4053,Z157,Z157⟩,(R u120 Z1226 120),(R u121 Z2096 121),Z3319⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R Z4130 u60 60),(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,Z1515,(R u46 Z2353 46),Z3598⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1698 65) 101),(R Z2618 u59 59),Z3787⟩,⟨(R u21 Z1046 21),(R u37 Z1873 37),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3959⟩⟩,⟨⟨⟨Z186,Z4071,Z186,Z186⟩,Z1294,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3395⟩,⟨⟨(R u79 Z556 79),Z4148,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1543,Z2416,Z3651⟩,⟨Z927,Z1752,(R u37 (R u21 Z2716 21) 37),Z3830⟩,⟨(R u85 Z1105 85),(R u46 (R u37 Z1910 37) 46),(R u121 Z3036 121),Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4006,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1110 85),(R u101 Z1934 101),(R u121 Z3041 121)⟩,⟨⟨Z287,Z4077,Z287,Z287⟩,(R (R Z1311 u28 28) u58 58),Z2219,Z3412⟩,⟨⟨(R (R (R u76 (R Z614 u74 74) 76) u80 80) u92 92),(R Z4156 u60 60),(R (R (R u76 (R Z614 u74 74) 76) u80 80) u92 92),(R (R (R u76 (R Z614 u74 74) 76) u80 80) u92 92)⟩,Z1548,(R u79 Z2424 79),Z3658⟩,⟨Z936,Z1757,(R u101 (R u85 Z2745 85) 101),Z3854⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4024,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1168 85),(R u101 Z1997 101),(R u121 Z3138 121)⟩,⟨⟨Z379,Z4099,Z379,Z379⟩,(R Z1388 u92 92),(R u76 Z2265 76),Z3505⟩,⟨Z683,Z1588,(R (R (R Z2487 u80 80) u110 110) u128 128),Z3719⟩,⟨Z971,Z1797,Z2804,Z3885⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4041,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1214,(R u120 Z2047 120),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z466,Z4116,Z466,Z466⟩,Z1496,(R u46 Z2336 46),Z3564⟩,⟨Z792,(R (R Z1632 u28 28) u64 64),(R (R Z2589 u116 116) u122 122),Z3769⟩,⟨(R Z1014 u28 28),(R Z1839 u44 44),Z2858,Z3944⟩⟩,⟨⟨⟨Z174,Z4058,Z174,Z174⟩,(R u57 Z1239 57),Z2117,Z3327⟩,⟨⟨(R u76 Z542 76),Z4135,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1527,Z2388,Z3615⟩,⟨Z898,Z1724,(R Z2644 u116 116),Z3799⟩,⟨(R u85 Z1068 85),(R u37 (R Z1888 u5 5) 37),(R u121 Z2939 121),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4012 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1130 21),Z1958,(R (R (R Z3102 u92 92) u116 116) u122 122)⟩,⟨⟨Z293,Z4081,Z293,Z293⟩,(R (R (R Z1337 u74 74) u92 92) u122 122),Z2252,Z3427⟩,⟨⟨Z618,Z4160,Z618,Z618⟩,Z1557,(R u79 Z2428 79),Z3665⟩,⟨Z945,Z1763,Z2771,Z3870⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4028,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1180,Z2009,Z3158⟩,⟨⟨(R Z403 u80 80),Z4103,(R Z403 u80 80),(R Z403 u80 80)⟩,(R Z1392 u92 92),(R u76 Z2269 76),Z3510⟩,⟨(R (R (R Z719 u74 74) u80 80) u110 110),(R u79 Z1595 79),(R u121 Z2516 121),Z3742⟩,⟨Z982,Z1810,Z2826,Z3902⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4045,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u120 Z1218 120),Z2052,(R Z3259 u128 128)⟩,⟨⟨Z478,(R Z4121 u60 60),Z478,Z478⟩,Z1504,(R u46 Z2342 46),Z3572⟩,⟨Z830,(R (R Z1656 u80 80) u128 128),Z2594,Z3776⟩,⟨(R Z1036 u92 92),(R Z1844 u44 44),(R u120 (R Z2908 u116 116) 120),Z3950⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4063,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u57 Z1251 57),(R (R (R Z2166 u74 74) u110 110) u122 122),Z3337⟩,⟨⟨(R u76 Z546 76),Z4140,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1533,(R Z2406 u15 15),Z3619⟩,⟨Z906,Z1729,Z2651,Z3813⟩,⟨(R u21 Z1078 21),(R u101 Z1896 101),(R u121 Z2943 121),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4016,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1142 21),(R u37 Z1969 37),(R u57 Z3111 57)⟩,⟨⟨(R u79 Z334 79),Z4085,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1341,(R u76 Z2256 76),Z3449⟩,⟨⟨(R u79 Z647 79),Z4167,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1566,(R u46 Z2439 46),Z3689⟩,⟨Z956,Z1773,(R u120 Z2791 120),Z3874⟩⟩,⟨⟨⟨Z88,Z4033,Z88,Z88⟩,Z1190,Z2022,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u1 Z408 1),Z4107,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1456 21),(R u37 Z2290 37),Z3517⟩,⟨(R u79 Z761 79),(R u79 Z1599 79),Z2557,Z3756⟩,⟨Z989,Z1817,(R u120 Z2838 120),Z3907⟩⟩,⟨⟨⟨Z139,Z4050,Z139,Z139⟩,(R u120 Z1223 120),(R u120 Z2057 120),Z3263⟩,⟨⟨Z512,Z4125,Z512,Z512⟩,Z1512,(R u46 Z2346 46),Z3578⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R u1 Z1672 1) 37),Z2613,Z3783⟩,⟨(R (R Z1040 u92 92) u116 116),(R Z1868 u116 116),(R u57 Z2923 57),Z3954⟩⟩,⟨⟨⟨Z183,Z4068,Z183,Z183⟩,(R u121 Z1274 121),Z2170,Z3345⟩,⟨⟨(R u79 Z551 79),(R Z4145 u60 60),(R u79 Z551 79),(R u79 Z551 79)⟩,Z1540,Z2413,Z3641⟩,⟨Z924,Z1749,(R (R Z2669 u56 56) u60 60),Z3823⟩,⟨(R u21 Z1085 21),(R u37 Z1906 37),(R u121 Z3027 121),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4020,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1158 85),(R u101 Z1986 101),(R u57 Z3124 57)⟩,⟨⟨(R u79 Z346 79),Z4089,(R u79 Z346 79),(R u79 Z346 79)⟩,(R (R Z1364 u28 28) u59 59),Z2261,Z3495⟩,⟨(R u79 Z657 79),Z1583,(R (R Z2483 u80 80) u110 110),Z3713⟩,⟨Z967,Z1785,(R u120 Z2795 120),Z3880⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4037,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1199,(R u120 Z2043 120),Z3211⟩,⟨⟨(R u65 Z447 65),Z4112,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1482 85),(R u46 Z2330 46),Z3524⟩,⟨(R (R u79 Z772 79) u80 80),(R (R Z1628 u28 28) u64 64),(R Z2566 u58 58),Z3760⟩,⟨Z1001,Z1822,Z2849,(R Z3915 u60 60)⟩⟩,⟨⟨⟨Z160,Z4054,Z160,Z160⟩,(R u120 Z1227 120),(R u121 Z2100 121),Z3321⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4131,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,Z1516,Z2382,Z3602⟩,⟨Z883,(R u101 (R u65 Z1703 65) 101),(R Z2619 u59 59),Z3789⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1875 37),(R u121 Z2935 121),Z3960⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4072,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1296,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3399⟩,⟨⟨(R u79 Z557 79),Z4149,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1544,(R u79 Z2417 79),Z3652⟩,⟨Z929,Z1753,(R u37 (R u21 Z2719 21) 37),Z3833⟩,⟨(R u85 Z1106 85),(R u37 Z1911 37),(R u121 Z3037 121),Z4000⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
