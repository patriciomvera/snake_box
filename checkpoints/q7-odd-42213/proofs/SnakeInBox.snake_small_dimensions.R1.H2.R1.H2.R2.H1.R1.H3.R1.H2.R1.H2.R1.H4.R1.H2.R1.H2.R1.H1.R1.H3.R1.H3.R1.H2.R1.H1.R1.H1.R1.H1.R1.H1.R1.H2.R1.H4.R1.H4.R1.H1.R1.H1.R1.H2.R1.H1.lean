import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2610774 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1597547) (lf 57349) (lf 57349)) (lf 876591) (lf 14966989007) (lf 2056315)) (node (lf 92919001391241) (lf 97318390276241) (lf 14564384981) (lf 3178761)) (node (lf 14295408773) (lf 68723570810925) (lf 53332690051153) (lf 3244369)) (node (lf 303139) (lf 118211393151111) (lf 2056427) (lf 139648178307096))) (node (node (node (lf 1409359877) (lf 136353669906516) (lf 1409359877) (lf 1409359877)) (lf 7315234853) (lf 14027448465) (lf 68727664902236)) (node (lf 13892706439) (lf 32988906012708) (lf 8255168603) (lf 3326241)) (node (lf 828750302635262088) (lf 17114325179) (lf 129757943185604) (lf 3228003)) (node (lf 11611218085) (lf 1044953874766020804) (lf 62129856897071) (lf 15436374118))) (node (node (node (lf 7231862348606289805445) (lf 16912449632) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288719399) (lf 1744981) (lf 69827243532351)) (node (lf 3422740499) (lf 12752191666) (lf 68725987057741) (lf 3260715)) (node (lf 14832378011) (lf 581699) (lf 131407277777063) (lf 3277179)) (node (lf 127005338443943) (lf 1794255) (lf 62129856946225) (lf 116559507521576))) (node (node (node (lf 13745036271621) (lf 16643981424) (lf 13745036271621) (lf 13745036271621)) (lf 16040452239) (lf 1761367) (lf 1148555359906676926)) (node (lf 10182836929063844724740) (lf 4094124083) (lf 53332690001999) (lf 3260741)) (node (lf 122056529363086) (lf 14295867589) (lf 15638257833) (lf 139647641436176)) (node (lf 101716168335525) (lf 14832738501) (lf 679987) (lf 12080472116)))) (node (node (node (node (lf 9518817198302440767492) (lf 16643981379) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1417379) (lf 13893165199) (lf 8523833435)) (node (lf 9731940485) (lf 3557187603) (lf 14564384921) (lf 3326217)) (node (lf 47830433718279) (lf 16980091067) (lf 53332622934096) (lf 3195229)) (node (lf 1351843) (lf 14027382981) (lf 62129722466349) (lf 12080930868))) (node (node (node (lf 2483200005) (lf 126458199326806) (lf 2483200005) (lf 2483200005)) (lf 11879686309) (lf 5839167571) (lf 68726725247036)) (node (lf 2951695242168969052168) (lf 101716973740197) (lf 14832853147) (lf 3260709)) (node (lf 972878685320454280) (lf 17114325167) (lf 129757942939812) (lf 3195245)) (node (lf 99517413499013) (lf 1044953874766020744) (lf 69826438291503) (lf 1925283))) (node (node (node (lf 4764803079) (lf 15435956326) (lf 4764803079) (lf 4764803079)) (lf 7449468967) (lf 46734747664404) (lf 69827176415294)) (node (lf 14161191059) (lf 12416622761) (lf 12839492372788973043788) (lf 3162419)) (node (lf 10805747853) (lf 1630403) (lf 1071984270166999238) (lf 92368640737296)) (node (lf 11745419399) (lf 1053962173398220994) (lf 62129722499121) (lf 11275165736))) (node (node (node (lf 9740061023700435124228) (lf 139654620758136) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 62125695688745) (lf 51682885648454) (lf 17249042680)) (node (lf 99516071190675) (lf 12685107355) (lf 69825364418639) (lf 3211591)) (node (lf 122058542629006) (lf 1630279) (lf 2040041) (lf 98966247473176)) (node (lf 101716705222821) (lf 14832738445) (lf 2056371) (lf 138550545711156)))) (node (node (node (node (lf 1597573) (lf 17046683715) (lf 1597573) (lf 1597573)) (lf 1532079) (lf 1712209) (lf 16980599003)) (node (lf 13758734477) (lf 12148170899) (lf 136903762026649) (lf 3293461)) (node (lf 18143619768341) (lf 16980091053) (lf 53332488618016) (lf 3342685)) (node (lf 1351717) (lf 15638143175) (lf 16980484301) (lf 1597603))) (node (node (node (lf 10000343173) (lf 136353804124246) (lf 10000343173) (lf 10000343173)) (lf 12684992677) (lf 5839151123) (lf 141304224653501)) (node (lf 7674638247921714299016) (lf 846777897163571364) (lf 14698569883) (lf 3211559)) (node (lf 1532059) (lf 4094042145) (lf 61029808365607) (lf 3342701)) (node (lf 6641602578041397330052) (lf 745551) (lf 140203773452463) (lf 16644333688))) (node (node (node (lf 11208302727) (lf 917611) (lf 11208302727) (lf 11208302727)) (lf 12819243183) (lf 117112149942421) (lf 141304358887615)) (node (lf 1220629) (lf 16711622825) (lf 139103053717709) (lf 3277117)) (node (lf 990879889287708812) (lf 1459212463857246274) (lf 1071983720075411622) (lf 116557896908816)) (node (lf 8486285992611741450374) (lf 7315529805) (lf 508967238280806448) (lf 138549740404776))) (node (node (lf 10268778631) (lf 3288702993) (lf 122610110882003) (lf 3219847)) (node (lf 117110136283283) (lf 9224227824150620029082) (lf 140202699612375) (lf 3342663)) (node (lf 6509830169) (lf 12027736546106338197510) (lf 1925227) (lf 117657945423896)) (node (lf 8560118009301034123428) (lf 5436465223) (lf 137454121795762) (lf 14362001475)))) (node (node (node (node (lf 1335443) (lf 126458065109076) (lf 1335443) (lf 1335443)) (lf 3288703013) (lf 53331750395921) (lf 9372081034554964132026)) (node (lf 113809185431687) (lf 1482805) (lf 6376104027) (lf 3293463)) (node (lf 13745371906056) (lf 8523341871) (lf 15906660517) (lf 3293535)) (node (lf 10773096719422698307588) (lf 14564237449) (lf 1135037413930401964) (lf 14362632278))) (node (node (node (lf 13221601413) (lf 876640) (lf 13221601413) (lf 13221601413)) (lf 15906349229) (lf 14698602707) (lf 1153060609606779068)) (node (lf 1204243) (lf 846777897163456660) (lf 68725987057755) (lf 3326247)) (node (lf 12550627475) (lf 4161142816) (lf 495453140528414758) (lf 3309935)) (node (lf 10846892702916925472774) (lf 1679555) (lf 1144045712696983726) (lf 17046986878))) (node (node (node (lf 891803995215036551) (lf 16912449643) (lf 891803995215036551) (lf 891803995215036551)) (lf 11745419407) (lf 990910679573217428) (lf 1153061709118554334)) (node (lf 29138736029701) (lf 136901614280857) (lf 1135028616763703500) (lf 3350935)) (node (lf 14966595727) (lf 13758931077) (lf 66527500754985) (lf 15771762704)) (node (lf 468396903785332744) (lf 14027432133) (lf 1007699) (lf 116560312827956))) (node (node (lf 9731907717) (lf 62125695639569) (lf 122060287959250) (lf 3293443)) (node (lf 99516071190661) (lf 68723570860085) (lf 14967038159) (lf 3260747)) (node (lf 1319057) (lf 15503909063) (lf 1007723) (lf 15771828248)) (node (lf 8560118009301034107016) (lf 7449731143) (lf 140754200363192) (lf 15435874371))))) (node (node (node (node (node (lf 155653) (lf 1925315) (lf 155653) (lf 155653)) (lf 876603) (lf 16040730831) (lf 8523849851)) (node (lf 10268844169) (lf 97318457409704) (lf 136903762043093) (lf 3211529)) (node (lf 14295670933) (lf 11658900734477227950124) (lf 53332690051105) (lf 3260753)) (node (lf 319523) (lf 127007486173319) (lf 1941613) (lf 11274616867))) (node (node (node (lf 2483101701) (lf 138552693194836) (lf 2483101701) (lf 2483101701)) (lf 4094009357) (lf 14027432081) (lf 68727664902204)) (node (lf 13892968591) (lf 32988906012692) (lf 14967087323) (lf 3178789)) (node (lf 972865490711117960) (lf 1564847) (lf 129757943185572) (lf 3309923)) (node (lf 99517145063557) (lf 972891882010476680) (lf 69826572574799) (lf 876579))) (node (node (node (lf 1105927) (lf 17046683744) (lf 1105927) (lf 1105927)) (lf 4228259887) (lf 51132995510293) (lf 69826438225983)) (node (lf 5570224147) (lf 12349489318) (lf 68725718556749) (lf 3309867)) (node (lf 10403094669) (lf 680003) (lf 128108608413863) (lf 83572547584016)) (node (lf 11342766215) (lf 1925327) (lf 62129856913489) (lf 117659019165736))) (node (node (node (lf 22541666164741) (lf 16912449648) (lf 22541666164741) (lf 22541666164741)) (lf 8781505959783715618958) (lf 52232641470535) (lf 141304359002361)) (node (lf 10182981044251920580612) (lf 4228341811) (lf 69825498701911) (lf 3293509)) (node (lf 122058542678170) (lf 117111747289221) (lf 16712016103) (lf 10200834072)) (node (lf 101716705222823) (lf 15906480325) (lf 67076786634802) (lf 15772057652)))) (node (node (node (node (lf 1106053) (lf 16644595832) (lf 1106053) (lf 1106053)) (lf 1532077) (lf 16040845519) (lf 8523833403)) (node (lf 112709673787525) (lf 11289668610479358230546) (lf 136903762043033) (lf 3211535)) (node (lf 1252013892092182534) (lf 12685058221) (lf 436900847076114464) (lf 3244381)) (node (lf 1368227) (lf 14564253893) (lf 13429788193594314408012) (lf 548899))) (node (node (node (lf 4630683653) (lf 14362173526) (lf 4630683653) (lf 4630683653)) (lf 12685025453) (lf 6107603027) (lf 141304224768237)) (node (lf 97316511015049) (lf 99517816152213) (lf 14967070931) (lf 3309861)) (node (lf 7969822190145161560200) (lf 4228358193) (lf 1892455) (lf 3244397)) (node (lf 12148121765) (lf 1044953874766004360) (lf 110620845065368920025317422) (lf 917539))) (node (node (node (lf 2617434119) (lf 136354877866086) (lf 2617434119) (lf 2617434119)) (lf 4228243471) (lf 50583239688212) (lf 69826371108926)) (node (lf 12013756563) (lf 12416622745) (lf 139103053766869) (lf 3227955)) (node (lf 12684894357) (lf 1728707) (lf 1071984270166999206) (lf 98965710602256)) (node (lf 15503581351) (lf 1679437) (lf 62129454063665) (lf 15771959336))) (node (node (node (lf 84122371432583) (lf 139654889193596) (lf 84122371432583) (lf 84122371432583)) (lf 7583703087) (lf 51682885648406) (lf 3162371)) (node (lf 117108257235091) (lf 16845889723) (lf 12913153249393756520526) (lf 3227975)) (node (lf 1318945) (lf 56630687948871) (lf 16712016041) (lf 10201096216)) (node (lf 97318121808009) (lf 15906480269) (lf 1859795) (lf 139650057355316)))) (node (node (node (node (lf 1204359) (lf 17047249022) (lf 1204359) (lf 1204359)) (lf 1925295) (lf 62128917192783) (lf 16980598971)) (node (lf 918828891648401540) (lf 1532083) (lf 16711884953) (lf 3211543)) (node (lf 13745439023113) (lf 1135011022429913260) (lf 1859683) (lf 3211615)) (node (lf 29140078370853) (lf 14564253833) (lf 16980484269) (lf 14227767331))) (node (node (node (lf 11074084997) (lf 138552827412566) (lf 11074084997) (lf 11074084997)) (lf 11611185293) (lf 14430150867) (lf 139104127525053)) (node (lf 7674638256168252850316) (lf 846777897163571348) (lf 9224371956933029675162) (lf 3227943)) (node (lf 1794203) (lf 34088887386144) (lf 56631493189671) (lf 3211631)) (node (lf 1368103) (lf 876623) (lf 131407143362735) (lf 16912449571))) (node (node (node (lf 13355786375) (lf 1925232) (lf 13355786375) (lf 13355786375)) (lf 11879702671) (lf 121510599237781) (lf 141304358756543)) (node (lf 29138736029715) (lf 16711622809) (lf 14832804045) (lf 3211583)) (node (lf 990895282853200020) (lf 1459208065340948484) (lf 1908841) (lf 117657408552976)) (node (lf 1384489) (lf 6241755205) (lf 508967238012370992) (lf 139649252048936))) (node (node (lf 11342520455) (lf 7583703085) (lf 119311441748167) (lf 3227907)) (node (lf 10268876933) (lf 1548349) (lf 14967070935) (lf 3162443)) (node (lf 6509830161) (lf 14430101703) (lf 893035) (lf 10201333784)) (node (lf 8560081976655523119240) (lf 6376005711) (lf 2039929) (lf 14362894422)))) (node (node (node (node (lf 1597587) (lf 14227955796) (lf 1597587) (lf 1597587)) (lf 4094042157) (lf 62128917192721) (lf 2072701)) (node (lf 11745239183) (lf 33538661834773) (lf 6241869907) (lf 3326231)) (node (lf 17593863946248) (lf 1432213954964701230) (lf 15906709669) (lf 3318163)) (node (lf 10773132750418740527108) (lf 15638143185) (lf 1957999) (lf 786467))) (node (node (node (lf 11074183301) (lf 1925216) (lf 11074183301) (lf 11074183301)) (lf 15906218125) (lf 14430134419) (lf 1139548160517701820)) (node (lf 1543675923) (lf 12416606375) (lf 68725718605909) (lf 3162411)) (node (lf 10805797013) (lf 4026925088) (lf 468430992672604198) (lf 3252619)) (node (lf 10847144907794593103878) (lf 1794253) (lf 1076488969238724782) (lf 98967321215016))) (node (node (node (lf 1122313) (lf 16913358972) (lf 1122313) (lf 1122313)) (lf 16040452263) (lf 972894631594852500) (lf 1153061709118554302)) (node (lf 46730922074117) (lf 136901614182553) (lf 1826911) (lf 3178821)) (node (lf 14966841505) (lf 1745093) (lf 66528037642281) (lf 9664593936)) (node (lf 468400752277372936) (lf 14832771277) (lf 1007667) (lf 117659824472116))) (node (node (lf 92919001325701) (lf 7583703057) (lf 118761685926086) (lf 3318163)) (node (lf 117108257235077) (lf 4094074925) (lf 17114587351) (lf 3293515)) (node (lf 10805780625) (lf 14430036103) (lf 1941739) (lf 10201464856)) (node (lf 385069) (lf 7449862223) (lf 140754200232120) (lf 15436636262))))) (node (node (node (node (node (lf 548869) (lf 917571) (lf 548869) (lf 548869)) (lf 10994736881380318609442) (lf 14966972615) (lf 8389615707)) (node (lf 11342585993) (lf 1466419) (lf 119311441764505) (lf 3227913)) (node (lf 117110136283269) (lf 12685107381) (lf 53332689952801) (lf 3293521)) (node (lf 417827) (lf 127008023044231) (lf 68727060930637) (lf 11275624488))) (node (node (node (lf 4630585349) (lf 139652204838996) (lf 4630585349) (lf 4630585349)) (lf 7315365933) (lf 114912791199888) (lf 68727664771132)) (node (lf 927837190414786694) (lf 29140413874196) (lf 14832853203) (lf 3195173)) (node (lf 972878685320454292) (lf 17114325167) (lf 127558517031076) (lf 3342691)) (node (lf 12148088997) (lf 1044949476048404616) (lf 69826572574767) (lf 1925155))) (node (node (node (lf 1543577607) (lf 15435915366) (lf 1543577607) (lf 1543577607)) (lf 7449485359) (lf 50583239802948) (lf 69827176546398)) (node (lf 10403094675) (lf 12752191654) (lf 12839366271999406669900) (lf 3326251)) (node (lf 14832328853) (lf 811075) (lf 127008828350631) (lf 9663963152)) (node (lf 15503532199) (lf 1794243) (lf 62129856716849) (lf 11275075624))) (node (node (node (lf 22541666230281) (lf 17046683760) (lf 22541666230281) (lf 22541666230281)) (lf 1450033) (lf 47834326425623) (lf 17249059068)) (node (lf 10182981059645083369476) (lf 4501284810151336230938) (lf 69825498701903) (lf 3342661)) (node (lf 999903581619568782) (lf 13758931077) (lf 136904835915945) (lf 10939990040)) (node (lf 128104984289447) (lf 13758931085) (lf 2056419) (lf 12080513076)))) (node (node (node (node (lf 1204357) (lf 16912449603) (lf 1204357) (lf 1204357)) (lf 1925293) (lf 16040714383) (lf 114248139091603012690067514)) (node (lf 11611021453) (lf 1482931) (lf 16711885013) (lf 3178773)) (node (lf 1252047976952643590) (lf 139100905971885) (lf 53332622934048) (lf 3277149)) (node (lf 1466531) (lf 13356277897) (lf 13429734148749316948012) (lf 1597475))) (node (node (node (lf 4630814725) (lf 15772336214) (lf 4630814725) (lf 4630814725)) (lf 11879686285) (lf 5704933395) (lf 141304224768221)) (node (lf 6493974569610265067656) (lf 103916265447589) (lf 16846151899) (lf 3326245)) (node (lf 155037179535378) (lf 4228358177) (lf 61029942616135) (lf 3260781)) (node (lf 11611185285) (lf 647245) (lf 110621361578709332567638062) (lf 1335408))) (node (node (node (lf 4764917767) (lf 138553901154406) (lf 4764917767) (lf 4764917767)) (lf 7449600047) (lf 119311307530437) (lf 141304358985967)) (node (lf 14161240211) (lf 16711622837) (lf 14832853205) (lf 3277107)) (node (lf 14832607373) (lf 1859779) (lf 1044962122311188646) (lf 9664225296)) (node (lf 127005338427527) (lf 5436448837) (lf 508967238281003088) (lf 11275206696))) (node (node (lf 9731907719) (lf 3288703017) (lf 47834259308566) (lf 3187075)) (node (lf 12147925139) (lf 12550824091) (lf 12913288357932669026382) (lf 3260743)) (node (lf 2214797329) (lf 56630687883271) (lf 1908905) (lf 13087473688)) (node (lf 101716168319113) (lf 8707854109071898083468) (lf 1859763) (lf 14227767363)))) (node (node (node (node (lf 1335431) (lf 117661971955796) (lf 1335431) (lf 1335431)) (lf 1053944579064430754) (lf 53331750412305) (lf 17114816731)) (node (lf 1216014783430647814) (lf 1466515) (lf 1117012018962530456) (lf 3227927)) (node (lf 18143619751945) (lf 1564735) (lf 13060772241828601151522) (lf 3244383)) (node (lf 29139809902597) (lf 15637995657) (lf 15906480301) (lf 14228414548))) (node (node (node (lf 13221568645) (lf 139652339056726) (lf 13221568645) (lf 13221568645)) (lf 15906218149) (lf 14698586323) (lf 1153060609606910172)) (node (lf 7674638256168252850312) (lf 828761849185206420) (lf 1810525) (lf 3260711)) (node (lf 14698111123) (lf 4161241136) (lf 61029808136231) (lf 3244399)) (node (lf 56628003282983) (lf 12175328519692063703106) (lf 140203773255855) (lf 16912769148))) (node (node (node (lf 11208351879) (lf 16643981419) (lf 11208351879) (lf 11208351879)) (lf 16040468655) (lf 121510330671253) (lf 140204578824383)) (node (lf 46730922074131) (lf 101716973658265) (lf 16980353237) (lf 3277119)) (node (lf 990895282853200012) (lf 14295867589) (lf 66528037642343) (lf 9664462864)) (node (lf 26940786647049) (lf 7315497029) (lf 508966138500743216) (lf 12080144436))) (node (node (lf 84122371432581) (lf 3288670225) (lf 122610110881991) (lf 3252619)) (node (lf 12147957909) (lf 4094124085) (lf 17114587355) (lf 3195211)) (node (lf 1297089471455625232) (lf 15503843527) (lf 909419) (lf 126454038577176)) (node (lf 8560118005452542083208) (lf 7449747535) (lf 141303956054201) (lf 786499)))) (node (node (node (node (lf 873787397950718084) (lf 15772319828) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315267629) (lf 12396644407632502292496) (lf 68727731888189)) (node (lf 13892722831) (lf 29140480991253) (lf 8255152219) (lf 3162395)) (node (lf 17593863929864) (lf 1564859) (lf 15637979301) (lf 3342687)) (node (lf 99517413531813) (lf 15638077577) (lf 69826572574823) (lf 1335392))) (node (node (node (lf 13221666949) (lf 917600) (lf 13221666949) (lf 13221666949)) (lf 8707709976289488437388) (lf 14698569875) (lf 1153060608667254972)) (node (lf 3422724115) (lf 12819308711) (lf 53332555767885) (lf 3195179)) (node (lf 10805797005) (lf 1597507) (lf 495453140528185382) (lf 3187075)) (node (lf 11745435815) (lf 1925325) (lf 1144045712696787118) (lf 11274838056))) (node (node (node (lf 13745036271623) (lf 17046683755) (lf 13745036271623) (lf 13745036271623)) (lf 12819226767) (lf 990909030104334484) (lf 1153061709118423230)) (node (lf 46732801155093) (lf 1116994424494424216) (lf 53332690034775) (lf 3195205)) (node (lf 12819062927) (lf 14295801989) (lf 16712016103) (lf 136349106503696)) (node (lf 468400752277356552) (lf 15906513101) (lf 811091) (lf 12080382004))) (node (node (lf 10268778629) (lf 91882494582086001678942224) (lf 122060287959238) (lf 3326211)) (node (lf 117110136316053) (lf 8389107765) (lf 17114587343) (lf 3342667)) (node (lf 10805780625) (lf 15503777927) (lf 1958123) (lf 136349643374616)) (node (lf 483373) (lf 6375989263) (lf 136904768684216) (lf 876611))))) (node (node (node (node (node (lf 155655) (lf 1597552) (lf 155655) (lf 155655)) (lf 1433773) (lf 16040714439) (lf 8389615675)) (node (lf 11342651529) (lf 3959857203) (lf 16711885015) (lf 3293449)) (node (lf 47830433718291) (lf 139100906021045) (lf 53332555735073) (lf 3178845)) (node (lf 811043) (lf 8486466157489704943750) (lf 68727060930605) (lf 12080021539))) (node (node (node (lf 4630618117) (lf 14362083414) (lf 4630618117) (lf 4630618117)) (lf 3984766962290204639244) (lf 1728595) (lf 563017030879117372)) (node (lf 44533509398537) (lf 32988905898004) (lf 16846135515) (lf 3227941)) (node (lf 972878684850651272) (lf 2089151) (lf 129757540286628) (lf 3178861)) (node (lf 11342749829) (lf 1044953874094915720) (lf 69826438291535) (lf 1335403))) (node (node (node (lf 2617319431) (lf 15772467302) (lf 2617319431) (lf 2617319431)) (lf 4228243495) (lf 50583239802900) (lf 69827176546366)) (node (lf 12013707411) (lf 12752142502) (lf 12839492374438441861196) (lf 3211569)) (node (lf 12684845197) (lf 1614019) (lf 131407143297191) (lf 10939924496)) (node (lf 127004935774343) (lf 1925339) (lf 62129722695729) (lf 126455112319016))) (node (node (node (lf 9739988966106397196292) (lf 138555109113976) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 3288719401) (lf 52232641372183) (lf 17249059064)) (node (lf 10268876947) (lf 12819341499) (lf 69825364451415) (lf 3162439)) (node (lf 122058542678158) (lf 14295801989) (lf 15638257833) (lf 92369177608216)) (node (lf 101716168335497) (lf 15906611405) (lf 2056403) (lf 136351522422836)))) (node (node (node (node (lf 1335429) (lf 16913031292) (lf 1335429) (lf 1335429)) (lf 1433763) (lf 8781650092566125265038) (lf 17114833147)) (node (lf 13758505101) (lf 12550840499) (lf 14564368537) (lf 3277077)) (node (lf 1253401) (lf 16980091061) (lf 53332622835744) (lf 3293533)) (node (lf 1859747) (lf 14564335815) (lf 13429788191944845393964) (lf 1335363))) (node (node (node (lf 2508919334607006007301) (lf 14362214486) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 15906250925) (lf 6107619411) (lf 141304224653533)) (node (lf 7674566190327676371080) (lf 101716973625493) (lf 14967070875) (lf 3162407)) (node (lf 1269907) (lf 4228259873) (lf 61029808365639) (lf 3309933)) (node (lf 12148056197) (lf 745549) (lf 140203773452495) (lf 16643981347))) (node (node (node (lf 4765048839) (lf 139653412798566) (lf 4765048839) (lf 4765048839)) (lf 11879702695) (lf 119311307530389) (lf 141304358887647)) (node (lf 945853788618653843) (lf 12416524441) (lf 16980353243) (lf 3309875)) (node (lf 846764701211852940) (lf 1613893) (lf 1071984270166769830) (lf 13087408144)) (node (lf 15503515783) (lf 6241787981) (lf 508967238281003056) (lf 136350717116456))) (node (node (lf 92919001325703) (lf 62125695672361) (lf 51682885550102) (lf 3195139)) (node (lf 14295408787) (lf 16845856923) (lf 12913288357382577635406) (lf 3293511)) (node (lf 53328528744465) (lf 12027664488512300269574) (lf 16712016041) (lf 116558433779736)) (node (lf 6789194545579406164104) (lf 1695823) (lf 1728691) (lf 14228676692)))) (node (node (node (node (lf 1597575) (lf 14227865684) (lf 1597575) (lf 1597575)) (lf 1417261) (lf 62128917192781) (lf 17114816699)) (node (lf 9731956871) (lf 12550824083) (lf 1794139) (lf 3277079)) (node (lf 17593863946260) (lf 8523341883) (lf 1892579) (lf 3277151)) (node (lf 29140078338053) (lf 15638143173) (lf 139104127393965) (lf 14362001443))) (node (node (node (lf 11074117765) (lf 15435874400) (lf 11074117765) (lf 11074117765)) (lf 12684992653) (lf 14295916691) (lf 1153060609606910140)) (node (lf 7674638256168252833928) (lf 846776247694688404) (lf 53332555817045) (lf 3309863)) (node (lf 14698373275) (lf 4161241120) (lf 495453140528414790) (lf 3285391)) (node (lf 56627600613383) (lf 1695949) (lf 1144045712696983758) (lf 17046683683))) (node (node (node (lf 13356032135) (lf 16644923512) (lf 13356032135) (lf 13356032135)) (lf 12819226791) (lf 990910679573217476) (lf 140203773386943)) (node (lf 46732801122323) (lf 136901614280873) (lf 16980353229) (lf 3326271)) (node (lf 990895282853150860) (lf 1679557) (lf 62129454243881) (lf 126453501706256)) (node (lf 468400752277372964) (lf 7315628109) (lf 1007715) (lf 13087703092))) (node (node (lf 92918464454789) (lf 7583703081) (lf 999917878962176198) (lf 3260675)) (node (lf 14295441557) (lf 8389107771) (lf 140202699579599) (lf 3244363)) (node (lf 1319065) (lf 13893165191) (lf 876643) (lf 10201423896)) (node (lf 8560118009301034123400) (lf 6375989319) (lf 140754200363224) (lf 1597536)))) (node (node (node (node (lf 1089541) (lf 14227996756) (lf 1089541) (lf 1089541)) (lf 4094009381) (lf 12396716465226540220432) (lf 68726792364093)) (node (lf 11745222791) (lf 33538661720085) (lf 6376087635) (lf 3293473)) (node (lf 101715094446217) (lf 17114325179) (lf 15906414757) (lf 3162467)) (node (lf 95119098552453) (lf 15638143113) (lf 62129856897103) (lf 15435874339))) (node (node (node (lf 13221798021) (lf 16643981408) (lf 13221798021) (lf 13221798021)) (lf 1433647) (lf 8043744303020015894674) (lf 2089087)) (node (lf 1812127763) (lf 104465954128038) (lf 68725987057749) (lf 3244331)) (node (lf 12684894363) (lf 565315) (lf 495452590436827174) (lf 3219847)) (node (lf 96218610196615) (lf 1695939) (lf 62129856946257) (lf 13087604776))) (node (node (node (lf 22541666164743) (lf 17047576702) (lf 22541666164743) (lf 22541666164743)) (lf 16040583343) (lf 990910679573102740) (lf 1153061708313116862)) (node (lf 46732801122309) (lf 4228358203) (lf 69825498701915) (lf 3227973)) (node (lf 104464343318670) (lf 1613957) (lf 1908967) (lf 138548129792016)) (node (lf 97318121824421) (lf 14027432077) (lf 811059) (lf 126455917625396))) (node (node (lf 11342520453) (lf 97318524493969) (lf 122060220809414) (lf 3350935)) (node (lf 12147925125) (lf 8389107757) (lf 1144036915530088654) (lf 3178833)) (node (lf 1335331) (lf 127008023109831) (lf 1925347) (lf 138548666662936)) (node (lf 876589) (lf 14027448519) (lf 1153058409375531192) (lf 1925187))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11a2306c5790c19 0x18ea436c36b09c2 0x37408b486f89aa 0x21ce14682c090e3) (w 0x11aa43ac6030c91 0x3d40d848778852 0x1764222487981e6 0x1764324487b8c42)) (q (w 0x24e1f2809290fb 0x11da43fc0dd0545 0x18c004488189ee 0x984052488380be) (w 0x221e2f6854a910b 0x11aa444c59d0c8d 0x3bc00e488b8bc2 0x223622b8459007a))) (q (q (w 0x18d2447c5e708b1 0x10a422348918c1e 0xadc0f682b29127 0x22561ae845a83db) (w 0x224235ac7370d69 0x1fa43f588978cc6 0x12343ec48998fce 0x123c410489b8fce)) (q (w 0x1cfc37a489d8926 0x1cb639b872c913f 0x11a2450c60f0c71 0xb643e748a38852) (w 0x123c40b48a585aa 0x22a633185f6914f 0x209a455c5550ba5 0xdec02c48ad8912)))) (q (q (q (w 0x22c619382c4915f 0x1df2459c3270581 0xde42a648b58ad2 0x22e61bc847a916f) (w 0x11a445dc5d90c89 0x22fe1aa8456917b 0x22943dd82db0fcd 0x230e30786369183)) (q (w 0x11f2462c28d1165 0x232627d88c786f6 0x42a465c1770251 0x5dc0af48cd8d26) (w 0x234624987e6919f 0x582469c35508bd 0x160c31d48d582ee 0xc6a46cc4b511af))) (q (q (w 0x236e2ed82870c8a 0x25612583fd0129 0x1a62125c56f0bf9 0x17a431b43fd8cf6) (w 0x1b0c38d86fa8cf7 0xb0a34cc205076a 0xdec00e48dd8386 0x23860ce82b891bf)) (q (w 0x18e2471c3150581 0x1b12472c4b505e6 0xb12362c2050cfe 0xa5416048e78386) (w 0x23ae187863891d3 0x11e2476c6130429 0x5dc09148ef89f6 0x1a5639d869491e3))))) (q (q (q (q (w 0x23ce07a80f70fb1 0xf2247ac4d508b1 0x1eea47bc4cd09a6 0xea247cc2cb059e) (w 0x1a6a47dc3a707b2 0x23f6085869b8cfe 0x7247fc2290429 0x1f22405c7b11016)) (q (w 0x10a42244901859e 0x122424988309207 0x241e1bd847a920b 0xaca484c60f0f01) (w 0x6f4162490b861e 0x243e18f8214921b 0xd6c15b85ef08b9 0x198c2fc4911834a))) (q (q (w 0x237e1a488de9227 0x7d248ac5ef08f5 0x192248bc1890316 0x17bc16149198c12) (w 0x247630884b29237 0x112248fc4cf0791 0x1b0c10249218bc2 0x10f409a84b28d87)) (q (w 0x248e1938166826b 0x24960c5818d0585 0x1492485c28d1215 0x23dc44649278076) (w 0xd54080845e911b 0x10dc1e4801d09a6 0x234a47bc88d086a 0xd6c22d48d389a6)))) (q (q (q (w 0x24ae04181229253 0x1892496c5830a45 0xf74290492f8c06 0xb4c16687689263) (w 0x24d6079812a9267 0x1014257c4af09fd 0x149249bc16702be 0x10d41e4493986b6)) (q (w 0x117c080801c9277 0x223644684d3086e 0xdd447bc48d11ed 0x24f602b818b0692) (w 0xaf40b4493f8ef2 0x250e26888be9283 0x16ac1da889f0e65 0x251e0bc8166928b))) (q (q (w 0x19ca4a4c60f0cb1 0x2435f894b8e76 0x253e1a78520929b 0x8d42cc49518b06) (w 0x7e24a9c5210a4a 0x25562cc822f046a 0x255e183830d0429 0xed4004894b0ded)) (q (w 0x19bc33888cc9297 0xd9c4a946718012 0x256e14682b492b3 0x14824aec4e308d1) (w 0x2544310495f8b06 0x4cc2594951888a 0x4cc26784b292c3 0x25962c8852092c7)))))) (q (q (q (q (q (w 0xa5e14b86130be1 0xc2618483110429 0xfb248fc4d7123d 0x85400e8597007a) (w 0x4cc09880c50792 0x247c184815702aa 0x74308813492cf 0x259c04780890792)) (q (w 0x6942914135923e 0x4d60bc813492d3 0x33a33ec67f0cf9 0x8c410a467f8522) (w 0x21cc15a82b3063a 0x3b400e496b851a 0xa3415980ff12db 0xbcc17e87691266))) (q (q (w 0x25c614985f092df 0x1e024a7c94f0889 0x1b6c1a9497392ba 0xed437989758cda) (w 0x62c4b7862892ef 0x185415d85f092df 0x17f400e83c9087a 0x257c1c5803f06ae)) (q (w 0x199425f896f125a 0x15c0c583490efe 0xdd43bc85450a86 0x242a496c93f0ede) (w 0xa4c10a495f81da 0x25e607f890a92df 0x10a4496866312e5 0x24fc3b783790ee2)))) (q (q (q (w 0xde43b8492d86d2 0x25ee301862092e7 0x17c24bec1910a49 0x13fc255897f8c22) (w 0xf242cb82148957 0x18f431c86110c26 0x257248fc91f0612 0x24fc3b7842906d2)) (q (w 0x260e1a785249303 0xa924b9c98112e5 0x25cc3c049818322 0x196c300862492e7) (w 0x12fc49982fd057a 0x151c49f876f12e6 0x261649685430bf2 0x11d426d88a30ee1))) (q (q (w 0xda430785f70cb2 0x228c4c2877e9147 0x24fc3b7892d12e6 0x1432451c5470a86) (w 0x1784152492d82e2 0x120c2fb493f81ba 0x26160b8833692e7 0x12342fb498785fa)) (q (w 0x262e17e833a9313 0x263e0b8898d84ee 0x8524c8c3270cb5 0x123440a49938c2e) (w 0x265e2c38622932b 0x8524ccc1790e99 0x106c287499b8262 0x19d43398008933b))))) (q (q (q (q (w 0xa942f08446933f 0x268e09881629343 0x46a4d2c42912b9 0xbf431249a780ca) (w 0x26ae1ea86209353 0x1bcc33687270b19 0xec4b649ad876a 0x72c4b782c092db)) (q (w 0xa3415849af8316 0xa4c17585f09363 0x72c0c58215135e 0x26d60e082149367) (w 0x8124dbc3150c8d 0x6ac4d8494d929a 0x26ee166895a9373 0x260a4dec0dd1341))) (q (q (w 0x3744de844b0322 0x26f62ed82a29307 0x26fe4d482fd01ba 0x1afc10249c18f76) (w 0x111c2ec86209387 0x271e37b83b4938b 0xc1618583050429 0x272622285d90c49)) (q (w 0x272e47585e9056d 0x273630a84f512c1 0x2da14bc43b052d 0x8c415949cf82f2) (w 0x274e0d589b293a3 0x8f24eac0dd0549 0x5c428749d7811a 0x276e16689b093b3)))) (q (q (q (w 0x21ca4eec5930c75 0x164c29149df859a 0x278e1a7844893c3 0x224f2c5db0c91) (w 0xaca336c66d0cd6 0xb3418289db12da 0x3244e9496d851a 0x276c159803b003a)) (q (w 0x216c166828d0a8a 0x274e1a4818b00ae 0x6ac10a82e713bd 0x17f41c589d30a4a) (w 0x150c0c581cb059a 0x4724e9c85b0a8a 0x1bdc33a86731106 0xf241e589db876a))) (q (q (w 0x21ac330861506ea 0x41c26d84e109ba 0xd24236846912ba 0x216c42c854706d2) (w 0x279e0b8880d0f66 0x19ae00489750cd5 0x2574435832713cd 0x3740e287d10852)) (q (w 0x228c4e987e906d2 0x224a4bac3791066 0x11124e9c4bf01ba 0xb3445949e7869e) (w 0x16044c949e9851a 0x27ae25f850c9327 0x136c330860112a1 0x151c2a1832713d6))))))) (q (q (q (q (q (q (w 0x5c425f84290a8a 0x25b60e5896c92a3 0xd244a8885f0fd6 0xda44ae80570316) (w 0x6144ea49518852 0x13d433049ed8302 0x25464e9895093df 0x228c4e9c4bf137d)) (q (w 0x62c1a4896c93e3 0x1f6c416896d80ae 0xde44ba895113e2 0x150c4c149519146) (w 0x13844ed49758a8a 0x25f44ea828908d2 0x7143e98449069e 0x150c42e87b71022))) (q (q (w 0x12dc25e86630a8a 0x3740b8842912ea 0xda4214895d06d2 0x108c09983c892fb) (w 0xc240bc896702aa 0x20b405c801d0112 0x260e209850e92cf 0x19d437b83b509ca)) (q (w 0x1d4c4b388830ce6 0x1e5c415834900ca 0xbc2339c1710fe2 0x47233ac1330526) (w 0x72c3e183750ce6 0x25f441a882f038a 0x25d425a84bd096e 0x198c02b818b01ba)))) (q (q (q (w 0x26943f5467382e2 0x7237bc3690fb6 0xd24166895f12f2 0x19cc37b80570316) (w 0x228c1bc89510cc6 0x1bde214846c8ce7 0x247a441c60f0cb5 0x217c48f495f905a)) (q (w 0xda41a4895f134a 0x72c15e88830316 0x19cc1ba85f90a8e 0x19ce1bc854312a2) (w 0x247a4a8c3791329 0xd241ba848d103a 0x19cc2a1818b0bee 0x1044287491f8396))) (q (q (w 0x198c41284e312bf 0x25d61ab852092cf 0x1d4440e83490269 0x138c4b3850f0836) (w 0xde41ba88150956 0x15c0c581cb0576 0x207c33188250a8a 0x228c339891f02e2)) (q (w 0x1afc00f899e826b 0x85c14a8205003a 0xc5c18c89b30582 0x109c2188109062a) (w 0x138c4ae846f10fa 0x62c1b4834912a2 0x1fb43c9854500ae 0x198c412881d1036))))) (q (q (q (q (w 0x247c2a181350bfa 0x123409ac8a30ce6 0x18b445f83c88957 0x223235fc5f10c22) (w 0x24ec35f43bd877a 0x1afc2bd85208d7f 0xaec1ba835b077a 0x62c1a484ab0bfa)) (q (w 0x4d42a2854300ae 0x12342fe4135923e 0x1492255c2cd077b 0x4fc0b446bf86ce) (w 0x12ae2a184aa911b 0x19cc255881d12d9 0x22fe19386608957 0x9dc19d491f89b6))) (q (q (w 0x25464c787c09277 0x1f6409a8823038a 0x259e45186730956 0x207a4b6c0d90239) (w 0x54a339c67312ce 0x24f43394967825e 0x62c1a488f6927b 0x23405948f780ae)) (q (w 0xa8c2ed862492f3 0x1a7639e869c92fb 0xb020efc1df0a45 0xd9c22f4995850a) (w 0x4d442d893c9367 0x27561ad8456826b 0x276e3e184e30fa5 0x27c621b82950be1)))) (q (q (q (w 0x3bc4f9c12f019d 0x19824fac437052a 0x1f8c47b49f78642 0x12ae33983750956) (w 0x1f2c19d827710a5 0x12ac0b882fd127a 0x12342fe82d11146 0x4d609a86730a86)) (q (w 0x17f2255c075015d 0x124c2fe46738922 0x150c09a82d31147 0x23de0bb8124826b) (w 0x19ca062c0c502c1 0xbb42f8467385a6 0xc0431142ed85de 0x227c38942ef8b0e))) (q (q (w 0x13be277889f876a 0xc4a255c0890955 0x185c4fb42e985d2 0x24f612c80a48c2f) (w 0x124c16d80870255 0x27e613a833a93ef 0x17f24fdc4bf0a21 0x5cc28849fd85a6)) (q (w 0x1442500c41b13ff 0x16943224a038836 0xe2c2ca8520940b 0x264c20285f70792) (w 0x196c32f85810c2a 0xd240c581cb057a 0x17e42a385450a86 0xb342fc4a078a86)))))) (q (q (q (q (q (w 0x4d450388429413 0x282e06e8902940f 0x283629283e30a45 0x17f2507c5830b9d) (w 0x4d44214a11859a 0xf242ca89749427 0x185c33082150c2a 0x15142a183490316)) (q (w 0x4d4509883b0a8e 0xeaa30bc1cb06ea 0x26bc0d885f50066 0x149429083dd0b2a) (w 0x62c27a83c906ae 0x20ec2a285430692 0x284c30b837503a6 0x284c1938135140e))) (q (q (w 0x116a2a1ca1313d2 0x7143e245458866 0x27da2a1c1350a86 0x4e40b4461782ee) (w 0x15a42fe4139863a 0x27de2ee853692eb 0x26c05a4a0788da 0x28562ce86449427)) (q (w 0x285e2ae85170a99 0x85250cc08d02ad 0x10ec23d4a1b8b62 0x287e2ae85f8943b) (w 0xb0a36ec73f0db9 0x101c2de4a2180ae 0x169c2d486989447 0x289e28b854a944b)))) (q (q (q (w 0xb04510825703a1 0x14da510c47b0586 0x180c3224a298bae 0x28864928a209457) (w 0x17f249ac07d1269 0x26c1314a2d8aba 0x28c609882f0945f 0x2062519c5830a4d)) (q (w 0x23fa51ac81f0b3a 0x14c2a648ff84a2 0x28e62f682b0946f 0x2251dc5ed0569) (w 0x26c0b3467d8cfa 0x28fe04b80b4947b 0x196a487c325121d 0x96c15f4a418b36))) (q (q (w 0x21cc12b82c29487 0xdf41d44a45851a 0x27464e882b4948f 0x6cc524c3150589) (w 0x29362ce85ce9497 0xc54527c59b0cc1 0x9dc13a875a94a3 0xb1412c816694a7)) (q (w 0x243c4394a558646 0x296601b815694af 0x1dea4b5ca4512d5 0x103a52dc74304f2) (w 0x9e44314a5d813a 0x180c3234a5f8ebe 0x298e2c2897694c3 0x18d4532c5e50a4d))))) (q (q (q (q (w 0x854190865c94cf 0x10344424a699326 0x24e01c8092910b 0x186249ec0551279) (w 0x15f42db46198b02 0xe1e1a483868b6f 0x16e22ddc57d0b75 0xd2c21f45b98afa)) (q (w 0x7460c581d0887f 0x16622dec57d0b79 0x6240d845998af6 0x29ae16588c48363) (w 0x288a47fc18911fd 0x15cc2c54a238afa 0x163e2b9858e8b17 0x6e22c6c5730b19))) (q (q (w 0x60c0dd41b98306 0xa2e0c2828a8377 0xd4243cc18910f1 0xcfc1a94351867e) (w 0xdbe1a0836e86a7 0x16b21b8c34106e1 0x15d42d545ad8aea 0x14562bb85148b57)) (q (w 0x66a0ccc1810331 0x5f4255419b8302 0x29b6168824a8957 0x298a4aac57b12a9) (w 0x15d45124a638ae6 0x19e633c8008944b 0x22337c66f0011 0x1aec10240098cee)))) (q (q (q (w 0x1aee35e82048cef 0xa2a102c6c10409 0x1b3414546bd8d96 0x1b2e367828a8d83) (w 0xed2145c6c90515 0x1bd41da46c98de6 0x1b3e37c83b48d9b 0xed2379c6fb0769)) (q (w 0x1c8428a43b58dfa 0x1be639285148deb 0x145237dc7230a29 0x1d0430645158e3e) (w 0x1abe39e86ae8c1b 0x19da373c73d0dcd 0x1cf414546778e7a 0x1b2639e86c88517))) (q (q (w 0x1a9228ac73d0a29 0x1cfc38446a58e7e 0x1c2639f87288dfb 0x1aea337c73f0cdd) (w 0x1cfc36646bb8e7e 0x1a1639d86848d9b 0x1aca353c73b0d4d 0x1cec36f46b38e76)) (q (w 0x1bae39d86ea8dbf 0x1bd235ec73b0d79 0x1cdc35446f58e76 0x1b8639b86e08d53) (w 0x1c0a376c7370dd9 0x1cdc00447038e6e 0x81639b82048013 0x1a1a367c7370d9d)))))))) (q (q (q (q (q (q (q (w 0x1c6c34846878e36 0x1a7e38d869e8d23 0x1bba371c71b0dc5 0x1c6c38246ef8e36) (w 0x1c3e38d870e8e0b 0x19e238cc71b0e31 0x1c6c37946798e36 0x1b5e36c86d68de7)) (q (w 0x1ae2356c6d90d59 0x1b6434446b98db2 0x1a8636c86a08d13 0x7236cc8030039) (w 0xd2c00e43bf877e 0xd1e1a3801c8697 0x7238dc78d0039 0xcf400e471f9002))) (q (q (w 0xd261a4801c867b 0x721a6c34d0039 0xf1400e43b98772 0x1c863df801c878b) (w 0x72391c7ef0039 0x204c00e4725901e 0x1cde403801c8e53 0x7239dc7f30039)) (q (w 0x1db400e473d8ff6 0x1d063fb801c8e7f 0x723b6c7d70039 0x6c1e4401d8e9e) (w 0x1d3e3c883c88037 0xf22008c0110791 0x1ea43a74017802e 0x1b663d486d88793)))) (q (q (q (w 0x1c7a38dc17f0e35 0x1e3c19e471f8f4e 0xd360c7834c867b 0x1bea37cc1870df1) (w 0x61c28a46fb830e 0x1bd60c386f48a2b 0x1c8a390c7850e41 0x1ed439247238f2a)) (q (w 0x1ca63dc87288e4b 0x1cea39bc7ad0e6d 0x1e8439e473b8f32 0x1cfe3b2873e8e7b) (w 0x1db23a0c79d0e81 0x1d1c00e474f8f12 0x1d1e4d782c4803b 0xa923b6c33f14c5))) (q (q (w 0x28cc314478d8bbe 0x116c25a85eb0f23 0xa1c4a647bf88be 0xa9c15181950512) (w 0x5c00d880a8faf 0x15323f7c8570022 0x8e431c47f3838a 0x69414882b48fef)) (q (w 0x200648782c08ff7 0x200e07580fb0e41 0x201e3f2859d0fbd 0xad2407c27b0671) (w 0x7142a541a38346 0x9e403281dc9027 0x298e179833a935f 0x252a537c03b0561))))) (q (q (q (q (w 0xa8a538c42d0856 0x8bc47649219242 0x1972476c63d0c72 0x166c2e74a738c1e) (w 0x6cc0eb4a758b06 0x137c48c4a778322 0x104c20b83b49233 0x2fe05f812c94f3)) (q (w 0x4b653c86090c89 0x175253dc5e708f5 0x28c246cc51111b2 0x15d42e74a7d851e) (w 0x6040eb4a7f8ae6 0x10e44b14a818306 0x33a4b1c61109e6 0x4bc1488a838876))) (q (q (w 0x2434b4a8581da 0x1cbc2c74a87821a 0x12dc2224a898de6 0x12dc26f850c9517) (w 0x2a3e0dd81d6951b 0x772548c59b0ba5 0x184c31c4a9380b6 0xc0c10286d0952b)) (q (w 0x2a66004868e952f 0xe8a54dc4fb08ed 0xf9c31c4a9d86ee 0x22061b98880953f) (w 0x2a8627c84f30fdd 0x168c30584bd0d31 0x246432586490a12 0x4400b87289547)))) (q (q (q (w 0x1e405b4aa590be 0x1b451f4aa78112 0x2aa625a8446947f 0x160c2e64aab8c76) (w 0x2abe2ce8536955b 0x1732558c4170a21 0x188c42c4ab38b3a 0x188255ac5730af2)) (q (w 0x120422c4ab78af2 0x11f255dc1031573 0x181c3124abd89f2 0x2a9c51f880a957f) (w 0x16840da85389583 0x90c12286469587 0xd0c19f8444958b 0x15e42ba8646958f))) (q (q (w 0x2b2e14682b69593 0x201420f86c90dfd 0xde423b4acd90a2 0x10cc2408478959f) (w 0x28be1918a2e95a3 0x270a569c32714e5 0x2ada56ac2e30d7a 0x6040ec4ab78ae6)) (q (w 0x86c3144ad78306 0x2b6e17b8abe95b3 0x14ea072ca9901c9 0x36c08e4a99809a) (w 0xfec29b4add80c6 0x12c54c4adf87ee 0x2b8627d886a9533 0x2b8e1d883af083d)))))) (q (q (q (q (q (w 0x267c38680d50991 0x1912572c9c70d9e 0x1922573c5790aea 0x1522574c3170c16) (w 0x10cc22e4aeb86f2 0xc54179833695db 0x160c31a4aef8c72 0x143c1fa864495e3)) (q (w 0xc5c19b4af389ca 0x2aee2198aba95eb 0xb1a57bc03f068d 0x30c2234af98396) (w 0x87456c4afb81aa 0x2bf6334865c95b3 0x2bfe21984811171 0x10cc580c10308b9))) (q (q (w 0x2c1618a86489607 0x191a57bc18915ed 0x6c1a44b078c16 0xf341e8887a9613) (w 0x253617f894c90f7 0x2bd2585c6131461 0x9b43614af585ee 0xc6419c4b0d84ce)) (q (w 0x4400b873a961f 0x2b02588c82d0036 0x1b5418d4ac182f2 0x2c562f286609627) (w 0x85258bc42b0889 0x133c3f74b19863a 0x184c31d4b1b89ae 0x12042198ace963b)))) (q (q (q (w 0x2c7e2cd8644959f 0x1bca590c01715ed 0x271a591c4e509be 0x2a2a592c4e509be) (w 0x6c5524a8b8856 0x13ec4124aa590be 0x2ca633188c2964f 0x1442595c4b50a19)) (q (w 0x17ac2a64b2d8832 0xdec5844b2f88fe 0x5c39b4b0986e6 0xd22598c8530036) (w 0xd641d54b3381e2 0x18143104b358846 0x2ce617f833a966f 0xdcc59dc4f908ed))) (q (q (w 0x6344bf83c8967b 0x2cd24bfc34d0692 0xd41d04b3580f2 0x3c422d4b3f8752) (w 0x29be53782b29683 0x2d0e1ee83db0c75 0x16ea5a2c4d702ad 0x2a7c5944b4784be)) (q (w 0x2d2625a88ea953f 0x197a5a5c43b0695 0x25c0564a919522 0x2d3e20185bc969b) (w 0x19825a8c103056d 0x2b7c2874b5389f6 0x2d56027836e95bf 0x2d5e1a986e30e5d))))) (q (q (q (q (w 0x16c0f94b598b1a 0xfd41f8853696b7 0x9c419d4adf95be 0x2d760de82be84e3) (w 0x11da5afc5830c51 0x150c2a54b6189e2 0x188a2a1c63f0a92 0x122c2fd4b6385fa)) (q (w 0x19dc393858c96cb 0x2da62ce8a2a96cf 0x28725b5c5bb0cb5 0x14451b4b6d86f2) (w 0x2dbe2c98636946f 0x15c12d854703a1 0x2dce48d847a96e3 0xd2a5bac41b0ba9))) (q (q (w 0xd3c5194b7780e2 0x2dee2ce864a96f3 0x14925bec4db118d 0x10441d24a3b9476) (w 0x2e06442866096ff 0xfe42d2860b0d31 0x2e0e234864b0c92 0x11725c0c5e91701)) (q (w 0x4d42a54b858a3e 0x145c29041358a92 0x97c5214b878aba 0x2e26219847a9487) (w 0x117a5c5c0ed0e41 0x2e3e2468b8d86b6 0x2e4608280f10e41 0xb125c9c1cf142d)))) (q (q (q (w 0x145c09a4b958366 0x3742234b978aba 0x2e6e21984569733 0x15a45cec4870bf9) (w 0x2e8618589b8973f 0x14325c5c0ff1715 0xcea5d1c4b909ba 0x111a56cc2ff15b2)) (q (w 0x112224fc499093e 0x2e9619f834301ba 0x11625d3c5170be1 0x2b1a5d4c457007a) (w 0x15a42fb4bab897e 0x197c1308166975b 0x26ce08089b2975f 0x1d325d8c35b08b9))) (q (q (w 0x15225d9c1230106 0xae25dac5af06ea 0xd044ae4bb7834a 0x123c0914bb98686) (w 0x10cc24288ee9777 0x2efe2448122977b 0x11b25e0c51715d5 0xcf25e1c3430682)) (q (w 0x24a25e2c01b0022 0x8d40d84bc78866 0x1efe1ad87be9793 0xe9a5e5c087024d) (w 0x1a9c0cc4bcd86f2 0x2f4628b8938979f 0x2ec25e9c35b0a51 0x164431d4bd589aa))))))) (q (q (q (q (q (q (w 0xffc5a1801097af 0x92a5a1c3ab074e 0x120c23c4bd985b6 0x2f760bd892a97b7) (w 0x2f7e0bd80810241 0x116a5f0c66314e5 0xce25f1c45907c2 0x11a43f84be584ea)) (q (w 0x2fa62ae85f697cf 0x2f6a5f5c38108f9 0x102c2de4bdb8866 0x2fbe2ca81b097db) (w 0x2d1e32c8b470cb9 0x2f625f8c35b0a41 0x12044a14bd98926 0x5bc4ce4bf38866))) (q (q (w 0x121407b88f497eb 0x13e44634bf78866 0x145c0e3854c97f3 0x3444944bfb86fa) (w 0x2ffe2ce8a6097fb 0x2e32600c4b50c69 0x10dc22c4c0381fa 0x1ffc00b8bc4980b)) (q (w 0x8ee11d8598978b 0x1492603c4371251 0x16c0914c098a2e 0x30361ad83a09817) (w 0x16624cbc2ff132d 0x9dc2e94c0f8472 0xd0c1a084689823 0x30565dc87f49827)))) (q (q (q (w 0x144260bc2fd0541 0x10041d14c19896a 0x307603883be9837 0x1112601c48f1805) (w 0x277410a4c1f897e 0xd6c5cd4c2192ae 0x287460e83a69737 0x1ffc3c78b09178a)) (q (w 0x10e42798478983b 0x4a260ecc1d1847 0x56e23c82c102b6 0x744612c315058d) (w 0x6c40b98207101e 0x10ec0ad82cb059e 0x1fd4294833d052a 0xdec1bc88050e9a))) (q (q (w 0xeac1d3842307ba 0x6cc0ed415b983a 0xce418a82c7183b 0x15643fa827502e6) (w 0xa5421d88b90ff2 0x1c43de874d067a 0x56c02d80870106 0x11e20adc9fd1012)) (q (w 0x5cc4074c278872 0x2cd43a688051853 0x17a45a1880c9857 0xcec16382f305fa) (w 0x1d34529831502e6 0x308c5e28b351856 0x1ef42ac853b0366 0xd0416582cf0faa))))) (q (q (q (q (w 0xde43fc83450ffe 0xeac1d383ff0fea 0x3cc0934b4380fa 0x20240ad807d1686) (w 0x3dc22d415b93fa 0x1494019833c9687 0xb142f6829500a2 0x2f242904c2b8582)) (q (w 0x27cc5e4c5eb0a4a 0x1f4038833d052a 0x30b616582cf023e 0xd0c22480d111e1) (w 0x2d0c3f64c2f867e 0x23c2618cc2d185e 0x1fb46188bc901f6 0xb2c1678c2d185e))) (q (q (w 0x14940688980985b 0x30ac14285ed024e 0x257440883271166 0x1fc461683430682) (w 0x29ac4084c2b82b6 0x30ac3ea846909c6 0x56c3f883430682 0x7140fa415b8fea)) (q (w 0x30b60758c069857 0x2d0a617c0710251 0xd0429d81b31236 0x157c2a987f9068a) (w 0x203c3a64c3182b6 0xb140b58083062a 0x3440d98125024e 0x30c43f684490a76)))) (q (q (q (w 0xd042af88050ff2 0x154c1a2833f0686 0x160c2ea4c3182b6 0x1d34179841b0c76) (w 0x30ce0b5817d0676 0x17bc61ac327058d 0x6cc2ce88111686 0x20143fc853b0a6e)) (q (w 0x154c1a283410abe 0x5cc19d4b4382b6 0x7743fa829f186f 0x16c0418a530e9a) (w 0x112406881770246 0xcfc1a18b430fda 0xb3c3de815b0aa6 0x56e61882cb0faa))) (q (q (w 0x266a5a1c2350a41 0x19840b18b430b62 0x203430781770a4a 0xc9c24787ed1756) (w 0x157c28b87ff0f1e 0x266e26d87f502b6 0x11a25a1c48902b5 0xd045a187f11336)) (q (w 0x12243f8499b8686 0x20440ad8bb91687 0xb1a4cdc7f51336 0x16b2618c5e3050a) (w 0x183c45f45ad8492 0x204461cc4db0b36 0x25742348537101a 0xd141a183411756)))))) (q (q (q (q (q (w 0x30ec2aa88049877 0x123c3fa87f10fda 0x266c3fc815b0912 0x266c24988089337) (w 0x198c2fd415b82b6 0x30ee0e282c29337 0x30f6028805316e5 0x56a61fc2650669)) (q (w 0x13c45f34c4186b6 0x136c20583e3178a 0xd04539865b0c6a 0x2f16307815b0686) (w 0x2f9e249856913f9 0x482621c4b50c75 0x56c622c1250732 0xd0c22480d102ee))) (q (q (w 0x311e62087ed067e 0x31260d280e90569 0x2aba625c0870251 0x6ea557c3450682) (w 0x164c4874c4d8d66 0x20343ff8bc51122 0x1fd422284b51756 0xcfc1a18c410fda)) (q (w 0x2efc3f84bc58f1e 0x140404984690106 0x164c31885d502ae 0x112406883410b06) (w 0x56c40282771866 0xcfc1a18445096a 0x203430782cf0f7a 0x1fd462087ed1756)))) (q (q (q (w 0x2f72049cbc5188e 0x140c3a684691686 0x18ec179833b02e6 0x112406883410126) (w 0x203440282770c1e 0x1fd422284b51756 0xcfc1a18c410fda 0x24e62382cf0f7a)) (q (w 0x3440b581731765 0x1fd41a1833f0892 0x302a0adcc410fda 0xcec14f81dd02ee) (w 0x34416787bd02b6 0x31043f6833f0892 0xd0c62382cb0faa 0x2ece11981b082b7))) (q (q (w 0x25743f8848902b5 0xd0c1a080931022 0x25745a1415b8fea 0x1fd41a080931022) (w 0x1d340be892b0686 0x1124068815b04ea 0xb3c3de833f0686 0x24e62087ed188e)) (q (w 0x1ef4049855b1009 0x311c16982cf1012 0x56e0d9853e8127 0x256a29fc2c90565) (w 0xada5a1c2c9034a 0x1e41d14bc5861e 0x4400d87229817 0x29f2619c81d002e))))) (q (q (q (q (w 0xe145a54a7d8642 0x1c8a5a5c47d08f2 0xac2620c0e701e6 0x2692147c1a5051e) (w 0x12641da4c4786d6 0xfc0d84c4f87ae 0x14ec12481b898a3 0x145c3f94c538a6e)) (q (w 0x29762108a5c98ab 0x2c7610a83091639 0x315e06b80df0cf9 0x4400b801b0e7d) (w 0xc746104c598ef2 0x243c4414c218646 0x3176173821498b7 0x317e31c86350472))) (q (q (w 0x2cc642980111661 0x18925b0c43916c1 0x123c0954c618602 0x20c090412b810e) (w 0xa24016867098c7 0x19c622182a3054e 0x1dc0cf828103e5 0x31962ca852680ef)) (q (w 0x2d9a62ac56118a9 0x189431183d70442 0x319e110862896cf 0x31a6130840d0b75) (w 0x319e1808c670541 0x31ae10382110625 0x305a636c3f106e1 0x21da637c181030a)))) (q (q (q (w 0xb4c47b4c7189c6 0x124c639c0d111ef 0x31be637878698eb 0x14a258cc1ab1631) (w 0x5fc1824c77869e 0xb345228c798f4a 0x2d40a480b098f7 0x1e940bf8b188293)) (q (w 0x29141468c7b0562 0x68a58cc9df059a 0x9dc3d541a3820a 0x31f62a98c7b9502) (w 0x1e0a540c2771501 0xac263ecc7d0ada 0xac6164828d18f2 0xb1463cc25103e1))) (q (q (w 0xb2463e82b1037a 0x72c51342b1834a 0x31f62ad87aa944f 0x31fe3d78c7b98f6) (w 0xac615887831632 0x11fa58ccbc70f25 0x22ec2354bc789b6 0x3206032811c9177)) (q (w 0x2a02641c0110e35 0x17bc15a4a818ab6 0x5c00d871a990b 0x15ac2fc4c878022) (w 0x322e0d589e09913 0x323621984811251 0x19a647c5eb1271 0xbcc31d4c918d12))))))))) (q (q (q (q (q (q (q (q (w 0xcec25a85831927 0x5cc64ac5110baa 0x2d9264bc27b0836 0x136c32f4c9985b2) (w 0x179c23f4c9b8b36 0x136c50a4c9d8cc2 0x180c2718a14993f 0x180c27186449943)) (q (w 0x32960bb81209947 0x188a653c4bf1125 0x156429c4ca98b1a 0x32b620580169957) (w 0x32be07b848f1251 0x31ba658c06f0241 0x13346434c6f8562 0xeaa643c7a509a6))) (q (q (w 0x32d62908cb387ba 0x1e1a65bc2d10bf9 0x279a65cc2b113da 0x21c09049e7896a) (w 0x16c63e81d89977 0x1e0c09081810306 0x1e0a63ec7af1976 0x12f45584c7f98fe)) (q (w 0x31f41678c7e997b 0xa9263eccb90ec6 0xac43c38181030a 0x5dc63e80d118ff) (w 0x322263eccb90ec6 0x31d43b14c8985a2 0x6040c289ed054a 0x31f463ac2b10f0e)))) (q (q (q (w 0xbcc06882a698fb 0x330626a8638997f 0x330e63e89890f25 0x331663e848d0f25) (w 0xeac65b80311791 0x12d41ad845f08ae 0xac4287850d0822 0x1edc2718c7d0f26)) (q (w 0x31bc3d98cc30cc6 0x330e662879b02e2 0x1e4c66186730ec5 0x3302339c56918fa) (w 0x9fc5094cc18c1e 0x4ac0bb87629427 0x31fc0688c7d0f26 0x178a095c763059e))) (q (q (w 0x61c0c2842f0c12 0x33161e784c89987 0x1ebc0958c7b0f05 0x138c496412b8ce6) (w 0x331e095879b18f7 0x2bcc1f885d912b9 0xf3c38386c91993 0x330c0b8850f198a)) (q (w 0x31bc3d1878b09c6 0x1e6c663812b18fa 0xdf41ba8c828f17 0x2ec462a8435086e) (w 0x1e8e3d285550f3e 0x854641c2931461 0x7142b0854b0b62 0x1e940bf890f0a2e))))) (q (q (q (q (w 0xe9426d895e9987 0xd6c2b680850cc2 0x14e429d859b06d2 0x325c3a28cc30f3e) (w 0x16442c9890f0f46 0x5c43d58a810f06 0x344179886f09aa 0x183c3cd82a50542)) (q (w 0x60c095878b0f6e 0x6043d2817f030a 0x1ecc63e8793030e 0x1e1c33987af18de) (w 0x5c419d412b8562 0x61e2b4897282ff 0x19ce22c8b3d190d 0x6040c282a501a2))) (q (q (w 0x4ac3cb84830866 0x25f23c5c2b10f0e 0x31d43c9479b897e 0x1f41d3478b8f16) (w 0x10e465647a386be 0x28dc45c847d11f6 0x15243d18b6d0e36 0x1e5c3d2851706f2)) (q (w 0x135c31a471b8256 0x1e964f687928f47 0x2ae23d5c4891171 0x19723d9c4d50866) (w 0xde462a47b78c02 0x4cc30c85f09173 0x12043d2876292bf 0x1e1c09587970912)))) (q (q (q (w 0xb3c5e547a58562 0x1e9433949738f4a 0x1e5c65c87930866 0x3444b987630256) (w 0x1c6c3cf467398fe 0x1e2c3d785530ab2 0x1c6e33987830f4a 0x48c13a817d0e89)) (q (w 0x16c0c181d70f4a 0x1e0c15280d115ae 0xac43c381850ce6 0x32e458c41838302) (w 0xa9406881830ec6 0x4ac3cb8181030a 0x60615887870f4a 0x1e4c63f843317f9))) (q (q (w 0x60438d87631972 0x4ae09587970f4a 0x1bea049c0930ed5 0xd1437a4181868a) (w 0x6161a286f88307 0x8ea158c3450a29 0x2e94049423b87d6 0x19ce2408b9a8a2b)) (q (w 0x2db237ac48f1859 0x15cc62746f98912 0x1c6e16a8c488df7 0x2a7a3a2c2cf1961) (w 0x15cc54447638c1e 0x1c6e148871a8ed7 0x21ea3b1c6630ec5 0x2143ae47838986)))))) (q (q (q (q (q (w 0x1cc40547878f9e 0x12f41da478b8f9e 0x179c5c24793896e 0x1e5e31c863d1396) (w 0x1e7e081830f09aa 0x7623d2c01b1641 0x19aa3d7c1b700be 0xb442fc466b8256)) (q (w 0x25ce554863490f7 0x272e30884cf11d5 0x17c24f6c3270cb9 0x29ac4354a818c1e) (w 0x11aa544c7e90efe 0x70c0fa4a9f820e 0xdac4a54ab980de 0x4ac43b8469020e))) (q (q (w 0x1b3438984ec9297 0x2c660828b3295af 0x1112590c43908fd 0x19ac599c3b50976) (w 0x11125c2c12b0cfa 0x25324d5c4c31356 0x111c22286250056 0x1a34070494d8256)) (q (w 0x66a5cdc12b0cda 0x19342f84ba58432 0x30b62d8866097fb 0x252250dc57d1435) (w 0x9242e949498cc6 0x8743b542498482 0x14fa624c5cd0ba6 0xbfc312453f851a)))) (q (q (q (w 0x31be0b68270989f 0x54c12e823718b9 0x8de0b188d502a2 0x302a12ec05308f9) (w 0x139c32248d586ba 0x1bc41b84c0b8c12 0x139c274869898bb 0xa1c43f4c758256)) (q (w 0x31f62c9863490ff 0x143263fc5eb08b9 0x2892643c50f079e 0x4ac5514a258256) (w 0x1f5e09587d69547 0x22336c12b0cd9 0x4ac33740098256 0x29c60958a708cdf))) (q (q (w 0x267a33ec12b0cf9 0x4ac33c499f8256 0x1b0e09586c28cf3 0x270a362c12b0d89) (w 0x4ac33b49c38256 0x1aee09586ba8cef 0x2a1a102c12b0409 0x4ac34c4a878256)) (q (w 0x2b560958ad48d33 0x2a5a586c12b1619 0x4ac5724a978256 0x39609580e495cb) (w 0x19c25c1c12b1705 0x4ac5b346718256 0x4ae0958c5696cf 0x7da62bc2fd125d))))) (q (q (q (q (w 0x2122656c06f0386 0xd4a658c5a30b4e 0x3cc4054cb98dbe 0xb3c3bf4cc381ce) (w 0x332e367870c998f 0x2f444144ccd998a 0x333e2af8bc097a3 0x152a668c6790d85)) (q (w 0x145c0e28cd38ac2 0x17a40de82c299ab 0x85266bc63b163a 0x17a430982c3037a) (w 0x336e336868099b3 0x19e43554cdd80d2 0x1acc0dc4cdf8332 0x13a43254ce19386))) (q (q (w 0x15bc2438cb699c7 0x339e271850c99cb 0x33a626e84b70a19 0x1834675c4e30c95) (w 0x5c3a0460d8bc6 0x33b641d801b0022 0x33be26b84cf18b1 0x1dfa678c43b08f1)) (q (w 0x33ce25a84bf0c76 0x2ea401883db0745 0x18d25f1c35517c6 0x17b46694cf58bd2) (w 0x26d60c589b499a7 0x337a67bc2cb1489 0x337e15082a30052 0x168c32283f30b99)))) (q (q (q (w 0x233633788cc99f3 0x26c2589c2051625 0xe142a64cfb8592 0x122449541c7838e) (w 0x33f605d8b9a9257 0x33fe27084dd138d 0x25ba680c2450b55 0xb14160896f837a)) (q (w 0x25bc4004d0385a2 0x243c330496f858a 0x341e247845e9a0b 0x68a684c35d01f6) (w 0x41422e41a38592 0x34360e285509a17 0x216a687c4bf088d 0x15ec25a84bf0c7a))) (q (q (w 0x15ec2af8bf09a23 0x138c43a4d138afe 0x1f2c2ad88529a2b 0x17c406486d89a2f) (w 0x15fc2c08a6f0566 0x346607a877894df 0x346e4e386eb06e1 0x2fc268ec59d0ba5)) (q (w 0x11e25f8c57f0af6 0xd3c2254d1f8912 0x348e2c386989a43 0x2fc25bfc36916fd) (w 0x2ec25f8c81d0ada 0x10cc2f84d2581a2 0x349e146857f0b02 0x31da694c41b0ba5))))))) (q (q (q (q (q (q (w 0x19f462e4c778322 0x34ae437885a98bb 0x204e2be857f1025 0x34b62918c510a41) (w 0x34be2bf857b041a 0x482698c4310bc5 0x23a436c4d3381e6 0x15f42c0891e91d3)) (q (w 0x3cc0738348923f 0xa0a69ac17d0246 0x18d269bc213041a 0x25a269cc57b0b02) (w 0x11e24b4c57f0af6 0x15f466a4d3b9236 0x34fe43a885a9a7b 0x35062bf857d1a19))) (q (q (w 0xb126a1c9690fc5 0xbf46954d45859e 0x34ae2bd858105e6 0x10a429089e70c75) (w 0xbf4695885b103a 0x15fc2bd858105e6 0xa8414282be93cf 0xc54291819103d2)) (q (w 0x15ec4f38d47866a 0x351a4f3c2650afe 0x351e132857f0af6 0x1de46a4c489024d) (w 0x12d422580d101ba 0x18ec0f481eb069e 0x216c40e85230a42 0x351c17982fd1a56)))) (q (q (q (w 0x15ec2c089e7105a 0x2d4c42f41e98afe 0x7a60f48d4283d7 0x1a624f3c17110e1) (w 0xa341614d43849a 0xbd417d86c49a8f 0x353604183a89a97 0x1626a7c35f0749)) (q (w 0x354e0368d51812e 0x7726a6c4891a99 0x336c0334d55832a 0x355e10f833a99b7) (w 0x84c10681e90505 0x35660b8833883d3 0x8346adc1d30505 0x15b43e54d5d8426))) (q (q (w 0x1b620f4c1e91aba 0x12ec3104d5d81ce 0x99419c4d5f8c0a 0xa8c068892a9ac3) (w 0x359606b88cc9ac7 0x15fc2bd81e503bd 0x155442941df83d2 0x77e0ef8d3683cb)) (q (w 0x1a620f4c1910541 0x5c468c4d378b42 0x359e14f833a9a33 0x35626b4c2d11a5d) (w 0x180c3114d6b84ee 0xb6c16c8d2e9adb 0x25a40e842d99146 0x351c2f8843f0026))))) (q (q (q (q (w 0xf1c1098581051a 0x15fc2be883b026a 0x3744f185208027 0x207421480130fc6) (w 0x15fc2bd8461077a 0x20b2009c2d90ef2 0x35a2009c013173a 0x24ba009c013059a)) (q (w 0x10a422242d9897e 0x228e25c8a2485b7 0x2ffa6a3c191054d 0x15a40094d69862a) (w 0x35be27185088027 0x6c26b8c1910a4d 0x25c36c4d738076 0xa1c15040b98172))) (q (q (w 0x13942d386449aeb 0x35e625d8b169aef 0x7626bdc6770e4d 0x2e433e4d7d8a6a) (w 0x16c031805f016a 0x76a05cc1df0ffe 0x35408c4d7f8a6a 0xc5c5834d81820e)) (q (w 0x76c02786f69b07 0xed44cf80b90212 0x36163ff8571138e 0xed46c280b91b01) (w 0x29826c0c7ff0ae2 0x7726c2c69905be 0xd3c0c88903022a 0x2bac2908523105a)))) (q (q (q (w 0x15fc2bd857d0abe 0x285468988469b0f 0x362e06a866a9b13 0xc6428886c514f1) (w 0xbcc1128d11062e 0xcec3338339151a 0x18fc3ff857102e2 0x363600988530ef2)) (q (w 0x111422380db12ed 0x16fc32285d90c12 0x15c428484170826 0x363e3bc88530ffe) (w 0x36326c8c3d70a21 0x214c3e5883b04ee 0x12d43338d389b27 0x5c4009863f0a1a))) (q (q (w 0x19ca69cc77910b6 0x20b442d8d9589aa 0x34e640e8d3909c6 0x4326c9c83b1b26) (w 0x4740ed80bb0096 0x2a9c6c080b90236 0x2b7453c869b02f2 0x1ffc2b88d87151a)) (q (w 0x168c526884703be 0x1d6420b84110b9e 0x156c3bc85d50836 0x2e6429801310ae) (w 0x16746c0cccf108d 0x214c2ad857d0b9a 0x2e26c3c01310ae 0x20b205cc85304ee)))))) (q (q (q (q (q (w 0x2b444164d879b0e 0x34e26cbc4db09c6 0x1f2c41d8d930172 0x9a42e08d848173) (w 0x363c26f84e51b1a 0x1ffc2b884bf125e 0x34e642985850b0e 0x36163018d8910a5)) (q (w 0x36126c4c4db15a1 0x34e669c881d1b2e 0xb7c6c2c2ff0d31 0x1ffc2b88875140a) (w 0x188c26084b919f2 0x214c2ad8d390c42 0x281600988570c06 0x281427185011b0d))) (q (q (w 0x2e43018d390c42 0xcd205cc7cb1076 0xc543304a0584ee 0x2e442f857d0b02) (w 0x12643104d3989b6 0x12d46494d878c0a 0x5c4286833b1b1b 0x20ec3bc857b0b02)) (q (w 0x364e334865a9b1f 0x2e442f857d0b02 0x2e66c783150026 0x363e43b81111125) (w 0x143428784b914f1 0x41c084867c9b2f 0x1de405c8d589b33 0x1de46ac8d391076)))) (q (q (q (w 0xbe431140b99076 0x9dc05c4d398c0e 0x1a6205cc8530f96 0xda46a04d9b8982) (w 0x204c4234d41908e 0x163a6cec5530aaa 0x367442b4d9f87a2 0x367605c88530026)) (q (w 0x368625a82f30c79 0x1a626d1c2c910e5 0x2bac4234da58436 0x15fc2be85530aaa) (w 0x2e2575c01310ae 0x29e42874da79a7a 0x36ae10e85cc9b53 0x6e435c8a790ba6))) (q (q (w 0x14dc123804f19c2 0x175c304860b0a72 0x369c4238a150b3a 0x2e40e987ff0ae2) (w 0x3676429883b1b3a 0xe8c6d6c34f1205 0x4244cf836901b6 0x12544e38469020e)) (q (w 0x110425b842910ee 0x4c41d87ff0ae2 0x321c5f8882d0ef2 0x21420984110a1a) (w 0x143c05c841b0eb2 0x20ec429877902e2 0x9cc649833a97e3 0x2fc2649c57b0b02))))) (q (q (q (q (w 0x367442f866109f6 0x367618a857d0b02 0xcda342c6851385 0x16040b8850d1b1a) (w 0x216c3bc883b0af6 0x16044c84d8d9b3a 0x27aa4c8c85f0afa 0x261c3f14daf82e2)) (q (w 0x2fc46d7881d1a4e 0x20ec3bc8d8d1b3a 0x1b3c38684c697e3 0x1b3a6c6c4e90d9f) (w 0x23745374d9d87a6 0x217a537c2c9051a 0x29ba48fc4e3123e 0x1b0a537c0b9061e))) (q (q (w 0x2c8c179826b10fe 0x12f46888c930ba6 0x1ffc2b884b50a02 0x199c3bc817117e2) (w 0x324e42980130c7e 0x268420b802d14e1 0x324c28884470896 0x1ffc2b884e50b3a)) (q (w 0x1145f88da7108e 0x1f8c06e8117023a 0x1de4429817114de 0x29bc45f885e94df) (w 0x2fc426d857d0b02 0x15fc2bd852694df 0x20ec537885a9927 0x2fc448f882c94df)))) (q (q (q (w 0x247c6c48bf0923f 0x247e41d8a6f103a 0xd3c06e89031059 0x14843f18aeb103a) (w 0x155442389691a26 0x15ec48f89698aa6 0x1de400988570afe 0x2d0a48fc0b910a6)) (q (w 0xf3c2ea4a6f81a2 0x344618a833695d7 0x161431083cf0b99 0x3626330885e9a27) (w 0x30ec6d18d69108d 0x247c05c82c9051a 0x19a432c4d6990a6 0x15f42c08d6910be))) (q (q (w 0x247c30d8bf109b6 0xc5c3614d698026 0x36c65918da78632 0x180c32182ef1a26) (w 0x247c5f887ff0ae2 0x160418a8d8910a6 0x20ec5f884db0afa 0x1f8c4c38d690fc6)) (q (w 0x247c3bc883b1ad2 0x1de42bf857b12d2 0x4c42b88530172 0x15fe49e81668173) (w 0x21ca3bcca291111 0x26aa444c0b90596 0xf4649491f8852 0xe3429449698076)))))))) (q (q (q (q (q (q (q (w 0x1ae40dc49ab872a 0x35a60d9853c97e3 0x1bc03d871b0db1 0xc54444471b8172) (w 0x34fa6d9c3391b13 0x3464444890b062a 0x2e413b82cb1b66 0x217c271883b10be)) (q (w 0x22263e588531076 0x211c4298d8916f5 0x2e416a828d1876 0x20ec42f84e31112) (w 0x104460085089113 0x4bc04b86d9154e 0x15ec2c081730eb2 0xcea600c83b03be))) (q (q (w 0x20ec2bd850d1b42 0x59c60081629a7f 0x2e0c20b8aa29803 0x169469582fb103a) (w 0x21f43258919066a 0x20ec27187ff0ae2 0x30066008d3e9547 0x12e417785a31b35)) (q (w 0x180c17e8ca3125e 0xc5418c8c0110b6 0x15c413b86671546 0xf1c1e184ff0ffe) (w 0x2ba444487e308c2 0x20ec42f84e30026 0x2e21e3c8530f96 0xf1e1e3857182ee)))) (q (q (q (w 0x28543ffc5d70a71 0x6cc42388898b3a 0x20ec2718d451a7a 0x35044ae4aa38172) (w 0x2a8c18a887d16f6 0xf1c429883b09c6 0x36b440e43c790be 0x34443c80f71926)) (q (w 0x324a43cc0b9041a 0xe6c1cb8aa70362 0x1d6404188790246 0x77c2c0820d192e) (w 0x34ba106c83b0172 0x8341e380b914d6 0xf1c05c8a6b0ae2 0xf1c31f89910cd2))) (q (q (w 0x2f7a106c8530026 0x23a464b875901e6 0x16041938d450386 0x214c05c820d059e) (w 0x4c33483c71076 0x8361e3863f1322 0x2cb21e3c07b1a65 0x2f3c4e148798982)) (q (w 0x91c126853891d3 0x1d454286d89323 0x3464090875900a2 0x20ec05c816b02e6) (w 0x3006485885a9547 0xb0c18a8aa3066d 0x2e414682cb10e6 0x2e2649c20d105a))))) (q (q (q (q (w 0x3466106882d1ac6 0x34642ed8a151b01 0x5ac106882d0afa 0x9dc19d81730eb2) (w 0x7ac64987e31076 0x834416857d0b02 0x1ec6a441eb862a 0x70c15186d901a2)) (q (w 0xb041628285052a 0x2e40f587cb059e 0x324c3f1820d105a 0x107a0f5c853062a) (w 0x16045a948538e0a 0x27946b1457d8afa 0x2e42be885f90be 0x1d640b5820d105a))) (q (q (w 0x7ac41d833702e6 0x217a2becc930fc6 0x5cc3ac857d064e 0x2e441d833702d6) (w 0x324c3f1820d105a 0x12245e541eb83d6 0x217e25f86248afb 0x143425f80f51801)) (q (w 0xb2c40e82c31546 0x20ec05c8d27051a 0x5cc49587589547 0x24ae41d80b902d6) (w 0x8344168aa30fc5 0x16042138aaa9547 0x12244834aab8af6 0x39c36c8aab0172)))) (q (q (q (w 0x207405c80d112d2 0x24ac621850c903b 0x834416857b0b02 0x7ac17e885b05e6) (w 0x20b440e8aa31076 0xbf442d82f3041a 0x7ae55181eb1a56 0x23740f782851301)) (q (w 0x1bc0ef82cf0386 0xa544f9406f8172 0x7be20883a283bf 0x2f722bdc4891895) (w 0x231c36c80a501e6 0x2e41e182130912 0x7ac26d820d105a 0x15c40b18167025e))) (q (q (w 0x2960f584db062a 0x34d44958be50eb1 0x11f436c807d01e6 0x1ea42448cf1118e) (w 0x136c106882d0172 0x3cc6ae41eb83d6 0x5cc5f242138172 0x1f2c05281ea8787)) (q (w 0x3d438d8ca4814b 0x7ae05280b905aa 0x15f4068806f0425 0x83441680b9059e) (w 0x1be0f587e3014a 0x29600988571a2e 0x154c40981e5108d 0x294009885700de)))))) (q (q (q (q (q (w 0x1be06f899e8027 0x29602f81090231 0x12405cc04f03b5 0xfcc2e941e586e2) (w 0x5b440741eb87f6 0x11a40268cfc841b 0x84e049842910ee 0x11b22b8c02d03b9)) (q (w 0x87c361457d87ee 0x77433c824705be 0x42419c833b03b6 0x66a2c0c1110226) (w 0x76c0eb81151aae 0x1bec33584448db3 0x14d445585cf07a2 0x19e433e86ab0db2))) (q (q (w 0x21dc23681eb06da 0x35406d84290b02 0x11b238dc27714fe 0x1d666cc867d06da) (w 0xed41a98499162d 0x11437b47a98dca 0x1f2e0db836d03b6 0x1b2c17182e10669)) (q (w 0x80c36085e28fc7 0xd4c59948138af2 0xfe4515481d8dca 0x20ee2748469105b) (w 0x366424f8711098d 0xf4c19f846d08d2 0x211e21484470892 0x11a242bc3b1098d)))) (q (q (q (w 0x17c05c485b98da 0x2e66cc867d08da 0x204a46ecd01160d 0x23744e148138aee) (w 0x181431247358e6a 0x12dc4e348dd8976 0x11a4643850d07e2 0x1b2a495c4290a1e)) (q (w 0x9040dd42e385c6 0x1b224b4c1d903ba 0x131c423870707ee 0x111c22483d3093e) (w 0x36643c948478852 0x111c28184e1022e 0x13c0ec49818852 0x42402f846d13e7))) (q (q (w 0x2aae38384c69547 0x2cce0cd81fd0d95 0x4245a9c1070cd5 0x2f2e1e984690682) (w 0x18ec5eec6010c89 0xa3461a886497cb 0x9dc197864b1803 0x7640ee81b30a6a)) (q (w 0x19ac012802d15ba 0x215c1b84c4b8682 0x1ac435b86fd0dde 0xb456e896902e2) (w 0x186c6258bcb004a 0x424083842908d2 0x181c6544c4b87a6 0x1b2434c87271927))))) (q (q (q (q (w 0xa3461a4ca98976 0x2ad46548d1790d6 0x9dc136832f0c96 0xcc40d981b50a6a) (w 0xb456e81d903ba 0xd041b5866b004a 0x181c3114d1987a6 0x1aec1d884c71a4f)) (q (w 0x1bbc409858d06e2 0x9dc13686fd0e12 0x90435886b70d6a 0x25a40ee81710662) (w 0x940168add03b2 0xf4c6258d191796 0x11a414c84470892 0x21dc08481070852))) (q (q (w 0x76c0fd81ba8dfb 0x312e4b48ba50336 0x19e45748b0d0b01 0xcca68cc1070212) (w 0x7f40fd821f0636 0x3002199cba50336 0x346419981d90366 0x1aac4098c4b0e36)) (q (w 0x19e400486b10da6 0x36c08881130cde 0x42408382990dfa 0x10a4234834110ee) (w 0x1bf619f866a8667 0x2b243644d19820e 0x9dc1978c0109d2 0x140c30d84c70e0e)))) (q (q (q (w 0x2c1c29885e29593 0x32a4555453185c2 0x2fc1724aab8d92 0x1634393869d0cee) (w 0x345c2ef85d70c46 0x2aac1fd84e90a6e 0x9dc136832f156a 0x140c2338ac90662)) (q (w 0x76419f82410366 0x2b74012802d03ba 0x127c05283d31a32 0xccc21484470892) (w 0x13a413b8c00817f 0x1ac435a88130d9a 0x41c19f80bf12d2 0xb40ee81d90366))) (q (q (w 0x111c1e98d19004a 0xa64199849f014a 0x214205fc4290892 0x1b7c380841d0b9a) (w 0x25dc1a985730aea 0xfdc03180650a06 0x2fc2368119022e 0x112424f833f07a6)) (q (w 0x2fe1998429088e 0x9b4172c2f71925 0x131c38d8581161a 0x1c1c397899f19fe) (w 0x10a400488130cda 0x1ac433c86ab1896 0x42406d80d50cde 0x1a7608984990532))))))) (q (q (q (q (q (q (w 0xc5c3058531066d 0x16045d28b0d03b2 0xeb425e853189da 0x44419984990d3a) (w 0x10a400488130e26 0x1ac433c86ab1896 0x36c08980d50cde 0x1a7614c8109017e)) (q (w 0x14c2380c1091a31 0x2440987130222 0x1ac433c86ab1896 0xa6408481130cde) (w 0xeb41d783cd0a22 0x10a434e84450e02 0x44406a80db0666 0xf342884531817e))) (q (q (w 0x76a34ec793088a 0x30d40d9880504ee 0xa343fa84e31022 0x2fc19981130a62) (w 0x19f45d28aa28a63 0x2a8a05cc6ad0172 0x204c35480090336 0x14d432341ff83fe)) (q (w 0xcbc0ec87018c16 0x1c1e3558ba5161a 0x178c10f86410669 0x7743f185330336) (w 0x3174355870703b6 0x1cd2383c3f70cf2 0x2e9419782770d4e 0x2a8c0f2821904ce)))) (q (q (q (w 0xfdc08d870706da 0x7fc05c86f108da 0x14bc17085e28e0f 0x369c3058b07066e) (w 0x178a38dc26d161a 0x1b643f186410a66 0x3174355871b0672 0x1c1c02f81150cf2)) (q (w 0x7fc38e84ed0db3 0x36c06a8bc30172 0x14c423683f70532 0x2fc19984990852) (w 0x11b41fb81ff0f26 0x14c45e180b90666 0xa6405f80db01aa 0xebc3d447078852))) (q (q (w 0xfdc36c471b89da 0x3545e181ff08da 0x7fc38d842901b6 0x2e438e846d07ee) (w 0x10a406d80d51786 0xa6405f85310666 0x14441e6835283ff 0x2e437281ff02e2)) (q (w 0x36c06a85311786 0x1c1c2228299017e 0x2e940ed40bf8852 0xf4c33541ff83b2) (w 0x14c605f87c48667 0x14c236cc0250cd5 0x42436c811d02e2 0xf4c3de8877020e))))) (q (q (q (q (w 0x2fc21484470892 0xfdc01289768e0f 0x47238dc46d0232 0x26042818735804a) (w 0x1f8e2148449088e 0x1f243de87070f8a 0x127c38d4707817e 0x111c22483d310ee)) (q (w 0x1a7467f48138852 0x267c3e2892b09c2 0x10a408481111b32 0x35406d87c90f7a) (w 0xed24c0c0bf0e0e 0x12433e869d8d3a 0x14c40b884dd0236 0x35406d87c90f7a))) (q (q (w 0x10a423683f70e0e 0x2fe05f898110ee 0x2d8a298c8b30fd5 0x21da383c5730af2) (w 0x10a422384491796 0xcc415387e49303 0xb456e81dd04ee 0x10a42248981004a)) (q (w 0x160413b87e49547 0x2a8c06e80db0fc2 0x11a41a08877020e 0x1a622c0c0bf0852) (w 0x346438d4aa386d6 0x1c6e19f80a50fc2 0x15e42bb82890bc5 0x2b2608c88130db2)))) (q (q (q (w 0x2b2419f80a516a5 0xcfc24f80a50e36 0x10a4223844907a6 0x1b2a38dc581017e) (w 0x3743ee4ac98cf2 0x180c48f83b496a7 0x2d4a5e1c4e709d2 0x2aaa38dc71b017e)) (q (w 0x9dc19887eb09d2 0x43c16e88b104da 0x2b7424f80050fc2 0x6cc22383d30b02) (w 0xb40ec81dd0482 0x2fc21480db0892 0x1638d80630be6 0x7740028331054d))) (q (q (w 0x18c56e8449005a 0x16214871b01b6 0x16064c0817115b9 0x142c38dc3cd0cd5) (w 0x312c1b58793088a 0x19bc33c86b10d56 0x36c08881131b32 0x42408387e10b02)) (q (w 0x10a4234834110ee 0x16060b8811c8a17 0x112425e89818db2 0xd0428580dd088e) (w 0x21dc23481070212 0x5c4288450b8852 0x1e4c22283cd1797 0x36c06a80b9076a)))))) (q (q (q (q (q (w 0x10a43ea87e10fc6 0x2fc28584dd09c2 0xb7445940b9800a 0x15dc42e85e3050a) (w 0x145406e87e30af2 0x1428584e30172 0x17cc08780bf0852 0x260205cc7c5000b)) (q (w 0x1f8c43b81070212 0x111c22483d30172 0x1eec3de87c901ba 0x2e621480bf000a) (w 0x2fe2d883291105 0x178a285ca6b1085 0x127460583710a5e 0x300626389818762))) (q (q (w 0x1b6c36f86e70e16 0x24c33583530182 0x10a4234804d07a6 0x35f468d470b90ee) (w 0xfe44bb8025005a 0x242a649c4bb1456 0x2a8a68cc0f50596 0x270c35e81bb1302)) (q (w 0x2c3437786bb0d62 0x7641208ae904da 0xc012802d03ba 0x1341e980930e16) (w 0x324c43b842908d2 0x11a402683d30126 0x1f7235ec8770852 0xb2c161450b8a16)))) (q (q (q (w 0x2a8e34a810a8e17 0x602649c3fd0215 0x12741b885e30dde 0x1af42854d2b8762) (w 0x91c0cd81d68a17 0x1a6417b8aaa8d7b 0xbdc6934aab8976 0x1c2417286ba9a5f)) (q (w 0xdac4b486b105cb 0x90413682771556 0x9401681dd03b2 0x142c224470987a6) (w 0x2e43b98429088e 0x1abc3568c4a8a17 0x1abe1a986db0dca 0x1aac625c6e306a5))) (q (q (w 0x34fe13b8a7e9a7b 0x350617982cb0565 0x34fc4284d4981ea 0x23aa285c50b1aaf) (w 0x12fc3bf84b50cce 0x143c1978ce291d7 0x99c34c83f107f2 0x31344e14ce395d2)) (q (w 0x338e1368ce2989b 0x25dc34d80030215 0x19141fc869b8f26 0xf4c04988eb0c02) (w 0x357631f84b7009a 0x16c6bf4d638be6 0x10441f883a31a36 0x160c13b85d50b9e))))) (q (q (q (q (w 0x1e043078cf30ef6 0x12543bf830f1ac6 0x118422085f30ed2 0x1341b483d3069e) (w 0x10a423484bf096e 0x1a6a679c09310ee 0x1a6e25b83d30126 0xd4c3578c910dc9)) (q (w 0x15c601285708d5f 0xfc428781730d5e 0x134671869b10da 0x10a423483d3096e) (w 0x2a22357c09310ee 0x1f92372c4bf1a32 0x1a6c1f883f91822 0x2e467986af0dca))) (q (q (w 0x21dc2148469009a 0x1f8468c88588d5f 0x12fc35786e58eee 0x10a422384490a16) (w 0x292c5bd450b8172 0x73c2a646af9112 0x180458282c09497 0x8401481dc9923)) (q (w 0x33ce165877e99c7 0x1c2a649cc931619 0x34643b9470b851a 0x1c2e385877a9ac7) (w 0x338c0ec82770366 0x35f610980210052 0x35fe2bc85770bc5 0x1c2a6c0cd190f01)))) (q (q (q (w 0x134466470b84ee 0x24c43b842908d2 0x64c17d82a69b13 0x24c06f8d649b37) (w 0x368610e81dc9acb 0x1346d6c0931199 0x167460589769b67 0xfe43674db586d6)) (q (w 0x36de324864b0c12 0x36e6026809319f9 0x23326ddc5a50c95 0x36226dec04d01be) (w 0x1bca6c4c0d701be 0x279432282e307f2 0x19226dfcae70bb6 0x143a305c60b05be))) (q (q (w 0x6544664dc187e2 0x7726e1c04d0126 0xa1c6d980251926 0x324e0268dc3054a) (w 0xcce22383330891 0x10a42348c930891 0x173c41e4db390ee 0x149c2c18d2b0a5e)) (q (w 0x12742f18513069e 0x34ae13381910852 0x131c38686e106a5 0x32e44e144c787a6) (w 0xbf42638d2b0e1b 0xa8c0c983d305ea 0x36cc0018289054a 0x11a402684470892)))))))))) (q (q (q (q (w 0x142c6ab88770852 0x9a44e144c78172 0x12ec4e3426f84de 0xbe46ba4cb98986) (w 0x215e1d688569a57 0x24c6bac0bb1b79 0x2e46c44db388d2 0x2ec6d64dbd898e)) (q (w 0x2e46be87dc9b87 0xcca263cdbd098e 0xf543144d7d8852 0x37162ed86209b7b) (w 0xbd419682b10c19 0xa8c28786db0dc2 0x21b41f883f906a6 0x324c34d80030512))) (q (q (w 0x21dc2148469009a 0x355c22184bd096e 0x1b862148db28c1b 0x10a43068d890891) (w 0x19ac1e685088c1b 0x111c22280bb01be 0x11a402680930c1a 0x2e426388770852)) (q (w 0xfc41e6881c8c1b 0x2adc28480df0256 0x183425f8447088a 0x10a443b8469009a) (w 0x131e26380b90126 0x9dc0d9870b0fc9 0x8401481dd03b2 0x131c28580b90426)))) (q (q (w 0x2cc41848bd68427 0x4cc2068c690b62 0x5dc0b181670cc2 0x183c3bd87ad064e) (w 0xbcc6a344c78026 0x59c20686608a17 0xc9c0bb8b310c1b 0x131c3bd84cf09ae)) (w 0x84c43184db0c1e 0x385c8650172 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,50779349004302458756079641),(4,1805979735667294212),(8,1053962173398220933),(9,235),(11,1053962173398220935),(13,1053962173398220947),(14,657604719426961424),(55,119989023840511190087385094),(59,8560068465856640852101),(73,548888),(74,1216024130420334598),(82,391835709247488007),(92,6198651001501764984857),(95,1153061709319823535),(98,999887088206897294),(114,25389877416323669033009156),(149,15089819494550180372486),(150,8275537589216073184804686313168962),(154,9187550532977523703905),(156,122058341245070),(164,7674638250120938897544),(173,752161617823416390),(191,53330340872217),(192,27112816739),(193,26643054691),(194,27381252195),(195,140754200223957),(204,1315075283132653572),(205,1315079681447600132),(209,959366238378991749),(216,810742502202318980),(220,1324083581899038726),(221,1324114368627269638),(227,8560329705974398263431),(232,1035923583082487942),(239,14094074003),(242,98531291680769657035685929),(244,90713736257586),(245,508963938873499696),(246,6936791021115222950025),(247,972886384317628497),(255,88255421988844984502124548),(258,1806001728584532012),(262,62126567923729),(265,50779349004306307181355049),(283,579423041885843644115089301652),(285,16913375373),(292,508963937866604583),(293,136903694680233),(302,999917878961578119),(311,14610330271413866733609),(312,32988368994321),(325,1751932144374407186),(327,846779546632364201),(331,1139534964968611987),(344,26106183779),(364,572025878663045180),(365,50583374045252),(369,1819488887564034066),(370,118781573967617181285204012),(372,1135011022027194523),(374,124258908332187),(375,563017031214342189),(386,1053946228801650850),(388,1139539361270186146),(409,25692699230087530059710468),(414,80273342496835),(419,887298196832829572),(420,896305396087570564),(421,950348591616016516),(422,124804368744580),(424,178126521466949),(425,178125984538628),(439,1468220762757849094),(440,1468229558850871302),(451,1035945575865442438),(474,15053020595190753755202),(476,923326993851793540),(478,136904768659640),(479,932334193106534532),(481,53330475032593),(482,986377388634980484),(483,828755250907390085),(484,119860593524899),(510,3318039),(543,981902380739747986),(591,52232909922324),(597,936832844864536709),(599,1144036915261587611),(611,9408979010358151610392),(631,311992929939422362203222278210),(645,103914922221588),(650,5704802357),(664,828761299429081140),(671,103366241099924),(673,9408961004756541432034),(674,972895731307806868),(696,468412297619251205),(701,968375086297120921),(702,427889798859579414),(703,8191282214715092369552),(704,53327991832584),(709,1639378441600868428),(710,1639371844329504812),(711,1639378441399271468),(716,138554371571884),(725,13503521126143398363182),(726,13503584177088541343783),(731,139654017630414),(732,139654017630382),(733,131407076245678),(734,139654017433774),(773,69825297096763),(774,9408965499558397722784),(779,136900540309652),(780,1144052860663316666),(821,2804215883863232135172),(822,1751936540138848260),(823,1769950938648330244),(824,1886474563802689492889026456379398),(825,14765711573),(826,1126020316118089915),(827,1751958533056086060),(828,1823994134176776196),(829,1153060608666992819),(830,1842008532686258180),(831,945855437886095507),(834,1193512179262144556),(835,3318025),(836,3350793),(840,3318037),(842,3252503),(844,262470492037476332793191841836),(845,2150175606465360032563103698968582),(846,8275485590897981956027835883208736),(847,3318049),(848,3350817),(850,3219749),(851,3252517),(852,3285285),(854,3350821),(855,6788973838407178182750),(857,3252519),(858,3285287),(860,3350823),(861,1769972931565568044),(862,5922721114836959459402475278508036),(863,1044959372659425413),(864,1801471740275482642),(865,1819512527466643500),(866,1842030525603495980),(868,14352044320389790793794),(869,1819486138784964626),(870,14499618272979467206722),(871,307041169819187842248950251586),(875,3350847),(876,2804215883863232159750),(878,3219781),(879,3252549),(880,28412966877247718063005717),(881,3318085),(882,68176901996568),(883,3187015),(885,3252551),(886,3285319),(887,3318087),(889,14942340130748496445506),(890,14295441555),(891,47834460635158),(892,127008022667411),(893,15053034108739421585474),(894,342311506039324676),(896,4685936904520669290535),(897,3285329),(898,3318097),(899,8389484597),(900,11419163622716618433032129338637514679485189898245),(901,3407756811784545571632093632045097),(902,32039338435667140194697220),(903,3318109),(908,3318111),(909,2988683324600327651332),(911,80273342496875),(912,756685010740740136),(913,954843394345042004),(914,1134987379439861884),(916,1143994578694602878),(918,3285357),(922,310765968152494085),(923,80273342496880),(925,963850593599782998),(926,1035908187637710950),(927,684627416702812184),(928,80273342496864),(930,761196308224704647),(931,1053969319149895852),(935,810728206269186100),(940,1012666085185398941849200246788),(945,1148557009912176828),(949,37480722203628425615786028),(950,37783101318059662709923844),(956,38387564232378275183771710),(961,68725181653069),(963,1116968032187777040),(965,9150242661430939549736),(966,54429382639636),(968,8338811117012024787004),(969,123314344747336099095494722),(971,77380587498746592842129556),(973,4612122914324513988628),(975,140754468642997),(977,1153060609606910157),(978,8634058124478226407589),(980,1010191112096354314850010677252),(981,127008023134361),(983,3837386660635610390535),(985,139102651064468),(987,1153061707239112827),(991,7969952796733042827324),(997,31435871731119442756968455),(1003,2150098844208105591415721020260358),(1009,262472608284899506942170570772),(1015,1117012568181407864),(1017,1044962122311188649),(1019,9445872513899875238061),(1021,828761848581095571),(1023,554003234286264358),(1024,9408893421071692562594),(1025,7859069664260307075112),(1027,1035926878865449012),(1029,1116972980930379896),(1031,62126567981073),(1033,32039744336098752479805460),(1038,8275532635339373413657462557917188),(1046,572025878461669447),(1053,572025877991931983),(1059,20605184107797385848199119145862856708),(1065,14942367147398458343440),(1067,1567320846489067599),(1069,98531217857769513719308294),(1071,563017030140862524),(1078,463924093772251215),(1079,1139548160517644476),(1080,382835107532316694),(1081,12752191669),(1082,69827377741886),(1083,51682885672982),(1084,563003284902903825),(1085,140754200363177),(1086,69825297276990),(1087,382838957635182617),(1088,1148536666665402575),(1089,1153061709319880894),(1090,131401304367238),(1091,1071984270166614182),(1092,4685981958661636603942),(1093,51682885394454),(1094,999903583565783182),(1095,1130524467246309524),(1096,1153061709319864540),(1097,50583374045204),(1098,972894631594459269),(1099,1148557009912430812),(1100,71334740735372763992096820),(1101,977380083239649332),(1102,119307280253012),(1103,12950091770787864870978),(1104,1153061709319733436),(1105,21104030009139818081447655068085469228),(1106,833265447134494760),(1107,119307280056404),(1108,1148557009912398040),(1109,4464621033075656753200),(1110,119307280056406),(1111,968365188880334983),(1112,17114267814),(1113,17114267826),(1114,128103306166296),(1115,1044962122311327910),(1116,15503909033),(1117,572017632124526614),(1118,572017632124526662),(1119,140204511707358),(1120,833250051756556328),(1121,1153061709319864508),(1122,17114267829),(1123,122060287959175),(1124,140202229817479),(1125,118759605084296),(1126,2435078316766309433348),(1127,104463940657294),(1128,977380085454536756),(1129,118761551667348),(1130,7969952820925654245509),(1131,1139548159443697773),(1132,5132068656567198261872026636910624),(1133,96113661366432238636785710),(1134,68725584339004),(1135,968383332164452484),(1136,6936804533563641110676),(1137,12349489215),(1138,1153060609605738557),(1139,104465954054279),(1140,32038674249289998237212676),(1141,5152351084307246199882218994311192),(1142,633901773306272447823716139170),(1143,140202229817554),(1144,118757524668552),(1145,84122639433780),(1146,1139529467276443796),(1147,136903694426260),(1148,101715093651496),(1149,1044953874564694152),(1150,1841985443277717510),(1151,1053947328648847525),(1152,101715094102056),(1153,47834460618772),(1154,119307280253014),(1155,118761685926023),(1156,1139548704635600920),(1157,139100570427540),(1158,104465954103465),(1159,1148546560659128482),(1160,8117526762519073726612),(1161,1148557009912398008),(1162,118761685827763),(1163,1044936279962443912),(1164,69825498669118),(1165,14161477798),(1166,9335052421375286984858),(1167,563017029469773901),(1168,382843355748802580),(1169,140202632020110),(1170,1507491),(1171,1044959371518451845),(1172,118761551708308),(1173,980480551227332701892322541600),(1174,53332622934041),(1175,69827377725500),(1176,1044959372391325892),(1177,136901613223960),(1178,972878685320454277),(1179,9371909869178868465806),(1180,127558517170340),(1181,62126433837088),(1182,113260906021007),(1183,382851601616109593),(1184,999900833310261390),(1185,1139529467276443853),(1186,2271904730338006202848682145497134),(1187,122058542555278),(1188,1148557009912447198),(1189,1182079707477549035912689670677829907248103428),(1190,170161456337568176345753891790966115942406),(1191,8707908162155446968402),(1192,524937356153620029499798626329),(1193,9298212983020935807172),(1194,76171071437359852419358856),(1195,9335106447525834768546),(1196,76170960756907506736398469),(1197,101167217803412),(1198,572010484829143110),(1199,76776087722471079198212251),(1200,1126021967399051474),(1201,16980336855),(1202,1139538264241840324),(1203,990895282853150867),(1204,88859885123832280323784710),(1205,1053943480022483092),(1206,238708374114467845),(1207,77077654932444201771933858),(1208,137454121795771),(1209,77380587633867219133939732),(1210,16711876792),(1211,32039854985043497856811012),(1212,7674638263316085088398),(1213,69827377856604),(1214,563000534983155732),(1215,626461136084909589234153734276),(1216,6612379995671306050116424070217734),(1217,508960090515693600),(1218,53330475188249),(1219,563003283896442905),(1220,140754200363221),(1221,68723033899040),(1222,563012079385387040),(1223,4612194978515151822873),(1224,468430992672546863),(1225,1148555905367113890),(1226,12752191539),(1227,68727664943149),(1228,10805075984),(1229,1148557009912266936),(1230,508960090515308561),(1231,1787965337157812228),(1232,414377898519330836),(1233,122058542899360),(1234,572010484829167686),(1235,184665178586136593),(1236,68727664771125),(1237,129755728085129),(1238,277331515939624790701357154348),(1239,4169432557562009690129),(1240,103366442524836),(1241,120960776315013),(1242,8634116660276118233255),(1243,105011884277870),(1244,103366442524845),(1245,136901345706132),(1246,67623992074260),(1247,563000536660877337),(1248,54407860551667615931891737),(1249,1783483730447679532),(1250,563009333223923732),(1251,14610298737421724516418),(1252,563000536661000252),(1253,140754468692149),(1254,140202498285778),(1255,936845489248239752),(1256,828761849185280148),(1257,563003285439946777),(1258,120960776315090),(1259,8707709976289488437393),(1260,53332622835737),(1261,9371909852130196578344),(1262,1139548159443697837),(1263,16711663797),(1264,1139538264241578148),(1265,108307600261140),(1266,69825297104947),(1267,436895896656093206),(1268,17114800309),(1269,563003286044188704),(1270,140754603163870),(1271,1148555359906652350),(1272,137454121820307),(1273,3837242545447534395399),(1274,1745043),(1275,495453140528291910),(1276,32988100558865),(1277,563003285440167968),(1278,136904768684185),(1279,53332488618001),(1280,62128917282833),(1281,508960090381090833),(1282,62126568210473),(1283,4058752127208035762198),(1284,140754200363189),(1285,391859901389250585),(1286,127558517104804),(1287,1067415241476603952),(1288,136904768684213),(1289,7674633757517434462344),(1290,572024230469492830),(1291,136904701427878),(1292,8117414164280642797713),(1293,9408915964908889538722),(1294,118761685827731),(1295,140754200355000),(1296,69521204589670401026965672),(1297,139654017376430),(1298,314470321470415540720478142508),(1299,130857454854319),(1300,554003234286264390),(1301,69827377872990),(1302,136904701575352),(1303,1071953480082833553),(1304,1126004373065261234),(1305,124257968619629),(1306,1035944471051493460),(1307,1044962122310688903),(1308,1022420481855627428),(1309,8560172056895414370452),(1310,999903582626250897),(1311,936845490254913671),(1312,1153061709118161007),(1313,131403989008559),(1314,12349513903),(1315,8560329700476370092167),(1316,12349390911),(1317,1044962122311188615),(1318,4685981960860727042096),(1319,1148555358832672879),(1320,1148555358832025663),(1321,9664077865),(1322,122058140147872),(1323,9408893421071893889186),(1324,8117414159882596286597),(1325,684626311486185496),(1326,1071978770998018193),(1327,1134986279256465449),(1328,69827377872958),(1329,12683968544),(1330,138004548583588),(1331,9445872506202152796324),(1332,77380661348778229326250146),(1333,17114243225),(1334,16711876777),(1335,12148088853),(1336,262468981064678267941168398340),(1337,1153061709319749822),(1338,1076490610653593648),(1339,752191854459879465),(1340,123314603042287727034376258),(1341,138003206561990),(1342,1148555356550946997),(1343,62129588469808),(1344,1148557008368713906),(1345,968371786755506323),(1346,14429888659),(1347,3173137230899041058820),(1348,1134976383651840024),(1349,53332421550148),(1350,572010485097603104),(1351,727940178934465571109608914950),(1352,633902377326325248143867379760),(1353,617050326775963684),(1354,1153060607593251003),(1355,37480611392548597437677612),(1356,468430992672219143),(1357,1148536666665402566),(1358,7969930302377627287687),(1359,423386199231766547),(1360,1117015317564457080),(1361,1787942247749271558),(1362,1144034165945630846),(1363,936845490254913669),(1364,121501739794452),(1365,170159794802583351139189418821133040730156),(1366,1067415241476603984),(1367,572019282063188035),(1368,508960090381459488),(1369,4685981960860727042128),(1370,16912310332),(1371,8389484636),(1372,8560118005452407775367),(1373,120960709206197),(1374,118761685901510),(1375,68725651243067),(1376,9150521906049252991096),(1377,4169432591651031081001),(1378,69827176046639),(1379,6174711875),(1380,19949416080169151068422148),(1381,103366241058964),(1382,4132476041012858945552),(1383,127008492937429),(1384,14899929301),(1385,140754603188446),(1386,32038858743756181790359570),(1387,311992929976338370547801489474),(1388,68725651120160),(1389,8389361723),(1390,382828510462550021),(1391,3837386691975785865248),(1392,1135029716073300092),(1393,1513271053555212304),(1394,168797668150216573936684183442075429158916),(1395,8523702366),(1396,8523595835),(1397,4169450606598961078320),(1398,990910129817288852),(1399,9445872513898734149664),(1400,1153060609606778989),(1401,572024229395554336),(1402,69827377455136),(1403,108312969494662),(1404,127006345150639),(1405,414377896640176147),(1406,9408974522153566978238),(1407,15503909077),(1408,990909030104334517),(1409,990910129817288885),(1410,105011884277854),(1411,69826370846779),(1412,70730204196258027511496836),(1413,1139515171947372722),(1414,1819512527466668073),(1415,69822209974304),(1416,981902380337037398),(1417,4649056922773817245740),(1418,1148548762098712766),(1419,50583642480708),(1420,7859209291242790887558),(1421,1139547059999326328),(1422,76473266007791356970631330),(1423,131400163344478),(1424,122060489285830),(1425,122408425186410819356295234),(1426,119688342092277903713206338),(1427,1004420928631717972),(1428,1148557009912430780),(1429,121502545199136),(1430,436899746557460497),(1431,8560329703775375245478),(1432,119860593524848),(1433,122112280913831813676417028),(1434,1044953874564259973),(1435,68726725247067),(1436,68722698330144),(1437,972895731106570438),(1438,118761685926095),(1439,1044953874766020741),(1440,7969952822025031950483),(1441,12148088980),(1442,9334975842585475711116),(1443,9445881521098660233422),(1444,1153060609606459485),(1445,8523395679932774629508),(1446,6493974569610130817159),(1447,139654017458350),(1448,959370086871089316),(1449,810700715189280789),(1450,1468220762757849127),(1451,200665972908036),(1452,4132561606656395673604),(1453,8560081976655523119113),(1454,855785096216961193),(1455,130300517253180),(1456,1148538315999994054),(1457,68727664902197),(1458,1153058408234418329),(1459,309521886191391401975291953189),(1460,572025879736934494),(1461,77380661420840223558320302),(1462,127008090284179),(1463,1153060609606516909),(1464,131404995559591),(1465,972895730301075622),(1466,4169450606599229276177),(1467,7785255666367503343748),(1468,124255820685381),(1469,572019281996005438),(1470,118761685311583),(1471,1044942874816946247),(1472,77077212210583682084364422),(1473,172882219891445379294602827415091591757868),(1474,20771337580031890127038055711911231492),(1475,136905037242564),(1476,118761685950662),(1477,815243901531111464),(1478,120960776315028),(1479,136903963353236),(1480,7859128219301800099880),(1481,136904701427847),(1482,12752191527),(1483,136905171460193),(1484,414377900465627161),(1485,19949194593122984313012228),(1486,136904768676024),(1487,16711868600),(1488,12349513901),(1489,563003285842878496),(1490,1315079681783144452),(1491,137454457340082),(1492,990910679573217413),(1493,68725986992195),(1494,17181909208),(1495,9445881505702812704928),(1496,120960574963860),(1497,810740302977540228),(1498,1148545463832297679),(1499,846777897163497620),(1500,69825498636355),(1501,959354691829006472),(1502,140202162692249),(1503,968361891083747464),(1504,130857454854359),(1505,1010197460063806521014512951362),(1506,1139510223473770644),(1507,118211594469471),(1508,8560239617486827618436),(1509,53332488618009),(1510,8560329700476840345736),(1511,1787953244006555652),(1512,8560253137630484283478),(1513,129757943079076),(1514,139102516822164),(1516,16711491737),(1517,136904097587413),(1518,137997233012830),(1519,828755250437587089),(1520,1148557009912316094),(1521,7969952822025636069509),(1522,76473265944723366846775390),(1523,2039961),(1524,140754200355032),(1525,999917878962151559),(1526,139654017573038),(1527,8744680027829260558468),(1528,1841997539046645766),(1529,139102651064525),(1530,508960090515251217),(1531,139102651064473),(1532,118761685901447),(1533,127558852354183),(1534,9482775003198496850098),(1535,572025879736934462),(1536,3880773413854803019972561787611271158955393030),(1537,120960574726297),(1538,990910679572709523),(1539,118761551200403),(1540,127558852575396),(1541,69826371084375),(1542,1044953875101647046),(1543,138554371571901),(1544,508967238012370985),(1545,6308945987),(1546,8523538499),(1547,68723033915428),(1548,121502545084448),(1549,8228220748206714683528),(1550,752158315597078536),(1551,563003285440184388),(1552,76473782516625421979000994),(1553,14698610903),(1554,11946737727),(1555,122060489294039),(1556,62128917037073),(1557,8560329682881567031432),(1558,9408965504507206680751),(1559,972878685320454279),(1560,855775196853583954),(1561,981901280825409620),(1562,17114218662),(1563,53330340872209),(1564,140204711993439),(1565,127005942497449),(1566,972895729361166471),(1567,11878776892),(1568,954847243642388564),(1569,1139548160517439581),(1570,887310292400414868),(1571,4685936918815998386255),(1572,2515298598550982996049172416266306),(1573,222656205463556),(1574,32040297616812779986280454),(1575,68727664771117),(1576,887308094182588581),(1577,88859885128367218314510342),(1578,15503769769),(1579,69827377725493),(1580,981897982155882520),(1581,77380661434355422365843618),(1582,30830486412040401280090116),(1583,633901773896631326170330546338),(1584,563017029805056045),(1585,828750302635262097),(1586,1017926228882333860),(1587,563000534513369133),(1588,16040902799),(1589,138551150149807),(1590,1468229559052197894),(1591,32988368936977),(1592,572010484829167638),(1593,136903694426133),(1594,2576128491667288936085707345477676),(1595,129757941899301),(1596,70124745022643199228035236),(1597,572010485164728345),(1598,1153060609606779053),(1599,1022438075987951764),(1600,184665178586120209),(1601,137451705696443),(1602,950360688592978068),(1603,53332622811168),(1604,17181909161),(1605,1139538264241643693),(1606,14430150804),(1607,127557644738724),(1608,1130504673486168158),(1610,626473221911560921773664239648),(1611,9335178463333262827537),(1612,1153058408234393753),(1613,1153061705090981983),(1614,9408911456363406213310),(1615,1004372544080191591),(1616,4686036006804967399511),(1617,572025879535558743),(1618,101165338624136),(1619,563003285574426644),(1620,170159794802575921080843803880496147316780),(1621,4464607518428148080678),(1622,8560118009301034016903),(1623,14295908505),(1624,126452360929359),(1625,8744801644812892143752),(1626,8560307182478032404616),(1627,136904768684201),(1628,119688268305299409180672066),(1629,828755250907390100),(1630,508960089911697440),(1631,103913848479780),(1632,1153061709319676092),(1633,1116976830227726456),(1634,12839492372788973043793),(1635,1135008822265348120),(1636,4685909891720273322016),(1637,12876304794493026664514),(1638,2515281262251981731508037960171586),(1639,15973802199),(1640,262463237744553761983627837444),(1641,1071983716921057446),(1642,15973802153),(1643,5132034008152693178374542444535970),(1644,76473819410093776913637538),(1645,19948161548430509430849540),(1646,19948751844240868136501252),(1647,163426221028544491710826299398),(1648,32038674249289998237229062),(1649,468400752277233669),(1650,16711868585),(1651,572010485164728352),(1652,436899197473169440),(1653,572017632325853246),(1654,119860593524832),(1655,1139532215585275928),(1656,122060287959187),(1657,1135008823070654488),(1658,1153060608667254963),(1659,12148138137),(1660,4686022496006420889679),(1661,103366241099940),(1662,19949194593124084025966596),(1663,119687567288493311217205314),(1664,13503521126143398363185),(1665,9187532495485310148770),(1666,77078245444454833737531554),(1667,990909029164458132),(1668,120960574496901),(1669,8117526774614708363397),(1670,1071983720075411625),(1671,563003285440184340),(1672,12818284576),(1673,4612235519711716900941),(1674,572025878663061566),(1675,1135006623040782460),(1676,16980025497),(1677,262474119257666047147430658054),(1678,4685981958661636489264),(1679,122060220809369),(1680,108308070047764),(1681,20771479616327491572077834781940203566),(1682,120960574963733),(1683,68726724984891),(1684,4169459613798484017169),(1685,68723436593188),(1686,8707908162161353261224),(1687,8389492795),(1688,549493036447842323),(1689,828750302635163781),(1690,65289336792998573841121414),(1691,18777597050402363529304283675741339692),(1692,68726724976693),(1693,999917878961963174),(1694,161083554308100),(1695,62129588469801),(1696,815249399357800509),(1697,2251609936497372893390938420232236),(1698,104464947396761),(1699,90713736257556),(1700,99517748944957),(1701,1842030525804879918),(1702,8560257638483614703761),(1703,1044949476047913093),(1704,891803995416363143),(1705,108862792409223),(1706,3837161484502867968005),(1708,53330475089945),(1709,97318457409577),(1710,22655293802982244986090701982706837635220537278487),(1711,68726725238869),(1712,11878776864),(1713,139100368404504),(1714,3136185196506557620230),(1715,238717171012993045),(1716,752161617890566214),(1717,508960088367898649),(1718,69827377856572),(1719,572010485164728400),(1720,129757540286501),(1721,810742502202318997),(1722,25692293401736050794225685),(1723,572024229798355023),(1724,68725584339012),(1725,1643872141999194156),(1726,26297272820359286904373252),(1727,7181320242),(1728,1144053405720756248),(1729,8523726907),(1730,2535563670948496279326199804018734),(1731,68726725271643),(1733,210472778815035258179799793668),(1734,21104009714348698342952134173939826754),(1735,3468402264857574121497),(1736,490945691066671136),(1737,9408974522153567109310),(1738,16980304085),(1739,1010196855158174857030877593632),(1740,15089828501747556081668),(1741,29140078370836),(1742,307041169819187842248950194242),(1743,1639378441399312428),(1744,4021858607171692167176),(1745,12752167081),(1746,2150158270771006118243477641109550),(1747,1819524075560099884),(1748,1010193228122421062065237540896),(1749,4169459613797343174701),(1750,108099036648620036),(1751,563003286044188697),(1752,314468810091802611547632033836),(1753,232759024658543926704322306069),(1754,21103786607845173499537319535644786692),(1755,21104009714348698306058638328865505342),(1756,2619671858843062804484),(1757,572019281391763503),(1758,563000536124137532),(1759,2576098779594782961553203148513298),(1760,436900846203625504),(1761,108099036849946628),(1762,68726725247027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2610774,get4 s2610774 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2610774 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7624f9c04913e5 0x27cc236804b008a 0xcdc13a817493e7 0x64c14f8da7066a) (w 0x84c271883c97af 0x136c569470b8e16 0x175428086ce9927 0x127c6cd83d30ed6)) (q (w 0x7ac69f84470892 0xf542ea4d5784ee 0x25dc6e3c3cd1b13 0x1b3c1eb8aea9b93) (w 0x372e569884295d7 0x149c5d9c0371765 0x173c18488d69b9b 0x59c2cd8c690b62))) (q (q (w 0x183c19381770cc2 0x4c3b988430f3a 0x59c2068cec91af 0xc9c0bb84d70cc2) (w 0x235c31687731086 0x9dc26d84971b96 0x1c4c6e386cc8c5b 0x7ac049862d09da)) (q (w 0x1264575462d84ee 0x18b442048d783d6 0x24c21488d7088a 0x36241da462d84ee) (w 0xf543b54aeb94f2 0xa7c19d85050baa 0x2bac09589f30326 0x355c13b81eb1a7e)))) (q (q (q (w 0x27ca575c4dd0852 0x140c095833b053e 0x34fc57584450f26 0x10a46ab827703d6) (w 0x1dac17d833495d7 0x30442ea864307aa 0x27ca6c4c27703d6 0x1bcc350812b17ae)) (q (w 0x139c6c483cd076a 0x2bac46b862d088a 0x9dc69f81eb1aae 0x84c05c80930852) (w 0x62c15f462d8e16 0x139c4bb46a1831a 0x7ac2c6470b89d2 0x99c3938aeb876a))) (q (q (w 0x366c3eb866d0cfa 0xa8c14482a7032a 0x1c9c133867697af 0x114025858d03b6) (w 0xfcc1fd846d1822 0x188c5eb897707ee 0x2ad40ca85db050e 0xbf46cd82a70546)) (q (w 0x1b8c0c04bd78c36 0x130c5eb418186a6 0x24c2238449093e 0xf543354bd78852) (w 0xa6c2ed84430c4e 0x37c214829d13e6 0x15f2313c09301ae 0x27cc4cf8cb9119a))))) (q (q (q (q (w 0x24c06b80df0852 0x189c2228ab51aaf 0x10a430d829d0536 0xf54575429b97ae) (w 0x2c3446e8c670c52 0x10a46bf82fd15b6 0x24c09586790e62 0x110c14d80d701be)) (q (w 0x1634314429d97ae 0x1cbc2f1860704de 0x1b6c37186df0562 0x12c0ed853d06a6) (w 0xfdc1fd846d008a 0x35fc06f809315ae 0x27cc14f81930886 0x24bc46e8dbd0852))) (q (q (w 0x110c14e89f3053e 0x18b45eb84290536 0x25da313c0b90426 0x138426e862907aa) (w 0xa744f9829f0c4e 0x2f5c06f80930886 0x84c316829b1afe 0x11b214ec4290172)) (q (w 0x1a5c313c3f70216 0x10a40958009076a 0x2606b80df0126 0x130c13382771951) (w 0xcd46d384ec8e5f 0x1bcc36687130e5e 0x1cbe2618499097e 0x1b540ba831b066d)))) (q (q (q (w 0x5d636182050d3e 0x60e2c681830e55 0x5d43038d270bc6 0x76c29e827504ce) (w 0x11b460880450096 0xfdc1f983fb09d2 0x10a46bf80930e5e 0x188a102c4c3097e)) (q (w 0x220c1c5e30306 0x355c0c9829f040a 0xa7422284990986 0x2e45eb829b1afe) (w 0x816214862d0426 0x42c276870108d9 0x25a436687130d26 0x76404986f30d6e))) (q (q (w 0xa6c28183368537 0x9436582e305c2 0x1b6c1a98003005a 0x127c04986f30d92) (w 0x10a4223844907a6 0x9435a89688537 0x42c4668697005a 0xfec23685370182)) (q (w 0x177c049829b07ee 0x2cca14dc4290892 0x44f98c4b0d56 0x11241e9829b000e) (w 0x84c05c8429088e 0x2e4372429b840a 0x2b5a14dc29b040a 0x304441e429d87a6)))))) (q (q (q (q (q (w 0xa741f983fb05c7 0x2e40498d8d0126 0x84c24f829b1afe 0x10a4223844907a6) (w 0x12c69e81fe8537 0x41fb846d008a 0x18b60008977053b 0x312434fc327149d)) (q (w 0x1fac3f286b58c1e 0x1b5613b8c948d97 0x1b2c6c086b5098d 0x111c25a8501097a) (w 0x138426d80930852 0xa6c2718a8909ba 0xa6e10282130172 0x256c4e8818914ad))) (q (q (w 0x1fa44358cf3051a 0x358c3ee46b58026 0x372235ac0d10d6a 0x1112365cce30126) (w 0x1b9613b86cb11ae 0x24c21487e10fca 0x1c0635a84e909ce 0x1cbe015809312ed)) (q (w 0x2b244ad819113e5 0x1ddc6bf82cb017a 0x80e06880930406 0x1dea52bc5e50a41) (w 0x1b92380c7011a32 0x24c21487011a7e 0x210435a84e909ce 0xa6c10282130172)))) (q (q (q (w 0x140436584448d6b 0x166c3f28c1104ee 0x1f8430783270cc2 0x138426d84290fd6) (w 0x1dea372c4dd09c6 0x9dc365470194d6 0x10a41018d810e02 0xac26e84e309c2)) (q (w 0x183c36a84c68d97 0x12d428085031b02 0x136c21486cb088a 0x138c54486e509c6) (w 0x84c05c829b0d6a 0x164c0d8429b840a 0x1ad613b85d4898f 0x852365c55f0a99))) (q (q (w 0x4c4ac42158026 0x1b9600987468dab 0xc22380c01312d5 0x4c18243098026) (w 0x1d1e0098952860b 0x243a47fc01311fd 0x4c4ab490f8026 0x255e0098a6892a7)) (q (w 0x42400c0131001 0x4c47640118026 0x5e009801691db 0x2c2200dc0130035) (w 0x4c61049598026 0x29a60098c5e92d7 0x2c72544c01318b5 0x4c11b4aeb8026))))) (q (q (q (q (w 0x1e9600987a4846f 0x335a584c0131a05 0x4c6824b1d8026 0x26d600989b49667) (w 0x33624b7c01312dd 0x186c14d40138026 0x2adc42c4bd783a6 0x2a3e10f8a8e9843)) (q (w 0x1b02625c2210335 0x1aa415885e305c2 0x361c46e8c4b0d46 0x1455b872f0942) (w 0x1c01584430536 0x84c102829d13e6 0x178a170c42903a6 0xd4c05e86db0562))) (q (q (w 0x10a439784a1170a 0xa6c00280930426 0xac6170802b03a6 0x15f2101c2030fc1) (w 0x84c17082b11b86 0x14102802b0406 0x7fa158c42903a6 0xb86236804b008a)) (q (w 0x15f64f98ba503ca 0x15f46e1837108d9 0x1c4c38b86a50dda 0xebc1ea897b09da) (w 0x1421482b1075a 0x74c14d82050426 0xb82158c02b0886 0x1a3c36486a907ee)))) (q (q (q (w 0x407082030d1a 0x346a170c093000e 0x24c6e1846d07ee 0x1b341fe86268afb) (w 0xa44b486b10d6e 0x24c2be80030042 0x1aa45d2457d85c2 0x2e6c34789f30f96)) (q (w 0x24c102842901c2 0x11b2313c1d3000a 0xeb41fb829d1b86 0x1a3e008874e853b) (w 0x1b9c0f2c1b503c9 0x11b434186810d76 0x75c0ee8dc300ce 0x7940ed46a993e6))) (q (q (w 0x1c05d806708da 0x19dc343869101c2 0x66c35186ab0dce 0x5cc17f83310d52) (w 0xf341ea85110c52 0x138410280050e5e 0x2f5c610821309ba 0xac0e984bf15b6)) (q (w 0x75a003c429183e 0x1aec0cd80e1836a 0x1a94586862905fe 0x2b5c389871907aa) (w 0x81410982b109da 0x2b6c00380050126 0x10a40e984450056 0x312c13381d683cb))))))) (q (q (q (q (q (q (w 0x1ea429986ad0d8a 0x2f4627846d0bc6 0xebc2508d870176 0x84c15881e50c4e) (w 0x1c0028093040a 0x74c222802b15b6 0x1114015829d0852 0x81410980050852)) (q (w 0xfdc56b41e583a6 0x8142148cfd08da 0x126400380050126 0xa7626181d30426) (w 0xac608582e50d25 0x9dc55583f708da 0xc671826704da 0x126426182e1053a))) (q (q (w 0x814109842903ca 0x1c0e980050126 0x2ad41428d4083cb 0x7943bb87e11afe) (w 0x2f5c10280050852 0x75a0f2c0d103a6 0x9d417f899716ce 0x19c18c83171b4e)) (q (w 0x14cc29781ff14c2 0x33f405e846d0bc6 0x13a437982e10c4e 0x139c301891f0afa) (w 0x1a243568429040a 0x1404981e51786 0x2aaa05ec1d30426 0x338c133826d04ee)))) (q (q (q (w 0x10a43978445017a 0x139c00380050126 0x180c48f821309d2 0x338a003c1d303ca) (w 0x80c55a8a610656 0x1421480070aea 0x7940e98bd7040a 0x18740c085e2800f)) (q (w 0x14f40da870c817b 0x11b446680c1017a 0x18b456b83f707f6 0x2f617f82f70126) (w 0x5d6133827502e9 0x6060eb8d3d0335 0xcd40c082471899 0x5d60c1860702ea))) (q (q (w 0x14dc2eb8b590c45 0x1b741a9417582ea 0x9b419a831b0da6 0x3040ba81fd03f6) (w 0xfec2368c11119a 0x18b456b83f707e6 0x1410280bd0126 0x329c109849f0892)) (q (w 0x10a400384470986 0x9dc15840bd83a6 0x774236826704da 0xc01680250e12) (w 0x130c224862d194e 0x814003849f088e 0x74c00280930426 0x13a44bb41758852))))) (q (q (q (q (w 0x140498175017a 0x130c109849f0892 0x74c2148007088e 0x2ad41428d48800f) (w 0x1c3bb87e11afe 0x2f5c10280050852 0x160e9829b03a6 0x1c92003ca431665)) (q (w 0x2e43b340bd8036 0x2e643c04175800a 0x5c34741818fd6 0xd3c3c841838036) (w 0x80e193896e83cb 0xc9c45985e90cb9 0x2f7c5c08166840b 0x84e3a283271166))) (q (q (w 0xa6e1d683af09d9 0xa76008801b0e41 0xac6068830f176d 0x1d62170c1770425) (w 0x10a43b487df01aa 0x2b6c56c86c285cb 0x15f6164817489db 0x160c2ed81e90a51)) (q (w 0x17cc33441e98c4a 0x18b654c8c528c4f 0x2f3a347c0890081 0x176c67f82a118ce) (w 0xbf4314862507aa 0xcda354c7d10f76 0xbf4276833b0486 0x1aae17e862889db)))) (q (q (q (w 0x81631384db0409 0x46c33e804908d9 0x10a40b880d51b32 0x6942b68a3a8d83) (w 0x1bb62ed82a08db7 0x1da22bec2cb0af9 0xed2384c77f1352 0x2b1c5e586c1079a)) (q (w 0x224c21484450056 0x8145a187d28e1b 0x224c06880050afa 0x2f7c0b987608e27) (w 0x1e0443587eb09da 0x137438680d1040a 0xac38986a909c2 0x10a42228ac71126))) (q (q (w 0x189c3db44ed800a 0x136c3c08709064e 0x1c4c27084dd0e1a 0x1bcc1ea86aa8c4f) (w 0x814276886b0fd6 0x1c4c3548627059e 0x224c2228ac70056 0x1421484e109ba)) (q (w 0xadc2f68524840b 0x189e2b08c0889db 0x2f600880170179 0x1aa617a82fb0d85) (w 0x1f4c4ad81ab1001 0x224c06880050f0a 0x3445a1857d051a 0x2d4c3b947139126)))))) (q (q (q (q (q (w 0x14a42b087748e2f 0xfdc1fd81910a6e 0xbf456b85830542 0x1da42ed85d70d56) (w 0xd3c56382050e12 0x5d43898429088a 0x11b4084866a8e5f 0x1cbc06a8ad707ee)) (q (w 0x11140158ac7040a 0xa6a397c8930852 0x3154172829b8e3a 0x366414d474586d2) (w 0x1aac3b4874508da 0x2b1c102872f07aa 0x224c21484450056 0x207214dc1750e26))) (q (q (w 0x10a41b48c5505ca 0x11b46cc881c85cb 0x128438480dd05ca 0x5d414d83b1075e) (w 0x10a4222802b158e 0x189214dc7131126 0x157c3e342e58dda 0xfec0c885370a52)) (q (w 0x175c56b82a107ee 0xf5431288dd0bb6 0x1eec35582fd0b06 0x1114389834f158e) (w 0x1c2600282050852 0x1c4c26d82e10fd5 0x1c24167889301a2 0x34f40cc429b8536)))) (q (q (q (w 0x176c63382a10e13 0x1aac17e83d50c4a 0x224c222802b0536 0x81442080050852) (w 0x138426e870c840b 0xc3c2b684ec8537 0xd3c22380d1034a 0x5d41028429088a)) (q (w 0x6340c482b489db 0x1c366348166856b 0x1f4a389c329175d 0x183c003472f94d6) (w 0x6f41918d44800f 0xacc15a89530e5e 0xa34002889301a2 0x13b610284ed0afa))) (q (q (w 0x1cbe3bd80dd0fc9 0x255a3a2c3291859 0x273459847918e26 0x144420d87428f53) (w 0x31623dbc16b02f2 0x4c409982150122 0xc24677815702a6 0x1d9430787450b5e)) (q (w 0x198439787b70e1a 0x34430784db064e 0xb3c10940919126 0x140bb87b78f9a) (w 0x24444980d109b6 0x280c3a547cb8536 0x23e4109817b02d6 0x2245a2481d8f76))))) (q (q (q (q (w 0x1e1439083090022 0x9844428c63059e 0xf2c0044885881a 0x4cc4428043002e) (w 0x198420680d1025e 0x136c193816302ce 0x20740bb84dd0c1e 0x224c06880910f96)) (q (w 0x2626d80050536 0xb82048c7171125 0xbec34c429b859e 0x1414d87c485c3) (w 0x24444980d109b6 0x2627682050012 0xb3c048c1771975 0x60422380d1040b))) (q (q (w 0x10a427680090fa6 0x36c3604009800a 0x13b60d28cfa8303 0x15f446246c1861e) (w 0x20762b685288f97 0x238246ec07d0e41 0x2386192890f060a 0x126425f84c315ad)) (q (w 0x25be04d80ac92d3 0x31a251dc1810fc5 0x35140b38b45838a 0x1d2c0bc8a3b0ed2) (w 0x1f942cd85d304f6 0x1fa4193860f0cc2 0x138425f85010f26 0x1eec3ea800909b6)))) (q (q (q (w 0x1f2c3ee87cb000a 0x14dc0e288368f97 0xa8c14285df186a 0x25a41fb83fb05fa) (w 0x1fd43e582990e2e 0x2425f80050f8a 0x39c079874092d3 0xa6c19388e716a7)) (q (w 0x12fc3e28969059e 0x25a600484db000a 0x19843bd859b1891 0x2d663bf83270c1e) (w 0x138428084db01ba 0x2428a8499097a 0x1f8c5ac4b678f96 0x2d9c28a84e109b6))) (q (q (w 0x2424c8501097a 0xcc446b47e38f96 0xb408e82a7107a 0x10a42248847004a) (w 0x1f8c3b987170fea 0x25a43e582990012 0x84e10987d08f97 0x174c16f824d0635)) (q (w 0x1f8e13d880f0676 0x43c3e88cc70425 0x203e09882148427 0xc240ab8153011a) (w 0xa54079872496b3 0xc9c459821311ce 0x43c3e88cc702ee 0x221404b87488427)))))))) (q (q (q (q (q (q (q (w 0x19843f1812f0266 0xc9c3db823702ce 0xa6c307878502ee 0x1e4c36b89690426) (w 0x140c087809309c2 0x1400484b50a02 0x1d2211bc4db0f96 0x59c3e680970fc6)) (q (w 0xa6e0bb8721064e 0x22c40b38b450cc1 0xb3c3078177064e 0x39c079829b0f6f) (w 0x140c2808213046e 0x13843c980050dae 0x1f2c004810f0126 0x1eda109c4db12d2))) (q (q (w 0x143e287cb09b6 0x84e4b482131082 0x8de191831d0429 0x14f40d982c51742) (w 0xfdc1fd8c3b109e 0x210a14dc28d0f72 0x1f2e1098009097e 0x1f8e2708a3b0f25)) (q (w 0x34436783d30891 0x1264214890b0536 0x204400287d30012 0x15f410987cb10d6) (w 0x84c40887810fc6 0x235c432429b8012 0xb408e82a70662 0x1f8c3e58847004a)))) (q (q (q (w 0x112410980091022 0xa6c3f5842901ba 0x219214dc2130f02 0xbd417d869904d6) (w 0x239c18a83370672 0x81407980e70e52 0x140c25e8d190fd6 0xb3c408849909c2)) (q (w 0x1f4c3e5886b0536 0x210c0048213000a 0x363c46640098426 0x11a4286802b009a) (w 0x224c05d8445158e 0x1122102c42910ee 0x10a40c08d990e6a 0x84e360877e8303))) (q (q (w 0x1e4a14dc1750ed2 0x140e0c0850f07e2 0x11a41a0829b02e2 0x10a410284bf10ee) (w 0x16c0f742058012 0x224a0f7c11d0a1e 0x10a4234804d1aca 0x15b41d0429b90ee)) (q (w 0x1e4c0958903069e 0x1254287841107e2 0x145422085f308c2 0x1f2e214846906d2) (w 0xd3c042856d074d 0x5cc3a18d651206 0x12540ba829b0f96 0xda422085f308c2))))) (q (q (q (q (w 0x21dc2148469009a 0x2e6214dc009040a 0x11a414d81710a06 0x10a410288770a2a) (w 0x16d452e42058012 0x5ac65d429b89fa 0x140e44980d10a1a 0x1c6a3e5c02d0665)) (q (w 0x142422280bb0056 0x11a402680931126 0x368a38dc8770852 0x1ed43f480f511c2) (w 0x1eea3f1c8f90fa2 0xc444ee48479a32 0x1b043c488858406 0x67467d48cd8c1e))) (q (q (w 0x1f8c4668846833b 0x27c02c47e391f2 0x12fc3f14059837e 0x24087871b096a) (w 0x2daa0dfc005040a 0x5cc4ce47e389fa 0x85414d8016919b 0x23404780890e42)) (q (w 0x55c098812f0266 0x5a0a9c78502a6 0x50c27e80af0846 0x25c467816709ea) (w 0x54c07980e70e42 0x3594224867105e6 0x43c049832702ee 0x23343a48083096a)))) (q (q (q (w 0x11a402683690f9a 0x43c38d88770852 0x81400481bf000a 0x10442b683a482a7) (w 0xd3c23483690a1e 0x1cda14dc4290892 0x3cc073832711ce 0x21c14d816b1976)) (q (w 0x233e08786e1059e 0x2dc0ab827f0611 0x21da46bc423011e 0x81400481bf119e) (w 0xfe434d48cf82a6 0x141c33883310ba6 0xcc6224804d0126 0x1b8419880870535))) (q (q (w 0x6fc214846910ee 0x54c102810f0e36 0x18f20a9c009119e 0x2d0c3ee41bf8462) (w 0x3b407f873e840b 0x54c46287dc8537 0xcc42be87dc8663 0x13f4676433182a6)) (q (w 0x5b43aa48cf89ea 0xe9c02d8085023a 0xda4224834f0ada 0x12543b9871708d2) (w 0x17cc21484610882 0x1f1419882990012 0x32ea470c153000a 0x43c6b2490b96a6)))))) (q (q (q (q (q (w 0x112414487ca92d3 0x25a421482a3054e 0x28ee02687f505fa 0xbcc67685970c75) (w 0x1edc33884f509fa 0x80c307810f0fea 0x1ede25a82cf0f3a 0x2b1e22487cb0549)) (q (w 0x11225a2c3110c75 0x21044b484470f6e 0x10a4234804d1476 0x238443b80050f8a) (w 0x54e004833102a6 0x3592198c4f519d9 0x238602687b781ba 0xa9a4b4c2951875))) (q (q (w 0x5c14e47cb8f96 0x14340c08792853b 0xdac421818182e2 0x15f41468c3b109e) (w 0x11a400287d30fd6 0x2440888770852 0x5c40f74a3b82a6 0x11842208843092a)) (q (w 0xd3c23483690be6 0x10a43c080dd0892 0x2d9e2d085d283df 0x54c3c081ef1475) (w 0xa3461d41ef8012 0x1404887d29477 0xb5407a815303de 0x54c00287d303de)))) (q (q (q (w 0x7bc08786e096d7 0x54c5b587eb10ee 0xdac34d46e18012 0x10a42238449009a) (w 0x30ec2f687f296d7 0x43c5b54b818ace 0xb3c5c0884f0dc2 0x10a4234836903de)) (q (w 0x143e9800910ee 0x260a9884302a6 0x321c6cc83f10769 0x44406d850f151a) (w 0x1fca0a9c34109c6 0x59a0f7c73d0ace 0x8dc48646e1862a 0x138c3e24b6b92a6))) (q (q (w 0x1f425c2c0050012 0x2e438d84bf108e 0x2e143e28175000a 0x36c33e4175800a) (w 0xd340f7471b81aa 0x14fc4e88b6a83df 0x14fe14687650efe 0x2aaa423cb4302e9)) (q (w 0x2072555cbff0b52 0x13b417986230b06 0x11241a78603034a 0x2dae004842901a2) (w 0x1b3a5c2c33f12ed 0x224c1e984e316d6 0x112419f84e909ce 0x211c004842901a2))))) (q (q (q (q (w 0x16943234b6b82ea 0x21344a984ec9737 0x32e44a64ba58f42 0x21d408583190d2a) (w 0x1341a08ae90c06 0x2443b842908d2 0x2ebe10281748d2b 0x32ec0b58aa31255)) (q (w 0x1341a080bb175e 0x2dac43b842908d2 0x24ae0ba82d5021e 0x5ac28783f10d35) (w 0x224c22482051976 0x10a4234804d1256 0xb540878b6b10ee 0x3662102c0f502ea))) (q (q (w 0x1a5425d83b501b6 0x11a41a08603123e 0x10a422480bb088a 0x28ea34ac00910ee) (w 0x1a52495c7750afa 0x10a42348a2b07f2 0x34442346958012 0x2a8e2148449108f)) (q (w 0x253605d84431299 0x14bc2f180c11b7d 0x253444984bb1a36 0x28ac48f831907f2) (w 0xd04574860310ea 0x21dc2148469009a 0x25ac48640c18012 0x28ec42687a1174a)))) (q (q (q (w 0x1c9c2c58226921b 0x14bc2f1828b15aa 0xcbc3048c0b142a 0x36dc3678319065a) (w 0x24341b58213023a 0x10a4012802d004e 0xf4c25a834115d2 0x3002013c28d1922)) (q (w 0x19f456486f10e22 0x11a4026834115d2 0x9c0ba42138852 0x84c102842908d2) (w 0x304423889307a6 0x2a8c0048b6b10ee 0x36d43bd40278afa 0x9c00181071256))) (q (q (w 0x10a4234834102ea 0xf4c5b5820510ee 0x2a8c00488471126 0x942c08d5c804f) (w 0x15f464840c18be6 0x17cc31f828d11d6 0x41c0608d7c82eb 0x211c449802702ea)) (q (w 0x1341a082051546 0x2dac43b842908d2 0x138c3ee40278012 0x3352060c0270012) (w 0x1e4a0bacc551446 0x1f7c3ee8c4711fa 0x1f5408788f91702 0x1341b480050f76))))))) (q (q (q (q (q (q (w 0x21dc22480bb08d2 0x3042148009088a 0x2acc3f24205804e 0x26044a583d7079e) (w 0x1bc4388885718ba 0x54c06d871b1592 0x1a5405d82050ed2 0x9c3ea8449088a)) (q (w 0x10a4234804d15d2 0x81600480c110ee 0x1eec22185030fb9 0x1a6c3ee4213800a) (w 0x1f7c1b582131126 0xda408788f91702 0x10a42348877009a 0x81401380050f76))) (q (q (w 0x5c46e042058182 0x60621484690302 0x21dc10287690fba 0x9e01387d50182) (w 0x21c22480d11949 0xa82060c2cf0852 0x170419a42058442 0x188c1778da70c8e)) (q (w 0xcd2109c60305fa 0x1dea113c6471a02 0x139c27486f30426 0x2401380dd0a2a) (w 0x30421484c30892 0x140e06e877a8517 0x166c2ce8cd50ee9 0xf3c281857d8b9a)))) (q (q (q (w 0x112406e86cf07ae 0x138c01384290a2a 0xa2c00484e909ce 0x1f1421484450182) (w 0x30600484e3000a 0xa2e11b89a30429 0x84c3238aab044d 0xcd2113c21705fa)) (q (w 0x89c11b458b958a 0x2d4c44988e7062a 0x5dc3998cbb01a2 0x180c48f86cd0de6) (w 0xcfc27484e7004e 0x138c3ce82cf0182 0x139c6ce42278012 0x24271833f09d2))) (q (q (w 0x24606880908d2b 0xb3c11386951126 0xb40cc42278182 0xbf431182a70442) (w 0x1b3e2d285ce8d37 0x2f0c35684430d35 0x9c0608603067e 0x1dea388c0050012)) (q (w 0x224c4bd80df0eda 0x13a427387111732 0x9c00482270182 0x1a5406047118852) (w 0xcfc38546958e22 0x1a5444980df0182 0x15f2385c0270012 0x140c38583cd07aa))))) (q (q (q (q (w 0x2e6400480c11126 0x89c21480270d2a 0x2400284e30f8a 0x37c4cf8cb88183) (w 0x89e224844501ae 0x110c65c86a70d35 0x28ac1fc82270c06 0x10a428a8469009a)) (q (w 0x35c06f8cd0844f 0x24bc2238c610c16 0x28ac026824d044e 0x21d428a887708d2) (w 0x2400284290c06 0x1e82113c0c1004e 0x35d22bec18d1876 0x21dc224846901ba))) (q (q (w 0x30401384290a2a 0xb419682a68d2b 0x41c36c8333023a 0xf4c221833f0852) (w 0x143c41b469b809a 0x369c512864a8e17 0x1c4417d86708e23 0x1c461e9833f0de6)) (q (w 0xc540bb88e71215 0x1c9e16784b71b6e 0x1c46026836b0e21 0xb1419681c50e15) (w 0x192c2ed83150546 0x346c1f883f90c8a 0xcfc57487270e22 0xb3c08783d30886)))) (q (q (q (w 0xc7447f470b809a 0xc764738ab9195a 0x10a443b870b08d1 0x89c06080270012) (w 0x1a6c6db470b8d2a 0x1a6e1e9833f0ee6 0x143c325832d0ce1 0x1c4468d83f107f2)) (q (w 0x1a6c25b81810ce3 0x1341e9833f15d2 0x89c43b842908d2 0x30434a870b004e) (w 0x1acc4e341818012 0xcfc5748670844f 0x19c602684b707a6 0x2e640608db310ed))) (q (q (w 0x9c0c08429088e 0x1a6e6b284468303 0x2e400486710d29 0x1f14060887708d2) (w 0x140c080270852 0x13405c80270d36 0x60443b842908d2 0x14e442240098182)) (q (w 0x15dc2ba81b3038a 0x2e641c8008804f 0x138c060cc3510b9 0x1f2401382850172) (w 0x10a42bc85e3000a 0x30205cc0090aee 0xa1401380b90c8a 0x15d42bc84290bc6)))))) (q (q (q (q (q (w 0x1400487c90aee 0x1e244dd87b0800b 0x8dc5ae40098312 0xa3415989d1060a) (w 0x34400487dd0173 0xe92060c4e3000a 0x8ec0204181869e 0x34a234ac5290ce3)) (q (w 0x251c3a5869b84f6 0x1f9445881c518d2 0x14c42f486610b36 0x2e43f587dd064e) (w 0x30426d80050012 0x2f643f340c181a2 0x97c511470b800a 0x30ec66982c50e23))) (q (q (w 0x11a2393c1c51702 0x54e214887702a6 0x3043ee870b0ed2 0x27ac3f4479394de) (w 0x5c42b7887b0cc6 0x1fac3ee870b0ed2 0x3043c98a6f0fce 0xc140ce40c1800a)) (q (w 0x2e20cec323046e 0x339a004c0f50012 0x1c2e0b880b9897e 0xc140de819d057d) (w 0x1c2c3a0419d851a 0x6743b287b5002a 0x13b407f80ed061e 0x2600280091686)))) (q (q (q (w 0x1a820cec19d09d9 0x240ce87b9064e 0x67663481648013 0x1fa23c9c6631141) (w 0x211e33187dd1a1e 0x159444387110fe5 0x1c4616185ed058a 0x1f7442bc4e316f5)) (q (w 0x1c443ef83150fca 0x1400487e70c7e 0x22c43f54711858a 0x1a62388c0090e22) (w 0xc5c25e8b09042e 0x143467483150632 0x1f740b884e310ae 0x17f4468836b0ed2))) (q (q (w 0x1e243ea856b0a7a 0x6cc40387e50fbe 0x1c440e280050fce 0x211c43d47118012) (w 0x10a438887eb0ade 0x1400487e70182 0x3060d089e08013 0x2416882c90fcd)) (q (w 0x264c53e4009800a 0xa0405a4711842a 0x13d43f74847842a 0x228613d875c90af) (w 0x852475c59d1451 0x278410a48f98b26 0x93c4a9828f1472 0x33fa147c1f503f2))))) (q (q (q (q (w 0x245c147490b933e 0xdac237428f834a 0x1614691490d89c2 0x17541fa85ce923f) (w 0x24ae2da866087eb 0x17bc4e687ef09fa 0x252e2d787ee928f 0x162a42bc4fd10ad)) (q (w 0x26f45b1458b8632 0x1b3a4b5c2fd129b 0xda423446cf84d6 0xe1a4ddc3a71303) (w 0x27461d383ab07fe 0x28a60b38c690cc1 0x15b40d3835f0a51 0x69c1af86711473))) (q (q (w 0x28ee01689208ce3 0x315a53ec2371611 0x19444434aa3897e 0x15940e28c3b058a) (w 0x2ace4f185289557 0xa54292835f0e49 0xc9c45988e70bda 0x2b263da82030342)) (q (w 0x1a6256ac5611855 0x1fc3384b438b46 0x130c25d86988ce3 0x2dae6bd858c96bb) (w 0x14a2501c16f1405 0xc844d14b818732 0xbf416c88688643 0x216e42d850885b3)))) (q (q (q (w 0xb1a4d1c58316c5 0x7140ba8b998646 0x5b413d833a974b 0x39c18e880a975f) (w 0xc760bb8cbb078e 0x18ec58e85e50181 0x142b6831c878f 0xa4c50d8886963b)) (q (w 0x15b45fd4a1b857e 0x25de25e8976976f 0x2b1c22484470006 0x1458e877c9787) (w 0x2f3e04e80b4963b 0xa8c15282fb0331 0x25de000897697af 0x2f7e140827f0429))) (q (q (w 0x36a2423ca13108d 0xbec19686c519d2 0x1df41678b1c97f7 0x36742234b1d800a) (w 0x186c2148c018892 0x307e33c8da69813 0x47408481070db1 0x112422383d31012)) (q (w 0x1b6621480dd02e2 0x235a615c27b16e9 0xca432e48d789ae 0x1ec4616c6390612) (w 0x2b4c4344c478c1e 0x164442b4c4b89c6 0x311e3078c470c6a 0x2482626c005107d))))))))) (q (q (q (q (q (q (q (q (w 0x295c31a47cb8f96 0x312a62bc59106ae 0x1b644f34c4b89b6 0x2c740028c4d0db3) (w 0x164c55940098012 0x6cc29c49e78342 0xc442c983c69567 0xdb450343c794fa)) (q (w 0xc2431c4a078212 0x239647282a2963b 0x33bc2c984fd12ad 0x183c18486390c6e) (w 0x33bc62b4c4d8eca 0x2f8427a84fd18b2 0x4d2626cc4d0652 0x12f42234b1f963e))) (q (q (w 0x317e50f883698b7 0x285e1308937142d 0x22d62f988b51899 0x29ca630c23f0b75) (w 0x183c32d8c958816 0x269e0b789a69953 0xcca640c16f1901 0x32b606e842915ba)) (q (w 0x60a65cc25b0589 0x8a44e74cd18946 0x10a45544cd38466 0x335e27181529553) (w 0x26e611b89531371 0x85266cc4210749 0x102c1454cfb9462 0x285e0e58a1699fb)))) (q (q (q (w 0x285c67eccfd0b79 0x279c53e4a17846e 0x124c3b349e78852 0xdc31781569a03) (w 0x24da01bc5250a42 0x1f46994d0384c2 0xd7c07980369a0b 0x14842638524806f)) (q (w 0x348e038880a898f 0x34ce1af81af0a49 0x35063b3855b0ef5 0x111c42d812b0de1) (w 0x156c424412b8852 0x156c432485b8f8e 0x156c3d64d498fa6 0x21c48b4d578f0a))) (q (q (w 0x358e2d8854a9abb 0x35d63f2855b0f75 0x35ee1af81a70c4d 0x289a6bec4e315cd) (w 0x72c67d4d8184aa 0x340c2a64d89858e 0xa4c15d8887042a 0x12d4317894e9a07)) (q (w 0x240c39a866a9b1b 0x358a335c109020e 0x25926b1c215136a 0x304009496586ae) (w 0x133c31c40138bca 0x362611b8d889b1f 0x852691c07d1a45 0x8dc5ca4c839906))))) (q (q (q (q (w 0x133c31d4b9583ae 0xc5c5124d9d8c22 0x1f5a512c6490c8a 0xb4c2fd4db39b36) (w 0x36d621080ae8bf7 0x2c7a57cc23715f1 0x18e258fc5e50c02 0x16ec4414bdd97ba)) (q (w 0x2bc12982829b6f 0x8dc3724dbd816e 0x8dc2f68d029b7f 0x72c5754d039b7e) (w 0x340c6c482c70c56 0x2bae20a850e8c57 0x24d461780e70e79 0x36261698493024a))) (q (q (w 0x4726e0c2d30251 0x1aa26e3c06502da 0x16945a14dc98cf2 0x25ce2c889729687) (w 0x2b4c27a84fd1661 0x219430789731b97 0x8fc34c4dcf8852 0x164c552821507de)) (q (w 0x18e431e86110c26 0xcec17982fb05ea 0x37463dc881110ba 0x37443078a630c71) (w 0x12d425e856918ae 0x37460b88ce9125a 0x8fc47cc61311f1 0xbcc35486390c7a)))) (q (q (q (w 0x12d425e86f30676 0x1ee4408885d1126 0x13840b88ce904ee 0x374c1938be09ba7) (w 0x374613b8dd109b6 0x31326e9cbe70f01 0x15a4626c5f70926 0x15a46268dd29bab)) (q (w 0x2b4a626cdcf1ba2 0x210c3078973119e 0x32b2467cc4d0852 0x204408b8109020e) (w 0x3136331884302e2 0x18ec2c982371905 0x174612685d09907 0x2f0c22389770891))) (q (q (w 0x198c6268dd292ef 0x124c2fb48cf919e 0x1e8a5e1c7810ad2 0x3746ea47a38b22) (w 0x2f0e46780dd1786 0x374a626c1930541 0x233c06e8bc30cc6 0x2f0e27a829c919f)) (q (w 0x31f44878be11952 0x198c3078785096a 0x32b4649892c995b 0x34043e280dd12e6) (w 0x15a430786630bee 0x233e21488cf0fa6 0x192465886f31b4d 0x18045738b1f0c8a)))))) (q (q (q (q (q (w 0x16745cb8774995b 0x1344ae4cb18b36 0x37465f387669b9f 0x9dc19c8add183d) (w 0x374e0848876983f 0x1f2a6eac10710ed 0x30226ebc4290fea 0x139c27488390fea)) (q (w 0x37661b684689813 0x3742148d6508d5 0x373c2354d6589c6 0x138c2148d651bb7) (w 0x35966ec8d649bbb 0x8fc3548add0cf1 0xbcc17d8cad1906 0x12f425a88510f5a))) (q (q (w 0x41c3e58171125a 0x5c46e98c7119d2 0x138c2148be70ef6 0x307a638c5690a2a) (w 0xcec08382fb15ce 0x138c0b88dd3022e 0x2fea60fc2770a2a 0xbd428a84e30632)) (q (w 0x32b66588cea97f7 0x1ddc65683191b65 0x2fec6ed8515183e 0x10a45f38777195a) (w 0x31c66388c1f09c6 0x2e0c4f282fb0545 0x27945fd87ca93cb 0x45c25e8109020e)))) (q (q (q (w 0x10a40b8892d19d2 0x37444f2c51509c6 0x2e0e63887c90f9a 0xccc1a7801f098d) (w 0x374c3fa84290892 0x167455982c68667 0x320c41b83230aae 0x17b42898517096a)) (q (w 0xbcc19984470bca 0x37543e2879d0852 0x1dcc6e98dd51bae 0x20f4604856917ce) (w 0x2ace6ee83339706 0xccc5598be70e2d 0x334431c4333919e 0xbcc5f08ca90ec6))) (q (q (w 0x183c6ac833b062a 0x17dc468876902e2 0x1fac3f282770ad2 0xccc3ee83330f76) (w 0x2ace02f811a919f 0x18f42c98179142d 0x11845cb850d096a 0x285e271863f0f12)) (q (w 0x201c28684b517b9 0x1d2c19d82f3142e 0x1f9413b817117ea 0x23442fd4a1789c6) (w 0x233c3ee8a170ed2 0x18aa467c3330f76 0x12d454b8179042e 0xbcc3f087890c36))))) (q (q (q (q (w 0x138c23085630a1a 0x18ae33187eb0fba 0x2a5c50bc2250b9d 0x18ac40387df0aae) (w 0xcec18a83170632 0x5c45fa874b0672 0x1f9413b87e10c36 0x198c3f587dd09c6)) (q (w 0x20c0bd8dc08c57 0x1da446888cd0e96 0x1f7427187e50c56 0x1eec46786630fd6) (w 0x164c59443338666 0xa1c34c462b8622 0x8542d98a26919f 0x184c2c88593154a))) (q (q (w 0x1ee431c863d0c22 0x18e447c863c91a3 0x32a46db48f98612 0x2e0e0e58b98954b) (w 0x6fe2c981bf13c1 0x1aa25ccc6430ba5 0x16c45134c0984d6 0x243c33a87ee98e3)) (q (w 0x18ec2c98591042a 0x31c444984b50ceb 0x1ec40b8833b05e6 0x145c5da860f04ee) (w 0x32b62ab884b0aa6 0x215c53984cf14d1 0x1ec44b980bf0fde 0x25ce28b8bb50c1e)))) (q (q (q (w 0x133c26b87a50a45 0xdc64184c70c5e 0x2ed43078c710612 0x148201bc1770a2e) (w 0x133c26b85230f4a 0xdc4b94a738c5e 0x212c656877d0852 0x154c43087cf0aae)) (q (w 0x85201bc3330f62 0xc2433a43218642 0x19d630787b118e2 0x164442b87450641) (w 0x183c3d8863b0b26 0x157c28b8bb514e6 0xc44696432182ee 0x19d2190c3210c62))) (q (q (w 0x157c4b98bb514e6 0x19d619984290a2e 0x1a3a2c59f1a6d 0x81c2c88857128e) (w 0xbcc64183270c76 0x224c19d82dd096a 0x218413b87b1021e 0x1e199860f0f9e)) (q (w 0xbd431d8745141d 0x12f419d82f305f6 0x202442a850d096a 0xc9c514497399d2) (w 0x5dc4b984db14e7 0x218413b80070efa 0x19d442587e70f9e 0x1e199860f006e))))))) (q (q (q (q (q (q (w 0x135c211808f07d9 0x29ca01bc59106ae 0x5cc3ae803710ae 0x183c33a800702d6) (w 0xccc434883f0666 0x2c6c1908c46800f 0x21a428b855f176a 0xccc3f380dd0efa)) (q (w 0x1d741798c368643 0x2c6c2c880370c76 0x19d630784fd10ae 0x29ca4b9c29f03ad) (w 0xc8430781770cea 0x21a43e7886104ee 0x1f9c00380dd0efa 0x1e199883f0666))) (q (q (w 0x6fc47c8d0315f1 0x5dc55483218a2e 0x18fc33387b108c2 0x218460f877d0abe) (w 0xc645fd8db29553 0x2aa44258dd916f6 0x202442a842909c6 0x249c0914aa990c2)) (q (w 0x20fa493c07d06be 0x1f9c3e780071552 0xcb42864aa98666 0xaf4622852095f3) (w 0x103467e81670b26 0x15342a481cb0816 0x1ec41908b1b06ea 0x11840bb855f0a2e)))) (q (q (q (w 0x199c06e877d01a2 0x1f9c0038aa90c7e 0x35944254bfb8666 0x1c21484e317f6) (w 0x20fc19987e71552 0x12c421f40078666 0xa4c4b882f1019a 0x12c607b8c4085e3)) (q (w 0x68a554c4f11641 0xb3c55c41a3851a 0x2c862ad8d3e9573 0x2932538c34314e1) (w 0x24c66d4bfb8aaa 0x31061a08c5c983f 0x2aaa388c3050e21 0xad43804aab85a2))) (q (q (w 0x31161a08d1a856b 0x247a29fc2c90a7d 0x15d43a2491f8ae6 0x311e2f48c908e8b) (w 0x251a46bc08511ad 0x22d24a3c3290bd2 0xc2464148b58cc6 0x277c0c589b898bb)) (q (w 0xa341668a450586 0x12d469043338666 0x6842c98c5d0a52 0x1ee453e8013040e) (w 0xb4464486630ade 0x1eb41e340138666 0x24b425a856f13ca 0x8521e3cd7d09c6))))) (q (q (q (q (w 0x31742f286130182 0x15bc3ce89e6925b 0x81c53e43c7878e 0x143425a8789125a) (w 0xf1c3ee84e302e2 0x279a1e3c56f05a2 0x1c9a4dccbd90eca 0x15bc4dc49e58c7e)) (q (w 0x4e0098333078e 0xa3c0d286311701 0xb5c43d8cb709da 0x4e19980130ade) (w 0x5dc6178b530249 0x1b6600986d8878f 0x31742c885b50fdd 0x5a40a081330c76))) (q (q (w 0x22fc19387b102ce 0x1b6441f49b98c1e 0xb1a36cc0130efa 0x1b643f349e78bd2) (w 0x154c18e46d98026 0xb3c00988550012 0x228218ec6d9000e 0x19d642b8675006e)) (q (w 0x12d41a78a570c75 0x279c5a4850c8db3 0x4c45608215049e 0x108404e815f025e) (w 0x5e43d880370fde 0xc6454b82171396 0xcec3ae831505be 0x199c13b8bf50672)))) (q (q (q (w 0x186c3be817110c2 0x138c18e829910aa 0x22860098869107e 0xc724e5cd190639) (w 0x272c45087cf0d82 0x167462046c18026 0x184c17848a18b46 0x272e4a98237042a)) (q (w 0xa3428b8b831916 0xa2a52bc55f148b 0x218251ec237147a 0x96c45f4a7d8026) (w 0x1ec425a8c5d0cea 0x30d4449883f0c1e 0x4c360831d051a 0x16bc52e401394fa))) (q (q (w 0x4cc0b1431d89fa 0xd7c2b483a68d83 0x4c0a9877c9127 0x1a0a9c4e310aa) (w 0x20fc43481531a32 0x27a400341538666 0x8542af8c7094fb 0x2b06487851705e2)) (q (w 0x1c4433082611371 0x2184187860f0cea 0x2b2c0d587b1121e 0x1c00980d1061e) (w 0x24aa003c33302a6 0x36d2199c4fd0652 0x16bc2a14675813a 0x20fa495c5170aba)))))) (q (q (q (q (q (w 0x1e0a9800714fa 0x335c3f541539912 0x3743f081530cc6 0xdb46d641538026) (w 0x138c214895d10ee 0x7dc1498bde9373 0x26e43ba4a7d857e 0x37c3c082d113ca)) (q (w 0x54c3b488b501ae 0x4c38b80070026 0x34430b800682a7 0x4a0a9c1530026) (w 0x1c0a982d70562 0xd7c039834682a7 0xac636d87fb051e 0x1a16bcc290eb9))) (q (q (w 0x1f9c06e877d059e 0x1df230bc1530026 0x1f9c30b80dd0122 0x2460a980070026) (w 0xac404882c9000d 0x154c3d8801301a2 0x54c42a80070012 0x36743d240078122)) (q (w 0x240c36c84468027 0x1c00285530852 0x1f142ac88368123 0x1d9c2ac877482a7) (w 0x15542ac87cc8563 0x1b662ad883c8c2f 0x295c42d46db8f8a 0x110423082dd0c2e)))) (q (q (q (w 0x1c0028d570be6 0x1fee19689bc8f4b 0x143c322864b0f6e 0x257402683f107f2) (w 0x22d621484e308d6 0x4ac25e84b71889 0x22d4214846b009a 0x4ae21484e312ba)) (q (w 0x19142ed87b712ed 0x21dc026852d1816 0x10a4271895d116a 0x4c29047b7800a) (w 0xc24560859313c2 0x4e638860f0a2e 0x355c2208461176a 0x216c2a9851712ca))) (q (q (w 0x22d600380050c2e 0x4ae2718ae70255 0x35d445a8d490db6 0x1e9408780930596) (w 0x1e9600380050c2e 0x4aa4bbc5ed0581 0x97c37249b98a2a 0x26f60028553144e)) (q (w 0x22d46a489b90db5 0x1c0028d750c2e 0x26e61be8348916b 0x110423089bd1395) (w 0x22d464587a51aae 0x154c30b885b0a2e 0x192a3d2c007000a 0x17b42cd82c7062a))))) (q (q (q (q (w 0x25741b4854d0a9e 0xbcc3e548b589c6 0x204c0488109020e 0x24628a842901ba) (w 0x1f2e4a98a950429 0x358a4a9c5e50c71 0xafc4e5c5ed0526 0x5d24f2c1c5121e)) (q (w 0xb1c0098a5784be 0x315466a8407038a 0xa946b187ea8027 0x164400982850526) (w 0x189c29081890322 0x1184481834f116a 0x3040e284290882 0x1c00285530a2e))) (q (q (w 0x4ac42740138f4a 0x21443db88648257 0x4ae002812b0aaa 0x1dd440981710cd5) (w 0x111c1e9833f108a 0x1cd2335c9030852 0x21443bd8b8502e2 0x12dc335855510da)) (q (w 0x111c1e980050026 0x19ae00389030852 0x7141428237058d 0x41c41b8593158e) (w 0x155404888130212 0x20f43ce88390ee6 0x240c19f866b0fba 0x1c3d280050852)))) (q (q (q (w 0xcfe638892c8123 0x101c3b28cef0f02 0x242a335cc5519aa 0x36c65e87e10faa) (w 0x19ac0b8810901ba 0xda437b84690176 0x10a462a81c5116a 0x1c3d280050aa6)) (q (w 0x3743ba46f78e5e 0x1c5c2aa86f70fbe 0x1c00280910e5e 0x4ac30788848123) (w 0x154c6ae810f0126 0x12d43d282cf000a 0x1bde0038429088e 0x1cbe3f285550fbd))) (q (q (w 0x24400280130dee 0x15f44f24013800e 0x142a989bd02ea 0x154c28b80c10a56) (w 0x1e941678007000a 0x1bde18a8d608afb 0x6840b5897703f2 0xb3c1018cbb0182)) (q (w 0x142a98d5d010e 0x4ac3d282cf000e 0x43c049801301a2 0x14048857d0e5e) (w 0x155441e4013800e 0x4c3dbc8370257 0x1c00280910afa 0x7f417a8cde8027)))))))) (q (q (q (q (q (q (w 0x6f463c82be8123 0x63c31886330f96 0xa340d285250a52 0x15f6276830d0592) (w 0x1e942a9842913c6 0x29bc00380050026 0xa92003c7a50026 0x366c6d340138512)) (q (w 0x17c0098d590cf2 0x369c19c463180c6 0x204e08381168f4b 0x18c40c986790f49) (w 0x204c13b805f00c6 0xbec3d2463182e2 0x31b424d84688f4b 0x1e92442c6ef0de6))) (q (q (w 0x42423547a59812 0x1bcc442849b1217 0x6ea4dec4130937 0xec5c741bb808e) (w 0x262429084c70c5e 0x2b4a4f1c35b1272 0x24ac3318c3309ea 0x145c2ae8965000e)) (q (w 0x18c6318811c94df 0x206c40f8a6f104a 0x145c00389e30fda 0x18c2537c1710aba) (w 0x278c40b463182e2 0x29bc54ac55d0a2e 0x10d43f74a6f800e 0x31c45da821512e2)))) (q (q (q (w 0x218431888690c1e 0xd6c49c8521046a 0x215428b855f12ca 0x1c41087b11012) (w 0xa72318ca6f107e 0x278a537c4cb09a2 0x1f3c3e08ac18aba 0x18c628b80070c62)) (q (w 0x18c43f38ac10fb1 0x1dba318c517000e 0x145c318877d1582 0xdf46a94631800e) (w 0xec52c4ac1839e 0x157c1ad8939098e 0x117a52cc51709aa 0xd9c35f803b8076))) (q (q (w 0x14346498864958f 0x207a5a4c4b518f6 0x7541534b81800e 0x138c6234bd98676) (w 0x18e4307886517bf 0x4745a48bd905e6 0x17a45b74b498fca 0x356418a86e50582)) (q (w 0x2d2413b833b05e6 0x143464987d29693 0x1fdc4484b6f98f6 0x2f7c63e47f78c1e) (w 0x2dbc25a87f70fa6 0xb745a487851b7e 0x6fa5a4c6310be6 0x6fe6df85170abe))))) (q (q (q (q (w 0x6fa5b7c67d14f1 0x5c45a441bf89aa 0x207c26e8b6e9693 0x14342888063020e) (w 0x206c052811d022e 0x12d426a80070fda 0x2f662f48c5c96df 0x1b941608c6d840e)) (q (w 0x31e62f982dd0d42 0xbcc151893b0fc9 0xa142f485930c76 0xc9c3334c7d8582) (w 0x2dbc6df8c7d1907 0x17cc16e89251692 0x13543e04b6f8c62 0x31b46df4c7d800e))) (q (q (w 0x22cc3334c6d8f0a 0x2652636c5f318da 0x31b2645c2a3062a 0x2d2416e8b6f18fa) (w 0x143a5a4c6310be6 0x320c63c4b6f9992 0x11bc45088ba98db 0x5c45a448a189c6)) (q (w 0x18d411c8dbe9693 0x12d433387650c72 0x1e042718bdf0a1a 0x164c3724c798be6) (w 0xce4179831510de 0x183c3bd82770676 0x1c3b7876718f2 0x73c5ec82c28dcb)))) (q (q (q (w 0x27d40ab81010e7e 0x81c04684d50622 0x5ac0b98dbf0e86 0x1c3b787650dca) (w 0x21f41fc8d428dcb 0x11ac23788bb085e 0x2f662718ae9190e 0x1b962f982dd0dc9)) (q (w 0x16fe2c185bf17c9 0x1b965a486e50c61 0x31b2587c267161d 0x199a5a4c5f309aa) (w 0x2d2440b4c6d8c7e 0xcdc60483389693 0x23e263ccda71813 0x24940df4c7d8396))) (q (q (w 0x2d242f982dd102e 0x6fe31880070dca 0x205a318c9251b7d 0x4040ab46e5800e) (w 0x2740b34b498112 0x27d45a487409923 0x145c2af8938995b 0x59c20080b49963)) (q (w 0xd842934cbb813a 0x8fc62e4cd18b22 0x336e0c88cb099af 0x33ae16889130e4d) (w 0x33f600388210aca 0x312c68dc56510f5 0xb4432488689897 0x7144f38c3b062a)))))) (q (q (q (q (q (w 0x312c30786010bd2 0xb441de4c4b8c72 0x27344a543bd8aca 0x165c33388570cc2) (w 0x33444a386669297 0xa940c8894b042a 0x17b42f782930c76 0x1ec416389e7050a)) (q (w 0xef462581c51906 0x252e0df8cfd09aa 0x312e26584d10fdd 0xa8c1428d11058d) (w 0x852641c1c502e2 0xbcc641425184a2 0x284a4a5c1bf1296 0xef441f4c8382f2))) (q (q (w 0x252e0df8cfd1296 0x1f9c2b2889b196d 0x252e0df80071296 0x152c3f98b831445) (w 0x32de31c89530bd2 0x2ea44dc4cd1838a 0x17b42f782950fe6 0x2bcc18c82e099fb)) (q (w 0x1764217887d0546 0x22d45748c870bc2 0x239428642e189c6 0x2b4c61a84db050a) (w 0x5c417088250c1e 0x1fb440d87d9102e 0x9945ad42e1800e 0x32da472c33b023a)))) (q (q (q (w 0xb8466081c509aa 0x2e0c1844b5b838a 0x23940b8879d196f 0xa8c15382850322) (w 0x2d6e0e28b5b05e6 0x1fac63d84b519a1 0x13f427a81829a23 0x230c569863907ce)) (q (w 0x369a688cd110c1e 0xcdc24d8d2184e6 0x143c64384130676 0x5c429584e318f6) (w 0x13442c888909a6f 0x2b4c27e84f50306 0x34441798d370fd6 0x1f843ea87dd0fca))) (q (q (w 0xb860e282e116b6 0x358a472cd4711c9 0x6342f682930182 0x1afa569c1c5186a) (w 0x199a5adc517034e 0x252c17085f315a6 0x221c16342e1837e 0x21f432283150b36)) (q (w 0x221e27188b50bb2 0x22d62d8827f145d 0x252e1a683490fe5 0xcea52bca5719a9) (w 0xb82569c3371a42 0x1aa2170c1bf0ac2 0x31e663c8ad303f6 0x104c4424d118cf2))))) (q (w 0x221a69fc4e318f2 0xa8a6a1c1c50ac2 0x15843354d53850e 0xb840df87731a86) (w 0xb86077874e837f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,66527433515093),(3,16979255381),(4,9150346227178059522133),(8,119860593524869),(9,29139474219027),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(19,92919940604008),(27,16980222097),(29,8117540287062857785477),(44,891808944829300871),(55,119989023840511190087385094),(59,8560068465856640852101),(72,19949452978160349835575302),(73,548888),(74,1216024130420334598),(82,391835709247488007),(92,4686035998007800537120),(94,1135026966690889852),(95,1153061709319823535),(96,1139538264241578153),(98,999887088206897294),(112,3837386664484639416356),(114,25389877416323669033009156),(149,66527500755040),(150,8275537589216073184804686313168962),(154,9187550532977523703905),(156,122058341245070),(164,7674638250120938897544),(169,1035920281392980064),(173,752161617823416390),(186,139653480300713),(191,53330340872217),(192,1044949476047913029),(193,981897982156111924),(194,27381252195),(195,140754200223957),(204,1315075283132653572),(205,1315079681447600132),(206,8818579617206003564698),(209,117110136447109),(216,810742502202318980),(220,1324083581899038726),(221,1324114368627269641),(223,9335092931777203462164),(227,8560329705974398263431),(232,1035923583082487942),(239,14094074003),(242,8338666980381257408572),(244,70124929224335269256724533),(245,508963938873499696),(246,6936791021115222950025),(247,7305671841799350550630),(255,88255421988844984502124548),(257,1148519071593341090),(258,490925348289396781),(262,62126567923729),(265,14905541237437054664757),(266,102266259734690),(275,10884056434532395089986),(283,12819202210),(285,16913375373),(292,508963937866604583),(293,136903694680233),(296,860289795288826018),(302,999917878961578119),(311,14610330271413866733609),(312,32988368994321),(325,999894786331918496),(327,9335097437577800917128),(331,1139534964968611987),(333,815235105438089240),(334,981897982156013608),(344,8486258962214796730392),(346,12349513876),(363,9150233644884560715838),(364,76775939693605443160678453),(365,50583374045252),(368,7859123705255805616180),(369,495453140058505257),(370,563000534983155748),(372,1135011022027194523),(374,124258908332187),(375,563017031214342189),(376,75566202618122521378521275),(386,103915996954786),(388,139100905914530),(398,1148544912465641617),(400,5192925808547903022038116180705440),(408,1148540514352070752),(409,140204511453359),(414,80273342496835),(415,77078356097896028828934306),(419,887298196832829572),(420,896305396087570564),(421,950348591616016516),(422,124804368744580),(424,178126521466949),(425,178125984538628),(439,1468220762757849094),(440,1468229558850871302),(451,1035945575865442438),(474,15053020595190753755202),(476,923326993851793540),(478,136904701550761),(479,932334193106534532),(481,53330475032593),(482,986377388634980484),(483,118759605084256),(484,119860593524899),(506,508966138500735024),(510,3318039),(543,981902380739747986),(589,551275048751903001356574278560723528859673),(591,52232909922324),(597,936832844864536709),(599,1144036915261587611),(600,84122639843412),(611,76473118397796776538341508),(630,12617949353),(631,311992929939422362203222278210),(641,684608721716158485),(645,103914922221588),(650,5704802357),(664,828761299429081140),(671,6678482546592700137496),(673,9408961004756541432034),(674,972895731307806868),(696,468412297619251205),(701,968375086297120921),(702,1139538262228377769),(703,8191282214715092369552),(704,53327991832584),(709,69827176136751),(710,1639371844329504812),(711,1639378441399271468),(716,138554371571884),(725,13503521126143398363182),(726,13503584177088541343783),(731,139654017630414),(732,139654017630382),(733,131407076245678),(734,139654017433774),(735,626464157735029014700755763281),(744,4169450593402808041519),(765,140754200232089),(773,69825297096763),(774,9408965499558397722784),(779,92367097765991),(780,1144052860663316666),(787,127006747730084),(789,140204713124013),(790,88859885128367218314510359),(792,15503655084),(822,1751936540138848260),(823,1769950938648330244),(824,138549807710341),(825,14765711573),(826,932333093527847048),(827,1751958533056086060),(828,1823994134176776196),(829,1153060608666992819),(830,1842008532686258180),(831,945855437886095507),(834,1193512179262144556),(835,3318025),(836,3350793),(839,7231862348606625349765),(840,3318037),(842,76170886807767536089759877),(844,262470492037476332793191841836),(845,508967238012510225),(846,8275485590897981956027835883208736),(847,140204511576175),(848,12752191651),(850,3219749),(851,3252517),(852,1819512527668027438),(853,68726725247029),(854,3350821),(855,6788973838407178182750),(857,3252519),(858,508966138500743209),(860,3350823),(861,1769972931565568044),(862,5922721114836959459402475278508036),(863,1044959372659425413),(864,122060489080992),(865,1819512527466643500),(866,1842030525603495980),(868,14352044320389790793794),(869,127008761233574),(870,14499618272979467206722),(871,572019282331631663),(874,9298203972522273767557),(875,3350847),(876,66527500697641),(877,92367097765984),(878,3219781),(879,3252549),(880,122056529264703),(881,3318085),(882,139102448779351),(883,3187015),(885,3252551),(886,67623992074276),(887,3318087),(889,14942340130748496445506),(890,14295441555),(891,12819243040),(892,127008022667411),(893,15053034108739421585474),(894,342311506039324676),(896,101167217787028),(897,3285329),(898,3318097),(899,8389484597),(900,2804215871770080878596),(901,4686035998007800537113),(902,1076486769678467232),(903,3318109),(904,1148517422460141730),(905,1153061707238989984),(907,810731502253547541),(908,3318111),(909,15089819494548301324294),(911,80273342496875),(912,756685010740740136),(913,954843394345042004),(914,1134987379439861884),(915,139653480382633),(916,1143994578694602878),(918,3285357),(919,1035926878462746676),(922,310765968152494085),(923,80273342496880),(925,963850593599782998),(926,1035908187637710950),(927,684627416702812184),(928,80273342496864),(930,279808000370424893023302664236),(931,1135034664614461636),(935,810728206269186100),(940,1012666085185398941849200246788),(945,1148557009912176828),(949,37480722203628425615786028),(950,37783101318059662709923844),(956,38387564232378275183771710),(961,68725181653069),(963,1116968032187777040),(965,9150242661430939549736),(966,54429382639636),(968,9445881505701604638880),(969,1148557009912299708),(971,77380587498746592842129556),(973,4612122914324513988628),(975,140754468642997),(977,140754468946125),(978,122106193763037304974647328),(980,9408830384972439847024),(981,127008023134361),(983,3837386660635610390535),(985,139102651064468),(987,126451958227040),(991,7969952796733042827324),(997,77380587498728999716487330),(1003,2150098844208105591415721020260358),(1009,77380661420840224699170990),(1015,1117012568181407864),(1017,1044962122311188649),(1019,1153061709319733421),(1021,553977392339886100),(1023,554003234286264358),(1024,1148519071996018850),(1025,7859069664260307075112),(1027,1035926878865449012),(1029,1116972980930379896),(1031,95669055668379),(1033,391830761445163027),(1038,129755526799524),(1046,572025878461669447),(1053,572025877991931983),(1059,515039277629059442638784151688),(1065,14942367147398458343440),(1067,1148554259388268664),(1069,1035920281392980070),(1071,563017030140862524),(1078,463924093772251215),(1079,1139548160517644476),(1080,382835107532316694),(1081,12752191669),(1082,69827377741886),(1083,51682885672982),(1084,563003284902903825),(1085,140754200363177),(1086,69825297276990),(1087,382838957635182617),(1088,1148536666665402575),(1089,1153061709319880894),(1090,551275048751903001356574278560723528859654),(1091,8560329672983143260247),(1092,4685981958661636603942),(1093,51682885394454),(1094,999903583565783182),(1095,1130524467246309524),(1096,1153061709319864540),(1097,1121515067759722629),(1098,972894631594459269),(1099,1148557009912430812),(1100,71334740735372763992096820),(1101,977380083239649332),(1102,119307280253012),(1103,12950091770787864870978),(1104,314470925711950878661633163268),(1105,21104030009139818081447655068085469228),(1106,833265447134494760),(1107,119307280056404),(1108,1148557009912398040),(1109,4464621033075656753200),(1110,119307280056406),(1111,968365188880334983),(1112,17114267814),(1113,17114267826),(1114,9408879905324404097169),(1115,1044962122311327910),(1116,15503909033),(1117,572017632124526614),(1118,572017632124526662),(1119,140204511707358),(1120,833250051756556328),(1121,1153061709319864508),(1122,17114267829),(1123,122060287959175),(1124,140202229817479),(1125,118759605084296),(1126,62128917299217),(1127,2150158270771006118239079124811820),(1128,633902076238757693119887016062),(1129,118761551667348),(1130,7969952820925654245509),(1131,76472122016892924422422673),(1132,5132068656567198261872026636910624),(1133,96113661366432238636785710),(1134,6198795139782940868648),(1135,968383332164452484),(1136,382845004546236437),(1137,12349489215),(1138,574455261468884443224244166676),(1139,104465954054279),(1140,32038674249289998237212676),(1141,4686026999605779816518),(1142,77380587498732848208527522),(1143,140202229817554),(1144,118757524668552),(1145,84122639433780),(1146,1139529467276443796),(1147,136903694426260),(1148,1153060607593136290),(1149,1044953874564694152),(1150,1841985443277717510),(1151,105015844151461),(1152,101715094102056),(1153,47834460618772),(1154,119307280253014),(1155,118761685926023),(1156,1139548704635600920),(1157,423386199231766535),(1158,463924093772226582),(1159,140200551743650),(1160,8117526762519073726612),(1161,1148557009912398008),(1162,118761685827763),(1163,1044936279962443912),(1164,69825498669118),(1165,14161477798),(1166,9335052421375286984858),(1167,309519165997544756919495245870),(1168,382843355748802580),(1169,140202632020110),(1170,1507491),(1171,8560307182475012153477),(1172,118761551708308),(1173,140204444541135),(1174,9335097457368540455074),(1175,69827377725500),(1176,1044959372391325892),(1177,136901613223960),(1178,972878685320454277),(1179,9371909869178868465806),(1180,127558517170340),(1181,62126433837088),(1182,113260906021007),(1183,382851601616109593),(1184,999900833310261390),(1185,1139529467276443853),(1186,2271904730338006202848682145497134),(1187,77078171576397250046582904),(1188,1148557009912447198),(1189,70126220694607953212260484),(1190,563009331076177940),(1191,8707908162155446968402),(1192,524937356153620029499798626329),(1193,1153060608063275196),(1194,76171071437359852419358856),(1195,9445881505701738938530),(1196,8043748802220791185540),(1197,101167217803412),(1198,572010484829143110),(1199,76776087722471079198212251),(1200,1126021967399051474),(1201,16980336855),(1202,139103792021709),(1203,990895282853150867),(1204,127005942423699),(1205,68726724927508),(1206,238708374114467845),(1207,6494042131851214160008),(1208,137454121795771),(1209,31434322051474522389135381),(1210,16711876792),(1211,15235268792),(1212,7674638263316085088398),(1213,69827377856604),(1214,563000534983155732),(1215,626461136084909589234153734276),(1216,109407715909714),(1217,508960090515693600),(1218,53330475188249),(1219,563003283896442905),(1220,140754200363221),(1221,68723033899040),(1222,563012079385387040),(1223,4612194978515151822873),(1224,468430992672546863),(1225,1148555905367113890),(1226,12752191539),(1227,68727664943149),(1228,10805075984),(1229,1148557009912266936),(1230,508960090515308561),(1231,1787965337157812228),(1232,414377898519330836),(1233,130300517498933),(1234,572010484829167686),(1235,436871705521209361),(1236,68727664771125),(1237,129755728085129),(1238,277331515939624790701357154348),(1239,4169432557562009690129),(1240,103366442524836),(1241,120960776315013),(1242,1040433780048076967),(1243,105011884277870),(1244,1040440926202380420),(1245,70125667413868634723508306),(1246,4516054727946639440464956991503511061453619225),(1247,563000536660877337),(1248,54407860551667615931891737),(1249,1783483730447679532),(1250,563009333223923732),(1251,14610298737421724516418),(1252,563000536661000252),(1253,77077581330112742876848290),(1254,140202498285778),(1255,936845489248239752),(1256,70126184012817578937352326),(1257,563003285439946777),(1258,120960776315090),(1259,8707709976289488437393),(1260,53332622835737),(1261,9371909852130196578344),(1262,1139548159443697837),(1263,16711663797),(1264,1139538264241578148),(1265,76473745614133375316426920),(1266,77077581330115491655917730),(1267,16845881510),(1268,17114800309),(1269,563003286044188704),(1270,140754603163870),(1271,1148555359906652350),(1272,137454121820307),(1273,3837314625581896466439),(1274,1745043),(1275,495453140528291910),(1276,32988100558865),(1277,563003285440167968),(1278,136904768684185),(1279,53332488618001),(1280,62128917282833),(1281,508960090381033489),(1282,62126568210473),(1283,4058752127208035393543),(1284,140754200363189),(1285,391859901389250585),(1286,127558517104804),(1287,1067415241476603952),(1288,136904768684213),(1289,7674633757517434462344),(1290,572024230469492830),(1291,4169459613796068098093),(1292,8117414164280642797713),(1293,631419546256333135840313393314),(1294,118761685827731),(1295,140754200355000),(1296,69521204589670401026965672),(1297,139654017376430),(1298,314473646016437503046470615084),(1299,130857454854319),(1300,9408965503957450866848),(1301,69827377872990),(1302,136904701575352),(1303,1071953480082833553),(1304,1126004373065261234),(1305,124257968619629),(1306,1035944471051493460),(1307,1044962122310688903),(1308,15839076485),(1309,3136216737647807332357),(1310,999893686149185681),(1311,936845490254913671),(1312,1153061709118161007),(1313,131403989008559),(1314,76473118420324672427434146),(1315,8560329700476370092167),(1316,12349390911),(1317,1044962122311188615),(1318,4685981960860727042096),(1319,1148555358832672879),(1320,1148555358832025663),(1321,9664077865),(1322,122058140147872),(1323,139653480439977),(1324,76473081445757435916910752),(1325,684626311486185496),(1326,1071978770998018193),(1327,1134986279256465449),(1328,69827377872958),(1329,12683968544),(1330,138004548583588),(1331,9445872506202152796324),(1332,77380587633858430155210914),(1333,17114243225),(1334,16711876777),(1335,9335047913926496157736),(1336,32039670540121858879045636),(1337,1148555359369805984),(1338,1076490610653593648),(1339,752191854459879465),(1340,123314603042287727034376258),(1341,138003206561990),(1342,574461608994011161171470721160),(1343,62129588469808),(1344,1148557008368713906),(1345,968371786755506323),(1346,14429888659),(1347,3173137230899041058820),(1348,9445881522748464136354),(1349,53332421550148),(1350,572010485097603104),(1351,5963285945831621582885781317689350),(1352,633902377326325248143867379760),(1353,617050326775963684),(1354,76473745609604483901030484),(1355,37480611392548597437677612),(1356,468430992672219143),(1357,1148536666665402566),(1358,7969930302377627287687),(1359,423386199231766547),(1360,1117015317564457080),(1361,572025878663045173),(1362,9445881522747927412910),(1363,936845490254913669),(1364,140202431144134),(1365,1157565308678758569),(1366,1067415241476603984),(1367,572019282063188035),(1368,508960090381459488),(1369,184665178586136583),(1370,16912310332),(1371,8389484636),(1372,1044928033289609351),(1373,120960709206197),(1374,118761685901510),(1375,68725651243067),(1376,15503335559),(1377,4169432591651031081001),(1378,69827176046639),(1379,8560307184677793996933),(1380,9408974512253666926716),(1381,103366241058964),(1382,4132476041012858945552),(1383,127008492937429),(1384,14899929301),(1385,14905541230839514759200),(1386,1040432680335081608),(1387,311992929976338370547801489474),(1388,68725651120160),(1389,8389361723),(1390,382828510462550021),(1391,3837386691975785865248),(1392,1135029716073300092),(1393,1513271053555212304),(1394,168797668150216573936684183442075429158916),(1395,8523702366),(1396,8523595835),(1397,436900846203306001),(1398,990910129817288852),(1399,9445872513898734149664),(1400,1153060609606778989),(1401,572024229395554336),(1402,69827377455136),(1403,108312969494662),(1404,436900847075975229),(1405,414377896640176147),(1406,9408974522153566978238),(1407,15503909077),(1408,990909030104334517),(1409,990910129817288885),(1410,105011884277854),(1411,69826370846779),(1412,1121500772364001442),(1413,1139515171947372722),(1414,1819512527466668073),(1415,69822142816288),(1416,981902380337037398),(1417,4649056922773817245740),(1418,1148548762098712766),(1419,50583642480708),(1420,7859209291242790887558),(1421,1139547059999326328),(1422,9445872513898734010530),(1423,75869282704328803736100958),(1424,66528037658665),(1425,122408425186410819356295234),(1426,119688342092277903713206338),(1427,1004420928631717972),(1428,1148557009912430780),(1429,121502545199136),(1430,436899746557460497),(1431,8560329703775375245478),(1432,119860593524848),(1433,9408965508355497230498),(1434,1044953874564259973),(1435,68726725247067),(1436,68722698330144),(1437,972895731106570438),(1438,118761685926095),(1439,1044953874766020741),(1440,7969952822025031950483),(1441,2576145827664243249198766473297964),(1442,1139548160517701805),(1443,9445881521098660233422),(1444,8117526762517664243845),(1445,8523395679932774629508),(1446,6493974569610130817159),(1447,139654017458350),(1448,959370086871089316),(1449,84122639843424),(1450,1468220762757849127),(1451,200665972908036),(1452,76472675441733133845823633),(1453,1044962121438535813),(1454,2535563671855448907461402672087084),(1455,130300517253180),(1456,1148538315999994054),(1457,68727664902197),(1458,1153058408234418329),(1459,4169432591649823129647),(1460,572025879736934494),(1461,33853944816841031409844268),(1462,127008090284179),(1463,4685909895568966672416),(1464,131404995559591),(1465,972895730301075622),(1466,4169450606599229276177),(1467,7785255666367503343748),(1468,124255820685381),(1469,572019281996005438),(1470,118761685311583),(1471,1044942874816946247),(1472,139102448910423),(1473,15503605935),(1474,3911115110478942609412),(1475,136905037242564),(1476,118761685950662),(1477,815243901531111464),(1478,120960776315028),(1479,136903963353236),(1480,7859128219301800099880),(1481,136904701427847),(1482,55616934111874615582466084),(1483,136905171460193),(1484,38387564205351728073662512),(1485,572024230469156911),(1486,136904768676024),(1487,16711868600),(1488,12349513901),(1489,563003285842878496),(1490,139653480333481),(1491,137454457340082),(1492,990910679573217413),(1493,68725986992195),(1494,17181909208),(1495,62126433706001),(1496,120960574963860),(1497,98967322140813),(1498,1148545463832297679),(1499,15503532167),(1500,69825498636355),(1501,959354691829006472),(1502,140202162692249),(1503,968361891083747464),(1504,130857454854359),(1505,9408843893572164190248),(1506,1139510223473770644),(1507,118211594469471),(1508,8560239617486827618436),(1509,53332488618009),(1510,8560329700476840345736),(1511,7674777876553801015432),(1512,8560253137630484283478),(1513,129757943079076),(1514,139102516822164),(1515,10773137257317103992836),(1516,314468810091766577251578282006),(1517,136904097587413),(1518,77380587498732844852559966),(1519,1130504670063370327),(1520,1148557009912316094),(1521,7969952822025636069509),(1522,76473265944723366846775390),(1523,2039961),(1524,140754200355032),(1525,999917878962151559),(1526,139654017573038),(1527,8744680027829260558468),(1528,1841997539046645766),(1529,139102651064525),(1530,508960090515251217),(1531,139102651064473),(1532,118761685901447),(1533,4686017992406793510960),(1534,9482775003198496850098),(1535,572025879736934462),(1536,2515281263158676100723159224303636),(1537,120960574726297),(1538,990910679572709523),(1539,118761551200403),(1540,14905478176593488027680),(1541,69826371084375),(1542,1044953875101647046),(1543,138554371571901),(1544,508967238012370985),(1545,6308945987),(1546,8523538499),(1547,68723033915428),(1548,121502545084448),(1549,8228220748206714683528),(1550,752158315597078536),(1551,885524789128048197636),(1552,16912310364),(1553,14698610903),(1554,11946737727),(1555,122060489294039),(1556,62128917037073),(1557,508966138500882449),(1558,77380661434362018630697122),(1559,972878685320454279),(1560,855775196853583954),(1561,981901280825409620),(1562,17114218662),(1563,53330340872209),(1564,140204711993439),(1565,127005942497449),(1566,972895729361166471),(1567,11878776892),(1568,3763487110841554223108),(1569,1139548160517439581),(1570,32040297760945562395926534),(1571,138001058357342),(1572,2515298598550982996049172416266306),(1573,9335169515514951745656),(1574,270245118056177705),(1575,68727664771117),(1576,887308094182588581),(1577,88859885128367218314510342),(1578,15503769769),(1579,1153060608398819533),(1580,981897982155882520),(1581,436895898602676244),(1582,1139548159443583138),(1583,1153058406153371744),(1584,131407076245551),(1585,828750302635262097),(1586,1017926228882333860),(1587,563000534513369133),(1588,16040902799),(1589,138551150149807),(1590,17249009791),(1591,32988368936977),(1592,140203303690415),(1593,136903694426133),(1594,2576128491667288936085707345477676),(1595,129757941899301),(1596,14905541230839514701856),(1597,572010485164728345),(1598,9445872503453373489314),(1599,1022438075987951764),(1600,436871705521192977),(1601,936844941103079560),(1602,950360688592978068),(1603,53332622811168),(1604,17181909161),(1605,828696970079412244),(1606,14430150804),(1607,127557644738724),(1608,999912929481719953),(1609,140754603188319),(1610,9445881522748531531966),(1611,9335178463333262827537),(1612,1153058408234393753),(1613,1153061705090981983),(1614,9408911456363406213310),(1615,1004372544080191591),(1616,4686036006804967399511),(1617,572025879535558743),(1618,101165338624136),(1619,563003285574426644),(1620,1153061709319626942),(1621,4464607518428148080678),(1622,66498779238544705485586528),(1623,14295908505),(1624,15503892644),(1625,8744801644812892143752),(1626,8560307182478032404616),(1627,1139537712002777250),(1628,131404391710895),(1629,7637807827212716613768),(1630,508960089911697440),(1631,103913848479780),(1632,1153061709319676092),(1633,1116976830227726456),(1634,12839492372788973043793),(1635,1135008822265348120),(1636,4685909891720273322016),(1637,12876304794493026664514),(1638,2515281262251981731508037960171586),(1639,15973802199),(1640,633902076238757693119887016105),(1641,936843841323016328),(1642,15973802153),(1643,1139548159443484719),(1644,8560221604188903317640),(1645,15503892517),(1646,19948751844240868136501252),(1647,163426221028544491710826299398),(1648,32038674249289998237229062),(1649,468400752277233669),(1650,16711868585),(1651,572010485164728352),(1652,436899197473169440),(1653,1139547610493542569),(1654,119860593524832),(1655,1139532215585275928),(1656,122060287959187),(1657,1135008823070654488),(1658,1153060608667254963),(1659,12148138137),(1660,4686022496006420889679),(1661,75564874335436931207626914),(1662,574474001812039479449749889186),(1663,119687567288493311217205314),(1664,1121515615501484056),(1665,628943666177870458932792934560),(1666,101165808427141),(1667,990909029164458132),(1668,120960574496901),(1669,8117526774614708363397),(1670,1071983720075411625),(1671,563003285440184340),(1672,2576145826151610068497204550615044),(1673,4612235519711716900941),(1674,572025878663061566),(1675,1135006623040782460),(1676,16980025497),(1677,140754200354985),(1678,4685981958661636489264),(1679,122060220809369),(1680,14905541230839514783793),(1681,1116976830026424440),(1682,120960574963733),(1683,68726724984891),(1684,4169459613798484017169),(1685,68723436593188),(1686,8707908162161353261224),(1687,8389492795),(1688,549493036447842323),(1689,127558516908165),(1690,65289336792998573841121414),(1691,4685551089369579905275537075437593),(1692,68726724976693),(1693,999917878961963174),(1694,161083554308100),(1695,11601929382714432092497426012262661514031578480646),(1696,756688308402987032),(1697,1040424431178752087),(1698,104464947396761),(1699,90713736257556),(1700,1144006672785547369),(1701,1842030525804879918),(1702,8560257638483614703761),(1703,1044949476047913093),(1704,891803995416363143),(1705,32989308690452),(1706,3837161484502867968005),(1707,92369916469353),(1708,53330475089945),(1709,97318457409577),(1710,1044936279962443929),(1711,68726725238869),(1713,631419546256495266526410383522),(1715,238717171012993045),(1716,752161617890566214),(1717,508960088367898649),(1718,69827377856572),(1719,572010485164728400),(1720,129757540286501),(1721,810742502202318997),(1722,810740300024455220),(1723,572024229798355023),(1724,68725584339012),(1725,15503532165),(1727,7181320242),(1728,127558852419759),(1729,8523726907),(1730,2535563670948496279326199804018734),(1731,68726725271643),(1732,1121522761791119462),(1733,210472778815035258179799793668),(1734,77682819007700594703638610),(1735,1153060609606770876),(1736,490945691066671136),(1737,9408974522153567109310),(1738,16980304085),(1739,1010196855158174857030877593632),(1740,15089828501747556081668),(1741,29140078370836),(1743,1639378441399312428),(1744,4021858607171692167176),(1745,12752167081),(1746,2150158270771006118243477641109550),(1747,1819524075560099884),(1748,1010193228122421062065237540896),(1749,4169459613797343174701),(1751,563003286044188697),(1752,314468810091802611547632033836),(1756,2619671858843062804484),(1757,572019281391763503),(1758,62870489056614781230874760),(1760,1121515065209725064),(1761,108099036849946628),(1762,68726725247027),(1763,22541666254865),(1764,262463237855265752722788368388),(1765,1153061709319602288),(1766,8707881124070914588813),(1767,4685909891720339972103)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2610774 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcea335c0ef12cd 0x259e17d82a70432 0x2622407c80f02c9 0x135458e4d618ac6) (w 0x1fcc1c5845c963b 0x334444683209acb 0x33540ba8a5704c2 0x136c3ce84d50ac2)) (q (w 0x279a190c63f08c2 0x22f2446c601160a 0x315466a83690b36 0x6c1a343218642) (w 0xd9c1b083c9002e 0x45402f8d10917b 0x772582c0d301b2 0x1b6c13b8b0519b6))) (q (q (w 0x1fd43e2883f107a 0x205c0df83211072 0x26f463c4321800e 0x138c0b88c8715ce) (w 0xb141918b1c937b 0x31f2582c4e3111a 0x157c65888870312 0xd741a34b1d89aa)) (q (w 0x135463e8b0499a3 0x31ec4de850e960b 0xc824dec17109c6 0x26f440f4b1d963a) (w 0x1c1908b1d0fda 0x44468843218a56 0x44606980d90212 0x32b2190cc6d0641)))) (q (q (q (w 0x5e43188ac10622 0x3102318c4d50eaa 0x17c6204b1d8092 0x11bc45d83f90236) (w 0x18e42f38bb087f3 0x6fc0688d3705e6 0x1f6426a87d50fc2 0x1f7419087e5000e)) (q (w 0x42455943218642 0xc8663683209567 0x1354308843512c1 0xef61de832092c3) (w 0xef40e28887102d 0xef61908565000e 0x2a52620cd6703b9 0x2a561de8321000e))) (q (q (w 0x34c06c817107f1 0x135462e43f989c6 0x221c58f818b0396 0xd2258fc4e30aba) (w 0xd5421b84350792 0x11641ba837d06ba 0x158c24683a90756 0x28dc0c5834a8753)) (q (w 0xe342f584370a9a 0xea422c845f006a 0xc821c6c563091a 0xfe21d4ca95163e) (w 0x1fb429586e50222 0x1c40f87c11036 0x4461de81bf0752 0x60a1d4cd8f1865))))) (q (q (q (q (w 0x10d41aa81350806 0x117c2b1838d0bd6 0x1f742f9889b11ea 0x34400387d909aa) (w 0xe24525834a877b 0xe341ae85eb086e 0xe262b1845f08b2 0x44419083bd037d)) (q (w 0xcdc18b8b0c8223 0x71445a43218676 0x18c45ac82dd071b 0x13540b5816d0eaa) (w 0x159c19f43bd8f3a 0x18c219fc79d09aa 0xcfc16e87c500ca 0x44442183bd0236))) (q (q (w 0x33f219fc1bf01a2 0x30d42f685ef1aca 0x30721dec1c50ace 0x1f1436d82c504ee) (w 0x44c19383bd05ba 0x20fc3ce8843067e 0x6fc068811109aa 0xcfe0038817107a)) (q (w 0x9ec19d82f311a1 0x5c433384d510ca 0xc8c68182c687f3 0x1d840bc8b59040e) (w 0x11842b381c507f2 0xafa1fcc4d50f72 0x18e40eb85e90366 0x3564179829f062a)))) (q (q (q (w 0x1f4c6a482770676 0x199c434886505ba 0x135406883f902e2 0xfe619f8111037e) (w 0x75c02f82471b91 0x2d62318c29f03ba 0xef21c6c179071a 0x63461a46e589aa)) (q (w 0x1b9606881c50dca 0x11ac23684e11639 0x73c668845c916b 0x27d416082c50bde) (w 0xb7419386a109aa 0x6fc06886e50d43 0x9dc62043f987f2 0x2a404a850e8dcb))) (q (q (w 0x25613d841b1852 0x852054c35508b9 0x17422cbca310b2e 0x19f435484e10df6) (w 0x17419d850f0cf2 0x9ec20d8a031852 0x108420745d182e2 0x136c2d7809d06ea)) (q (w 0x235c267846f1866 0x33740bc838d0092 0x1fb408d85d10ea2 0x74c00387951036) (w 0x1dc3a8438d82e2 0x358c04a837d0692 0xa4c14a868b0fe6 0x44c61a866f0bda)))))) (q (q (q (q (q (w 0x159c0b8838d0212 0x34c06c80d1038a 0x1de00387950fda 0x9dc19c86310675) (w 0x156c06980d902e2 0x206c3f680770f82 0x208440f8007104a 0x6fc088800707f2)) (q (w 0x12341c44077867e 0x1dc3dc809589aa 0xcfe08881bf01a2 0xe262d784fd1291) (w 0xcfc1c6c6631ac1 0x1d8c1d4433f80ee 0x1e5405f83890612 0xcfc41286630c1e))) (q (q (w 0x1de03b8111000e 0x60a19fc7890779 0xcfc35043a989a2 0x1fac26a81bf01a2) (w 0x1dc00387d90222 0xef62f58964867f 0x255c27a85910305 0x1e2430d88990fee)) (q (w 0x132c1d443f98fd6 0xe2405f83f90753 0xcfc3f586630be6 0x1c08880770fb2) (w 0x139c217846a817f 0xcfe55686348223 0x38a1c4c0bf0ee5 0xfe6049866d0d1a)))) (q (q (q (w 0x1d946a182dd1609 0x199c05f80070ede 0xe2605f87810712 0x2d622e8cdc31141) (w 0x10c4235463182f2 0x2521fcc3f91b86 0x1c3b783890eca 0x25605f81bf01a2)) (q (w 0x11ac23684e106e1 0x1a0421880bb0dce 0x7740238067183e 0x325c13b8ce303ae) (w 0x2ee3b38d4119b6 0x10d45da896518b1 0x2ec2b38bd50bd6 0x1dbc0df80d10a56))) (q (q (w 0x1dcc04a860f000e 0x2ee05f877b0efa 0x1dbc05d838d0129 0x1ad205dc0bf000e) (w 0x3dc05d40bf8822 0x9dc13d87488713 0x19b61678968871b 0xe2445384d51719)) (q (w 0x1d021c4c0bb000e 0x2ba075c0eb01f6 0x100c00b40fb812e 0x7146a2468187b2) (w 0x1a362af83a68d17 0x18e4446818b18f9 0x1742350c4e309aa 0x75c1448ce3008e))))) (q (q (q (q (w 0x156c15082a703ba 0x10d422b45d184ee 0x12bc0b346b58996 0x12be04d8cbb02be) (w 0x2622373c05b0161 0x35cc22e47638ad2 0x134467647f38a4e 0x123c4a1488d8996)) (q (w 0x7341c185509143 0xf241a541cd8b66 0x48c21b8b768707 0x15462478d0908b2) (w 0x13542a848a781ee 0x229a4b4c0f711a3 0xd74685498982ee 0x2c161ad87f2952b))) (q (q (w 0xe8a0ddc1bb03ad 0x123c04184271302 0x302c37949819142 0x22142178dce963b) (w 0x85c5ec8da70d32 0x1f1c16381cb042a 0x184c3248a15062a 0x18e436785e90c02)) (q (w 0x321c25a85bf1992 0x1e143de850d0a1e 0x173a58fcae90f92 0x2d663b58699049a) (w 0x221454b86b7151d 0x2bc235bc04d1a7e 0x6fc3e348858c02 0x115c50a80d1091e)))) (q (q (q (w 0x18e42f386011762 0xd6c14c850d096a 0x123c22b41bf89c6 0x1e8c6e54a8f86b6) (w 0x214a578c8650c1e 0x143c6438da71992 0xcec1368275066e 0x1f3442882f309c6)) (q (w 0x2bc035873690a7 0x51c27f84010956 0x8dc4fa815f0266 0xc4447c809b147a) (w 0x5cc3bd875b09aa 0x18fc429816b02e2 0x51e23087ad15e2 0x1c841d183770539))) (q (q (w 0x342404189810d6a 0x10441ad848f0dea 0x214e286850f096a 0x32a414e84971999) (w 0x12d420988910b22 0x14342878c87062a 0xbcc003861b066e 0x1f4c64987c90f7a)) (q (w 0x214c1c64981828e 0xbcc271893b0676 0x222418b8ce090a7 0xcdc503826b04e6) (w 0x26f419d86170b3a 0x138c3e487bd0f76 0x214c3cf893b0ece 0x51c179893b1302))))))) (q (q (q (q (q (q (w 0x1e144b4876690a7 0x173c2cd88829303 0x229a441c8910b06 0x9dc4418af18f72) (w 0x156c19a831509aa 0x1e244684b8d84ee 0x5ac5c648d191e6 0x13544414b8d85e6)) (q (w 0xc540b88b8d0f02 0xbcc13b855b066a 0x2fec6cf85d29107 0x1e842a84b8d8b3a) (w 0x2e3426a80f71962 0x6440c986c50e62 0x2ba453f861b0ba2 0xcd4441831909c6))) (q (q (w 0x5c44c082770ab6 0xbcc0a3885302d6 0x214c0b5800711a2 0x1abc3ba45518f3e) (w 0x15443cf809505ba 0x156c441863f09c6 0x214c0b581711302 0x219204ac5f3028e)) (q (w 0x1eb44c441479982 0x1546271850d096a 0x15443cf82dd17bd 0x17cc28684b50c72) (w 0x51e04a814709c6 0x5ac0b889690ef5 0x29620a3c7ad028e 0x17460b585518f3e)))) (q (q (q (w 0x1432429ccc10fa5 0x160c25a85cf1936 0x220e30788c30c72 0x2c4a468c24d1625) (w 0x23e43f5823f05f6 0x220c3dc84d50f3e 0x24ec19c82df062a 0x2bc2441cb2104ee)) (q (w 0x18e448486390c1e 0x220c0b5817109aa 0x214e0a3809510a6 0x18e428b8bb514dd) (w 0x352430b860f10b6 0x25442985530ab6 0x138c58f4853828e 0x5ac0b889809107))) (q (q (w 0x73414e48839106 0x1e5c3e586111722 0x2cac28b87850c72 0x259427181bf0f76) (w 0x145c2908cb1046a 0x185c42d85d106b6 0x11a20dfc8830aa6 0x2fec217846b0d6e)) (q (w 0x12d420985bf199a 0x2c3c2868c870a1e 0x9dc003861b1276 0x156c5738ae91772) (w 0x1e8445341cd89c6 0x1dd22dfc16b0d42 0x2f742ce85bf0aa2 0x7340b8816b09c6))))) (q (q (q (q (w 0x51c42981bf09aa 0x166c5444095812a 0x22443fb85830b9e 0x210c13b86db0f3a) (w 0x135404a87c5107a 0x28544428bfa828f 0x17942f38b04837f 0x20dc5fd85830c6a)) (q (w 0x51c3cf83110712 0x2543e2883d04ee 0xe261c48836839b 0xe9a0e6c4d50399) (w 0xb2c380455186ee 0x2fec1c445bf81fa 0x20f413b81470b06 0x13543cf863d0f8a))) (q (q (w 0x1c8204ac1cd012a 0x51e0bc8aa7147e 0xa0c03681c91aa1 0x21bc5a4822f0e42) (w 0x51c132833b05e6 0x11a41b4817913ea 0x10442098ccd085e 0x186c643850d0a1e)) (q (w 0x13543e487bd000e 0x17cc333860f0f9a 0x13220e6c171012a 0x1ac09042839996) (w 0x13260318d988713 0x21722e8c06312d9 0x2c8442846a195ce 0x1c062718b6e8d6f)))) (q (q (q (w 0xd6c6018d09098d 0x11ac0268c448f2f 0x3dc22f47f788d2 0x64454983a490a7) (w 0x220e1ad8cb10abe 0xa72085c2890215 0x214a442c4230842 0x214e1ad848f09aa)) (q (w 0x269a448c5b518b9 0x21441da8acd1b32 0x109c01b87a8914f 0xfc420a84690eb6) (w 0x294c19d441587de 0xfb4437808f05e6 0xccc59888bd0b22 0x1054666849718ba))) (q (q (w 0x199c3d688510c1e 0x17cc003861b0f9a 0x12d46098c87012a 0x105628784110a1a) (w 0x214c3b381cd0e91 0x73628784150836 0x8c10f868500cd 0x1dd429a81db03ae)) (q (w 0xba033c3691106 0x88c10f806319c6 0x1b7435d866f06a2 0x19c083831b0da6) (w 0x160c02685cf049a 0x10bc31d846b08d2 0xce466682f305be 0x73413b8b211276)))))) (q (q (q (q (q (w 0x104c333863f0c1e 0x12d420884150836 0x14342878c871826 0x2542f980070c36) (w 0x274491402f90a6 0x136c4b08037053a 0x1f3464b874902f2 0xbc23089db0c1e)) (q (w 0x9d46718c8080cf 0x1bfc288841f114e 0x214440286c90506 0x2cc41998c5c839b) (w 0x13544b081cd0796 0x199c3d6877b0c1e 0x136c2f980070c36 0xc6a0e6c4dd09c2))) (q (q (w 0x2d6453c81fb0dae 0x28f20fdc41705be 0x1d344cc886f0b26 0x236464b81fb0f1e) (w 0x199c19c82f30c1e 0x73413b8b211276 0x138c27084dd00ce 0x186c429802f09b6)) (q (w 0x341a017c0950be6 0xccc62c406786b6 0x1d945d88631086a 0x73601b860f09aa) (w 0xb7462e81c91161 0x40408180ef0e7e 0x1354333860f039a 0x17cc42987650e86)))) (q (q (q (w 0xbc0b98171012a 0x73616582b4805f 0x7ee2f882ab1761 0x10dc21a80170695) (w 0x2ed4699862f03f6 0x32c405d89650a42 0x216c1ad860f0a2e 0x17cc42986170cce)) (q (w 0xbc6ab8553012a 0x7ee2ce8c0a805f 0x1c0c354827115c5 0x1a4c34b83fd0d76) (w 0x21c2b683aa8447 0x1a2a138c35b091e 0xa40cc42ab864e 0x17341eb82828053))) (q (q (w 0x364069867c86a3 0x5940a18630882b 0x2f3a0a1ca13015e 0xc3c488441f8842) (w 0x144224bc4d50206 0x14cc618435186a2 0xd6c1d245338366 0x11a41b485358ada)) (q (w 0x1d0c0428ccd085e 0x183c3bd8c970826 0x24c01780070c36 0x104464388530eee) (w 0x178a342c50d0a1e 0x14bc02682230216 0x302c23584690632 0x3334217849d1232))))) (q (q (q (q (w 0x321c286850f0126 0x2c72085cae916de 0x2dbc0858c790b3a 0x1dd464386850f02) (w 0x1c30d82990176 0x42e42987770126 0x1cfa111c56d051d 0x125c017428f81e2)) (q (w 0x42e429810b0ed2 0x14be2ee84630a6d 0x17341248bf10df5 0x91c19c46858a22) (w 0x29e435c81b904d6 0x2ab429046858d0a 0x14d42b6835b0822 0xdb434285390a26))) (q (q (w 0x1ddc04981d306d2 0x1a12345c4dd09c2 0x1a2c236853d0096 0x325c3a180850a5e) (w 0xbc0e980bb0eea 0x137427087770126 0x1dec30788bf0b36 0x42c271878109b6)) (q (w 0x239c147404b90a6 0x12c16481a30a7e 0x42c2718781064e 0x12e429802f0c36) (w 0x23c08080fb0e7d 0x13f462c842311ae 0x1d9451489f509ea 0xbc04283270c1e)))) (q (q (q (w 0x12c0b9874302d6 0x6fa085c8530176 0x1dec3338b7b065e 0x2ec3ba810b0f02) (w 0x214c02584d50be6 0x1e043078a728217 0x2ec08584db09c6 0xbc025816b092e)) (q (w 0x36466e404b90a6 0x45c08d84310217 0x11bc1b68c1308d6 0x1cc03f87368347) (w 0x10441b489f50a6a 0x10bc56f8ccc837f 0x6fc234828f8bba 0x14346438c1310a2))) (q (q (w 0x186c003802f0a1e 0x11a42178ccc88db 0x1fc4fa801c892f 0xda429a8073010a) (w 0x183c64b8411005e 0x104c6438c13092e 0x186c003850f0a1a 0xc9c2328532892f)) (q (w 0x15d42bb85370a72 0x325c0d184970af2 0x12c01781d308da 0x10c407241a38c1e) (w 0x11ac23780210092 0x396609811b022e 0x177421782270c59 0x39429a836908d2)))))))) (q (q (q (q (q (q (q (w 0x325c209874b010a 0x183c0d187e10fca 0x304c01781d3000e 0x12c2878411190e) (w 0x143c0df802e81cb 0x52404b87288347 0xc2431888ed1692 0x27d404281791426)) (q (w 0x127450a87b90ec2 0x68c20d8667199a 0x186c147886d08d2 0x304c01785f3000e) (w 0x12d42878411190e 0x39607286a10a1a 0x5260bc8a1318b9 0x212420d8757010a))) (q (q (w 0x143c208802f0c1e 0x3943d0850d096a 0x16aa0d1c8530176 0x333448c8c0b0632) (w 0x1c044de849b0e72 0x21143ef81a3109e 0x143c2868c8701ca 0x12c003861b1826)) (q (w 0x18b2072c8530176 0x119c6cc80230f1a 0xa0a0d1c117023a 0xd420dfc4dd09c2) (w 0x68a113c4dd09c2 0x34c3ac41a38d72 0x89a0d1c1a301b2 0x14bc0d184dd14f2)))) (q (q (q (w 0x25844488b30851f 0x6fc1e587ad117e 0x136c003861b096a 0x14ea232c60f01ca) (w 0x1774231852f0b5a 0x1b341da87330346 0x5e463481428347 0xc9c45f84d5010a)) (q (w 0x68c20c87ad0eb6 0x74c23285110822 0x136c42980bb005e 0x39426e84e109c6) (w 0x2144402860f0096 0x50e07284e310ca 0x3940a18c39051d 0x1c01781d30096))) (q (q (w 0x1aa419d41a38c36 0x106620b85c50de6 0xa2408d810b022d 0x14dc6bf846706da) (w 0x68c2ba85770a5e 0xbc0e9860f192e 0x42e0a1804b01ca 0x24b43b081bd145d)) (q (w 0x1754132827b0ada 0x144425a81bf07ae 0x186c147859b0f72 0x138c00381d310ba) (w 0x217414785a10832 0x74c003861b0216 0x137427084e3005e 0x42e0a1804b01ca))))) (q (q (q (q (w 0xc9c29b860f149d 0x50e1a083451022 0x104404284d50291 0x325c3a582270293) (w 0x183c330859b0fca 0x1fac3f08789064e 0x1c30d81430216 0x39427184db005e)) (q (w 0x1d5c0a483508217 0x19842cd8849192e 0x1e8442783270c1e 0x137408588450ff2) (w 0x39426d84e309c2 0xbc003861b0176 0x42e18780e590a6 0x2d420a1c56d1271))) (q (q (w 0x69408581430bda 0x12c0b8802f01ca 0xd6c4dc83a68097 0x2d6c24780870dea) (w 0x2572072ccb10312 0x42e2178c0b0a5a 0x5263ba85550ef5 0xe1c00b83bd1141)) (q (w 0x9c435a83a707fe 0x5241ad848f010e 0x321c14141a38aa6 0x78416341bf8a1a) (w 0x18ea113c5ed12ee 0x9c62f28c7f197e 0xa0e0c4818f0285 0x50c26a810118fd)))) (q (q (q (w 0xa3e017835b034e 0xa142f78d250549 0xe1e48782c686a3 0x10662f38aef058d) (w 0xbcc31c823713cd 0x10645d880d111ca 0x10661a881710506 0x7841a883870cce)) (q (w 0xa0c2f981430322 0xd6c2be872f09aa 0xbc23081a30aa6 0x7ca1c3c04b0b26) (w 0x16c0e182c70dee 0x344077811d069a 0x118e2f6851918fe 0x199c47c81bd0831))) (q (q (w 0x164c14185f30406 0x118c0a18191070e 0x1cbc0b8828f09aa 0x11840d1835b0afa) (w 0x68e017804b0aa6 0x1484294819104e1 0x15f439784d50346 0x12c2a9802f06b6)) (q (w 0x3940d280ba8347 0x154c0d180e59962 0x1f14017c02f0096 0x68e2ef89908097) (w 0x80e01788530ee5 0x33b4138c4351399 0x5b43aa8333006e 0x1e7417983090676)))))) (q (q (q (q (q (w 0xccc19842838c1e 0xa3e307879d18ba 0x164c2e7859b1666 0xa0c31d85830b22) (w 0x183c13b802f0f3a 0x20f404a85f30cce 0x80c26a8617005e 0x14c1d0404b8096)) (q (w 0x72416342038756 0x20da198c3230507 0x1cfa025c02f0096 0x9cc5fd4387820a) (w 0x4241b6846e8833 0x10c62188a9e88c7 0x14a2232caaf1009 0x89e2b68521044e))) (q (q (w 0x1644147896119d9 0xc9c62e82270666 0x13543ce860f06b6 0x214641428f805e) (w 0x173413d84110eaa 0x160c41e859d17f6 0x15b44968323044e 0x1354147884306b6)) (q (w 0xbc095802f0f3a 0x2461438090844f 0x9cc17d820517f5 0x12e113804a840b) (w 0x12e025802f106d 0x2d32113c1cf058d 0x147c15b406b80d6 0x1e5c3178094851f)))) (q (q (q (w 0xd6c29080bb08cf 0x12c2af80e50a2e 0xd6c233852088d7 0x12c2af80e50a2e) (w 0x33b41be8cd888cf 0x10dc21a834b146e 0x125e0818bb088db 0x18bc4d7875508da)) (q (w 0x1f1436d883d0ee6 0x6440c4802f012a 0xd6c290896501ca 0x11ac0d785170abe) (w 0xbe233804b1962 0x151c025c4070b75 0x179c4f3847f04b6 0x206a04ac65d0cbe))) (q (q (w 0x308425a84bf0ce6 0x22e43e440e590b2 0xde42b3854c88cf 0x1594555887a88d7) (w 0x21644c6885088db 0x20e40b8849b8cc6 0x122c1698a2c893b 0x1ddc24e8be88a3f)) (q (w 0x11b43e484870a3e 0x19444ef446d90ba 0xb3441c8a1f172e 0x2174415846d0fc2) (w 0x215435b846688db 0x119e415884508da 0x22ca236c2cd173d 0x1554428449d8bde))))) (q (q (q (q (w 0x164c18486368a3f 0x11fc48783250ca6 0xda40d9891b058a 0x183c28f85370a72) (w 0x15dc2ba87a701ca 0x20ac233883910ba 0x9dc67287c881cb 0x216442881711316)) (q (w 0x2162296c4831336 0x206c243899b13a6 0x1f82296c85d0a5a 0x215441c852d118a) (w 0x39642e882b01ca 0x5c008801b0e3d 0x243c5f08ca909e2 0x126c3d387a30c56))) (q (q (w 0x274c42c860f02e2 0x14b40c3881a8a5b 0x1f243f081710936 0x6e20c3c2d1059a) (w 0xdbc37886b90d6e 0x155429b8539009e 0x15d410083b310a2 0x21740c388550aee)) (q (w 0x1ddc07284671056 0x1adc42a40e59072 0x56a0c3c2d31202 0x15d423e8d3b06d2) (w 0x61c24484fb0aee 0x20ac42e846701ca 0x17bc26d8d1e81cb 0x26dc31f86a10582)))) (q (q (q (w 0x27e20adc5750af2 0x1adc480418782e6 0x15d4655415b82b6 0x56c42a41b98aee) (w 0xde4422415b97ce 0x9c28f88448403 0x238c3234027838a 0x1f221d9c5750af2)) (q (w 0xa341d982c90d6e 0x11b6236882a88cf 0x119e236846710a9 0x6cc23f81b90401) (w 0xc541d982c50bde 0x136c2ba85790c8e 0x1f2416e863f0d42 0x10b454341b98be6))) (q (q (w 0xa1415285e30046 0x4740228027058e 0x1ff42bb8171022e 0x15d42bc8647062a) (w 0x136c568881b01ba 0x1ddc3f0863f0d42 0x56c41c84670372 0x24b2013c82b01ca)) (q (w 0x155c2e7415b8ad6 0xb443e4885104ee 0x21142ba8573173e 0x136c23e41b986f2) (w 0x121c0dc8ae70403 0x20ac072802710aa 0x3962aa881e804f 0x6e60c6818f0be1))))))) (q (q (q (q (q (q (w 0x1f6a1d9c057058d 0x1c8a233c7d9000e 0x191a236c02f000e 0x1c619449b8ffe) (w 0x17ac23b451f9622 0x18d2296c0330a4a 0x1334138452f94f6 0x14ce1ad881c84e3)) (q (w 0x14fe2d7837f0a91 0x8608d8021022d 0x151e56c8adb1385 0x199a2b2c6570b79) (w 0x15de31e863b0c1e 0x69c292803503e5 0x16ae041874a8afb 0x75a2d6c3011899))) (q (q (w 0x12e41da462d843e 0x138c63d8c870c6b 0x1b4c18d860315e6 0xc6e0b886c50d76) (w 0x111c022802514e1 0x194e08b811d0896 0x195e21d8295019d 0x163a342c5ef08ed)) (q (w 0xaca345c6c50e62 0x1a4e14c82f311e6 0xcd234bc55d0a49 0xd44aa46b985fa) (w 0x176c4d18528806b 0xbf415382a30322 0x2ae403d894a8d93 0x19b416781c503ea)))) (q (q (q (w 0x1c01788168cdb 0x17ac6b882a68daf 0x160c0338a8f01a2 0xd6c3128623096a) (w 0x62c0c7854c8dbb 0x1bfe3cc83790def 0x1c0e27b84f10305 0x1cce3ed802f08cd)) (q (w 0x1ec239cc2d3173d 0x24923a6c76517ce 0xb3c492478d8596 0x1e2447982b68f2f) (w 0x6240c682f305fa 0x1ff644f84ea8f53 0x1bfc0028cb10e45 0x5400780190abe))) (q (q (w 0x634612481d8312 0x1ae43a748538316 0x35740f982d504ca 0x3c00c8d57010e) (w 0x154c0c58189002a 0x357216ac7a1103a 0x214c16a481d859e 0x1bfe2af86fe85ab)) (q (w 0x6416a87b508da 0xb563d08015001e 0x1d3c15185db0db9 0x3c00c80d101fa) (w 0x1ea424787bf002a 0x6242a980050e46 0x3c00c846d0f6a 0x62449c46dd802a))))) (q (q (q (q (w 0x1e123d4c6dd031e 0x1e540028559103a 0x1d3436e82d50f52 0xdcc4bf42d58eca) (w 0x1b7600a800f0032 0x1d363b2878d0f11 0xbf419a82770e6d 0x6340c582c7062a)) (q (w 0x5400787970e42 0x1644293478d8032 0x63c0c483570f2f 0x1b7421c83c88f53) (w 0xf2236ec7a906e6 0x11f421c87bf89f2 0x1ed43d486dd08f6 0x3c39d84890f1a))) (q (q (w 0x327236ec0150032 0x10260b38409081a 0x1d32037c0d700dd 0xb563b282d50dba) (w 0x35c36ec42d088d 0x1d3627987be81af 0xbcc3b2cb510f11 0x1c8c3da8985130e)) (q (w 0x63400c800508da 0xc540c48015001e 0x63c0c48a0c8f1b 0x62410485230b32) (w 0x34e43b247bf831e 0x188417984c10d32 0x1e3c0c4818d0c46 0x1d3423b47658f4e)))) (q (q (q (w 0x10cc2408bf306e6 0x64007846d0e76 0x132c339474d802a 0x1cec5f9874d0792) (w 0x64007880b08da 0x258c39d474d802a 0x5400c800f08da 0x271c38d8c5a903b)) (q (w 0xfbc1b786eb0de2 0x14dc02787a90792 0x22242eb85d90c12 0x11b43d3878f0c8a) (w 0xb540078019002a 0x1bc640e859d0aaa 0x106c0b78cbd1891 0xf241b98a5d003a))) (q (q (w 0x5400780190f52 0x137c272861b0f1e 0x167440e86f109b6 0x1cec10787b90b72) (w 0x5400c800f08da 0x16e62aa82d50a56 0x34406e8bc50f11 0x3122378c189031a)) (q (w 0x111c24f8501097a 0x10e41e483ef0de2 0x1e3c3d481b9084e 0x64007873b0c36) (w 0x1cd240ec2d5002a 0xfbc6248b850a0e 0x111c22483c9097a 0x1ea40dc84270872)))))) (q (q (q (q (q (w 0xb5430d87a70f1e 0x3c236873b0aaa 0x16e430780150032 0x14e45aa85368793) (w 0xb5437883c88a0f 0x155440e850d096e 0xb542dc81710c1e 0x5400c800f08da)) (q (w 0x11240128b848793 0x12dc30781b9084e 0x32f43788653023a 0x1e9c16a85b902e2) (w 0x1e820dcc3c90b3e 0x1d343ca81b90dfe 0x64007880b08da 0x12e459b41b9802a))) (q (q (w 0x109c4368759076a 0x16641e583e71762 0x1e6439e85270b06 0x1c8c6468cb106b6) (w 0x82406e80d901a6 0x62400a800f0032 0x1ed43d3878f031e 0x1e346c943c981a2)) (q (w 0x180430185bb0f72 0x160c2cc8623076e 0x32341ad87990a4e 0x1ed4107818f0412) (w 0x5400c800f1016 0xbcc3df855f0aa6 0x83e0c4818d056e 0x1e5425f81e51391)))) (q (q (q (w 0x1e2415b82f3041e 0x63406882d50792 0x6e43da818f0312 0xd3c519862083cb) (w 0x12fc223844b0bb2 0x83a1e4c18f0312 0x1ed41e487230206 0x5400c800f0372)) (q (w 0x1874151420f83ca 0x9a43b243c98bb6 0x1d142e685cf0826 0x1aac25c83c905de) (w 0x160c2cc83cb1a72 0x1cf439085530a4e 0x32c40a1893906b6 0x1e3c0c781890412))) (q (q (w 0x1d3c0f281b90f6a 0x5400c800f041e 0x142413781ea831f 0x15b420986df0e42) (w 0x14a45c283530aa6 0x112c215834f005a 0x1e9c0c489a1088e 0x16142c1897d05f2)) (q (w 0x63c3ca84bf138a 0x3c0f2820f0e9e 0x6e43da80150032 0x109c224418f85aa) (w 0x7cc042801c8373 0x3c00c826504f6 0x15bc0c58189002a 0x35640c782770f0a))))) (q (q (q (q (w 0xb540c5818d184a 0x139c485400f8f3a 0x34c2628679085e 0x5638780d901ba) (w 0x18f2023c0470231 0x31620c4ccf5196e 0x11ec67681710912 0xee41df8349078a)) (q (w 0x11fa0c5c00f0696 0x120423d418d89f6 0x63e007834b0692 0xa820f2c28d1501) (w 0xd2454d42098332 0xd240c6420f8696 0x11ea137c00f0696 0x3c1a58349090e))) (q (q (w 0x1cf42cd8d0c8793 0xd241a68b7b0c96 0xce413b8721001e 0xd2c1a48bc68b73) (w 0x2e0c39e45bb801e 0x89414687cb17f6 0x9cc63c8ad30e9e 0x12d434c86f3042e)) (q (w 0x143454687250826 0x1c8c4f58cbd0a1e 0xc5c6768667031e 0x1c7c2dd85b90632) (w 0xee41df83c5067a 0x9bc394818b001e 0x11120c5c3c91016 0x63e1ea85070bba)))) (q (q (q (w 0x9be06a80db0cf1 0x15342a4825b0b79 0x271c37585068793 0x16e6046814e87ab) (w 0x1439184b11251 0x62c588834b0ab6 0x3c1e283b9077e 0x18762b487468b77)) (q (w 0x147c30e46238fde 0x186c30e463d891a 0x3c1a383b9069a 0x1c942b484c68de3) (w 0xa641a3834d0de2 0x16ea37fc00f03a6 0x156c0028723091e 0x62c58886ff1016))) (q (q (w 0x3c1e283b9077e 0xd2c1a384568b77 0x2c442ad80050e46 0xf141dc83bf0316) (w 0x1aac3924735801e 0xefc0c58b1108da 0x1d3600783c50772 0x149c0c882fd054d)) (q (w 0xd34068874d0b06 0x12d41a3846d0e4a 0x2c4437f880b0e6a 0xf141dc83bf0316) (w 0x1c8c1a58929001e 0xefc0c58b11000a 0x156c00783c50772 0x1cf239ac6ff1016))))))))) (q (q (q (q (q (q (q (q (w 0x267c2af89c31586 0x36406989f30e8e 0x319c15285d70bb2 0xd3425a8dc50c42) (w 0x1cfc1a3833d0e3e 0x1c942ad8d390b76 0xefc0c58b1108da 0x202c00783c50772)) (q (w 0x1c8c1a58bb10dfe 0x156c0c58b11000a 0xefc1e286ff1016 0x722ecc00f0772) (w 0x8ec1178a03139e 0x12d41cd839f0b32 0x6445d889390a4e 0x11b41a58347069a))) (q (q (w 0x2c44002872319da 0xf141dc83bf0316 0x1bfc405855b001e 0x1d3639a85bb0e7e) (w 0x8a41cd839f139d 0x149c3a381b10466 0x26bc2ec801d0b06 0xa641a3834d0e9a)) (q (w 0x62c588846d03a6 0x1cfc37f880b0ab6 0xefc1e287350b76 0x149a119c00f0772) (w 0x273a2ecc7f319a6 0x17642cc823b045e 0x743a3839b073e 0x8cc06884531902)))) (q (q (q (w 0x1c8c2dd873f0e6a 0x202c236855b000a 0xd340e98ced0dfe 0x62c588834b068e) (w 0x3c1dc83bf078a 0x214212401d8532 0x15b4119c3a1074e 0xee41df8349068e)) (q (w 0x16ee00e8721001e 0x202c236856d0e8d 0xd1c1a685bb091a 0xefc1e2818b1622) (w 0x74390800f0772 0x242aa81ee8b77 0x1c7c1a6861d1016 0x743908349068e))) (q (q (w 0x16ec28f8b110e46 0xefc1dc83c50316 0xd1c1194009801e 0xee41df856f0692) (w 0xd1c1a6863d001e 0xee41df83c50316 0x12d4580401d801e 0xd341a3874683df)) (q (w 0x202c0c58b1108da 0xee41df83c5003a 0x74200ec56d001e 0x40c22d423394aa) (w 0x1c8c1a583470b77 0x318432f45d9800a 0x1ca426d83150636 0x2b6c2868ad91ab2))))) (q (q (q (q (w 0x19a413b817118f6 0x1c7c2478ced0e7e 0xf140c58b11067a 0x1c8400783b9077e) (w 0x17642f9861b003a 0x1439180090e9e 0xee41df818b1622 0x1d1c2af800f078a)) (q (w 0xee41a6861b068e 0xd1c1a68623001e 0x3c1dc83bf078a 0x123422b433d8c36) (w 0x140f787228bb3 0xd1c19e86f11016 0xf140c58b110696 0x1d3c00783b9077e))) (q (q (w 0x12342dd41ef8012 0x1c94236851f0fde 0x2c441a5834703de 0xee41df83c50316) (w 0x7be004874f001e 0x1cf430e81e50791 0x154c2ad85570fde 0x1d3c00e872103de)) (q (w 0xd1c1e2834d0012 0xd2c1dc83bf0692 0x108c1d24009801e 0x7964988746803b) (w 0xcc1d241ef8742 0x148411a83dd0362 0x168c515433d8e8e 0x3e439d434d83d6)))) (q (q (q (w 0x4400443c581d2 0x3ea28fcb3108db 0x14742fe45bb80da 0x17f626085108a3b) (w 0x2f2201dc03f0075 0x27542b4803f86b6 0xfc494403b8076 0x188e13b86b8807f)) (q (w 0x22f431ec4d308ad 0x128c20288bc8de3 0x1bfe2198b4b08f6 0x1c7e203840b08f9) (w 0x1c8e26984cd0021 0x5660588159016d 0x1cd6112821d0675 0xe9239ec4371681))) (q (q (w 0x2c4a3a6c37d00da 0xdac2344765848e 0x5dc07b8bba8f1b 0x54417481568f1f) (w 0x1a5e28b869685d3 0x11623cac4f31179 0x17ac29247a1899a 0x12341ad85691252)) (q (w 0x1ea61b3868e8f4f 0x24dc257824f1aa1 0x864153424f812e 0x1e0c28844af8436) (w 0x1c43a747b5897e 0x1efe2b48c0c8f73 0x5cc0b885ab0ed1 0x25641b980108b57)))))) (q (q (q (q (q (w 0x1d3c14b89b48f97 0x35ec0e380c108d6 0x154c6ba872f0a2e 0x145c38f83c8852f) (w 0x11ae1bc8487172e 0x1eea3f9c7e70aa6 0x1f7c2ab881d94da 0x121c45487dd0fe6)) (q (w 0x154c23382970fce 0x10041ed81828fe7 0x3cc09148538946 0x1fa4331876290db) (w 0x13dc2da89488ec7 0x1e8c18484cf0306 0x1e242f988991652 0x119c331860f0c7e))) (q (q (w 0x255a43dc7e90ec6 0x1c0c5f0894904be 0x198c3c485910b26 0x21ec3f4876308ce) (w 0x21ee26781828ec7 0x1b3459286091429 0x1f2a366c6e90dd6 0x15a423e8c2712ca)) (q (w 0x175c2898a1509b6 0x121c3b187eb0f12 0xb1a441c7e90fca 0x14dc0d98369122a) (w 0xc5444188918a72 0x9dc24387f30672 0x201c3f484670fca 0x11043b187eb0fbe)))) (q (q (q (w 0x1fcc2b1846a8fe7 0x1fa422084670ec6 0x32f456f83d488d7 0x11ac67287ba87ab) (w 0x11ae3f4844108ce 0x5c42d58dc10ed1 0x119c243846b02d6 0x11ae3ee87e90882)) (q (w 0x278c2f584d50bb1 0x1f643f4856906b6 0x11ac44d8a6d08d6 0xdfc59d446b8be6) (w 0xd6c28985208b57 0x11fc2f5894e8ec7 0x14941f180348fe7 0xd2a01ac1a70a46))) (q (q (w 0x13e43ca488384ba 0x1b3636685068f2b 0x53a44cc2ed12bd 0x6440ee489f8262) (w 0x11e425685f09143 0x1bfc22d40c7818e 0x145c21980c708b2 0xe145c440c7801a)) (q (w 0x1d3c2668ba8895b 0x10cc3c480c7095a 0x31c3788182818f 0x120421985ab0866) (w 0x1da4244847c818f 0x69c0a144ad82de 0x1d2c2568c188b57 0x214c20884210fba))))) (q (q (q (q (w 0xf6c43d83ff0e66 0x12d4208851087ff 0x1da237fc7dd0de3 0x1f7437fc6ff02e2) (w 0x21dc0158db890f7 0x1eac39748a788d2 0x12d42088d6f0fb6 0x1364252887b0fba)) (q (w 0x1cba252c3ff07b6 0x21ec2448b6106f2 0x1fac1ff83db09b2 0x303c29447ab894a) (w 0x684068834f029e 0x255c2238445011a 0x19a457e865904be 0x10a42128d7502fa))) (q (q (w 0x12943f587ab0fb6 0xf0425384a910f6 0x214c25a878909b2 0x154c1ff85f307b6) (w 0x145c3a3417d8fb2 0x5f4397855306b6 0x309a0bec3ff07b6 0x214c3c487cb0912)) (q (w 0x214c244847d07b6 0x6760ce866087ff 0x129625a84111795 0xffe3ee83ff0dfd) (w 0x1d2c13884210305 0x1f641ed841113fe 0x5f41ff87db000a 0x1f720bec7dd096a)))) (q (q (q (w 0x1f6c0be87eb1ade 0x5f625a841107fe 0xffe241843308ed 0x1da2252c4a50fb9) (w 0x5f43f384a517ce 0xd6c2f5861c894b 0x14ca253c48d1252 0x16743bc44a98b06)) (q (w 0x13cc27c81828a67 0x1f9c14b87328cb3 0x363214bc61b08d6 0x11fa37fc5dd0a26) (w 0xac5c24779884e 0x166c66788068f57 0x32f45468c4890a7 0x1f5420d8659095a))) (q (q (w 0x1ccc42987e5052e 0x12b630d846b0fce 0x2fcc1ad87cb0741 0x11f4399487b8902) (w 0x22e630d846b0fce 0x4bc06285ed019d 0x1b40048bc9098e 0x3161cc8079010a)) (q (w 0xe6622287ab088d 0x192c2eb83151121 0x1f9c14b8733142a 0x19ca3d5c61b08d6) (w 0x11ac3f387330752 0x14041cc48d78c36 0x32f41ea8c490bba 0xf542eb8af30c8a))))))) (q (q (q (q (q (q (w 0x6042224399951a 0x23e40bc84b5018a 0x103425687790e96 0x96c1f784f90806) (w 0x157c2a683c912ca 0x1f7c1bc8ccf0a2e 0x1f5431f86670732 0xa5c23087890fc2)) (q (w 0x1f94244876902e2 0x1ccc3ee84810fb2 0x31630d846b0fce 0x25940c0caa90305) (w 0x333c28b855f0b5e 0x11ac3f3873306f2 0x60439943d58c36 0x60630d846b0fce))) (q (q (w 0xd2a256c5ef08fd 0x70c05885250072 0xb740f181e103ce 0xe663486510582) (w 0x81c060809903a1 0x2c63078b33081e 0x243c25a85930fe5 0x96c01c8aa514d2)) (q (w 0x12b42f8843b0162 0xda40c084210c1e 0x6cc29c853d0bba 0x1d2c24087d90f12) (w 0x12243ee860f192e 0xf543ef87e5052e 0x1f9c39989650e06 0x3143f5861b08d6)))) (q (q (q (w 0xb74060890e8073 0x11fc2f7891b058e 0x259438184890f12 0x186c23587e70e66) (w 0x2c601c80c50fd6 0x9dc4bf857d0f75 0x12cc2e780cb04ca 0x14842f886ff0b06)) (q (w 0x11cc3e58537168e 0xda41b9837b0716 0x259438180390162 0xa5c24087d90f12) (w 0x1f7c30787330fca 0x1f9c06287eb07aa 0x63201cc61b08d6 0x17ac289853706d2))) (q (q (w 0xf543ef82970e66 0x11ac3f380c50fd6 0x64407040b18c36 0x160c39a85270d16) (w 0x24ec2e7833905be 0x15b41cb87bb04ee 0xf543ef80b10072 0x32f43f080c50fd6)) (q (w 0x12243b48171052e 0x1f7424087d90fca 0x186c23587e70e66 0x143c25b84ee8073) (w 0xc546ac85c51796 0x1d2c01b87030cc2 0x1f7c307859f192e 0x166c4298ccf0fd6))))) (q (q (q (q (w 0x1da40b88cbd0072 0x120424487dd0fb2 0x1ccc23087e10faa 0x11ac3f387e5052e) (w 0x1f2c23e40398c36 0x1d2c27d8963006e 0x183c01c8789192e 0x1ccc42987eb0fba)) (q (w 0x11ac3f387e5052e 0x22041d440b18c36 0x1f9c39984330ce6 0x30601c861b08d6) (w 0x1d2c26780370305 0xa5c3f2860f192e 0x11ac3f387331102 0x1d2a062c0390c36))) (q (q (w 0x1e444140cb806e 0x32c38187cb0746 0x109c21d8445069e 0x12d40be84cf018a) (w 0x1f6401c87330f12 0x3043078c970e96 0x186c23587e70fca 0x10e44e640c1852e)) (q (w 0x1ccc06087890f96 0x22e430d846b0fce 0x1f9c39980390e06 0x1d2c01b861b08d6) (w 0xa5c3f2860f192e 0x96c2a640c18fba 0x16f41bc85170abe 0x1eac3ef40c58b6e)))) (q (q (q (w 0x23343a58d4d0abe 0x11ac3f387330402 0x2c401c87e50c36 0x2852065c0c10fd6) (w 0xcbc2e985d70a0a 0x1f6429985370732 0xdcc1bc88d70fbe 0x11843f087d506d2)) (q (w 0x2c43f282970e66 0x11ac3f380c10fd6 0x184419f40e18c36 0x1d2c21084230306) (w 0x32c4668411094a 0x1f9414b87330402 0x199c3f380b10072 0x384060861b08d6))) (q (q (w 0xf5c62440cb8fba 0x143c2e684df09ca 0x1cca0bec7d51796 0x186c23587e70402) (w 0x1bcc1798ad28303 0x12d430086090c72 0x104c0c0850d0c8a 0x1da40b8817d082e)) (q (w 0x1f7433380e10196 0x1f9414b87e10faa 0x3043f580b10072 0x2dda01cc61b08d6) (w 0x1c7c52e40b180fa 0x32e0bc8a3c8183 0x38628b8561038d 0x2ec20bec2950585)))))) (q (q (q (q (q (w 0x18f20c0c43701de 0xdec23e865906aa 0x23c20c6c4330902 0x40417041c791e6) (w 0x636646818d03c7 0x28ac126860b1b09 0x2ca0f3c6030c92 0x18545a34201812e)) (q (w 0xb861b38aec852f 0x1fa2197c60f1859 0x5e4056433f8072 0xe6623a8660872f) (w 0x9421d4c25f0b79 0x16b2128c2e70456 0x16ea1eac9970bb6 0x37341f644738846))) (q (q (w 0xda46b482c688eb 0x12ce23c847d0bde 0x22e1b1808b07d9 0x112422383d30df9) (w 0x203401787ec86c7 0x14ce1be8a4a87a7 0xaf448783a90a95 0x16de14682f10566)) (q (w 0x72c513825f058d 0x101c17385b68b77 0xa3428b854d058e 0x10dc2f3820b0032) (w 0xaca2dbc0c90876 0xaf614682e7057a 0x149429183e30b31 0x21cc18382ad05cf)))) (q (q (q (w 0x179c105851705e2 0x152a156c43b086e 0x32415682bd0b6e 0xabc17342ad8a2e) (w 0x184c175867f10e6 0x82c15685f105da 0xada156c28d0a2e 0x6ac291823901da)) (q (w 0xa3428b81cb042a 0xea215ec2ad0032 0x32416385f10caa 0x152c2a68407051a) (w 0xada064c517057a 0xaf60d585230472 0x32415e85bb0429 0xa3428b8019055a))) (q (q (w 0xab628b85328193 0x2bda007c00f0f59 0x16643a385230a66 0x264c2f8843f0776) (w 0x2914064828d0a2e 0xf4299834685cf 0x145c0d582bd0a4a 0xf22175c0c9051a)) (q (w 0x145c1568349077e 0x34cc17582e70192 0x3c14685bb0a2e 0x149435f834685cf) (w 0x73c1a481af05db 0x32428b854b0a92 0x1cda1d4c2e7001e 0xbb40d783bf8012))))) (q (q (q (q (w 0xaf4228852485db 0x195448785f10356 0x15342dd82c71446 0xa3428b82ed039e) (w 0xea4173800f0192 0xb9e1c28a4a857b 0xadc29183070b31 0xd1c01e8af706ca)) (q (w 0x62c39b403d8a2e 0x85401e8525035e 0x153437b81cb05d6 0xaf417380c9051a) (w 0xf615e83790a2e 0x6bc00883650f2d 0xaf607f80408193 0xada01ec55f0079))) (q (q (w 0x16f2175c1ab061a 0x3192183c6190782 0x3fc1df430d8356 0x1c3b8434781da) (w 0x1c3e143658ede 0xb8c3e243858f82 0x73c28b86ca85c7 0x22f429043a9877e)) (q (w 0x1f9c00287da8b6f 0xdf41df45c58fb2 0x208400388308c17 0xf941ef84748c23) (w 0x1a5a1f2c3e907d6 0x145c45e85b717de 0x84430c43e98aba 0xa3416e42119446)))) (q (q (q (w 0x25121f5c2c7058a 0x9142e083fb0932 0x2ad419a86490c8e 0x180c5b183d70c36) (w 0x23721fdc2fd125e 0x123c0bb812313ea 0xd6c34645b79006 0x16dc1be8071091e)) (q (w 0x23fa2dbc7670f82 0xb140fb863d8526 0x19b416780871876 0x3c41c346498ace) (w 0x6c40bb8926870f 0x32c41ad8521046a 0x74c24785170abe 0x16fe08782d50b7e))) (q (q (w 0x16fc2db81c50c91 0x16de08782d50882 0x18a412183d10d31 0x2b6456d833b066e) (w 0xedc1dd84fe8b7f 0x21d41268a2a89ff 0x195609881648c93 0x159232cc61710b5)) (q (w 0x40c0f1456584be 0xe1e07e838683c7 0x1022336c48d0f7d 0x15cc345440989fa) (w 0xee246803a8cff 0x1e42345c1010f51 0x245c53e468d801e 0x4e06980128d97)))))))) (q (q (q (q (q (q (w 0x151a0adc00f02b5 0x2b9c0f34547956e 0x16fe55b85be83cf 0x1bde3e8855b10c5) (w 0x1b0a37fc5551099 0x3743f447039736 0x7a435547378efe 0x7a617e834f0886)) (q (w 0xefa221c6ff10c5 0x1fda37fc2951af6 0xbfc63746a18d42 0x1e46007890e8ef3) (w 0x147e099812f0a3d 0xd261a4834b08f5 0x11ee30284990c49 0xdd42d98b4f0741))) (q (q (w 0x10224cc563026a 0xf6417481570462 0xd7c29243d987b6 0x22da2d9c55f0ac7) (w 0x11ca302c5170abe 0x3bc6024473811e 0x1c01788188f2f 0x1eae33f85cc8f53)) (q (w 0x1f023d6c3f71059 0x14f23dfc7d1005e 0x1b023f9c247049a 0x2e1a3fbc4f502ee) (w 0x1f4436480387ce 0x214e16682b4905b 0x10fa42dc5571499 0x2f2430e800d0776)))) (q (q (q (w 0x1d7a30ec5690bd6 0x136c4f6416f82de 0x267c67f89ba90db 0x42402d8025097a) (w 0x45c08e8447020e 0x203442c8903069e 0x43c24a85530852 0x219c00284610882)) (q (w 0x12dc57244959082 0x21dc286804d07e2 0x21642348c870a1e 0x36c4208429101a) (w 0x1d6445a811a9107 0x137434e84291b32 0x36c06a888309c2 0x10a44068859092a))) (q (q (w 0x125642081711082 0x110c37b8cc70e4d 0x1a7624a8867000a 0x3a607c80e90e49) (w 0x219c00282ab0885 0x1bdc34e84950efe 0xd8a07cc867000a 0x21c45598add020e)) (q (w 0x1dfc155c1710852 0xf45f387e90e6e 0x125642080f90fa2 0xaae3f487370555) (w 0x1254426855710c5 0xaac420469d8fa2 0xd5c00e42ab8efe 0x1854099819c803b))))) (q (q (q (q (w 0x185427a865c833b 0x1c962b480f88def 0xa3416688b310d5 0x2f9c155472788d6) (w 0x18fc3328a090fa2 0x3e2155c72501f2 0x3e2155c2ab0e4e 0x17c0ed472797ce)) (q (w 0x24345c24759836e 0x111c1b184bd020e 0x1d642c080630892 0x1dfc39b817119d2) (w 0x10a442c884d0e4e 0x218c13b88410d3a 0x12543e882ab0532 0xb443928ac88557))) (q (q (w 0xaac07c8c890cca 0x13d41ef80bc81f3 0x32ec0568167016a 0x10e4279847e815b) (w 0x33cc07e8124817b 0xaae2478177021e 0x30ba1b1c17b0711 0x3e441983898912)) (q (w 0x43c67982ab1046 0x3a467982b48557 0x3a60bb810f0556 0x1f62155cb710731) (w 0xf344fd4399831a 0x3e42148171088a 0xf7e3ec87db08ce 0x5c43ea8ab31b15)))) (q (q (q (w 0x111c06d844507be 0xf7e3ed87d90852 0x119e08b84c90239 0x13741da8a790bf9) (w 0x192224acd9709c2 0x78c64644c989c6 0x32c453b854a8bfb 0xf7a2a5c55f0a2e)) (q (w 0x27ea1efc441097e 0x12fc1cc464982e2 0x1a760e482148733 0x1c9623b85eb03dd) (w 0x11aa393c3dd0a51 0x1da21ccc7dd0732 0x1f6426d87dd1b5e 0x34d23acc46b031a))) (q (q (w 0x2e7a441c37b0106 0x1d663ac810f1266 0x32d245ac88308f9 0x1d3a45bc7cb06be) (w 0xdec3ac8cf106be 0x1f2a45cc75908fa 0x22e43928789184e 0x22f6235861b0eb2)) (q (w 0x22f459a8a010e95 0x1c941bd8cf10e9e 0x1f74235861b0fca 0xe6645c87590732) (w 0xe623acc5eb08f1 0xf0426c43998ad2 0xec64748b9876e 0xcc49c403b8bb2)))))) (q (q (q (w 0x116a45ec5eb1792 0xeac02988bd03c6 0x74c01d84a50cda 0x11ac1cc83df0fb2) (w 0x1f620f1c5690fba 0x11ac1ef81e306b6 0x78e40e83990fba 0x24ca16dc4bf05b5)) (q (w 0x1d3a0f1c97503c6 0x25dc4738295006a 0x1fac19382d10a62 0x15bc0b8861b0172) (w 0x124c3b483df0f76 0x17cc44d87dd08d6 0xd60f184870fb6 0x12e40f387351ad9))) (q (w 0x21d42868c870636 0x5c457a84c915e6 0x1f8405cc4e30c06 0x43c05d87e90faa) (w 0xf1c7dd0fd6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,66527433515093),(3,16979255381),(4,80273342496881),(7,163),(8,119860593524869),(9,29139474259987),(10,67294743390343628106073905321132367893),(11,119860593524871),(13,119860593524883),(14,1044947826780545160),(16,17593863946245),(19,876630),(20,1315075283132653589),(23,139102516093015),(26,16711581748),(27,16980222097),(28,16980017204),(29,75264192551169896522088616),(30,1892533),(31,70125667490454022611173508),(35,175654130839355399),(37,131407076188334),(44,891808944829300871),(51,120960574496916),(53,6493974574008512905351),(55,14647097636781151133702),(59,76473081297118850762317849),(69,71334740884036637108084869),(72,2435235959247418310662),(73,548888),(74,1153061707239317694),(82,391835709247488007),(84,990909030104408212),(86,5172638428141446196029594300121212),(88,950348592085876873),(92,38388006936217796339056665),(93,1139537711398584407),(94,14698602694),(95,941314451776012329),(96,8191327264457946087569),(98,139654017507534),(99,1040449725718233140),(100,9335070434673412186245),(101,122057334734993),(107,50583239565331),(112,127008022798471),(114,954829648503300180),(116,138550613057660),(117,959350843269759072),(124,138546787311701),(125,7674566190327542120583),(133,4685945929314459148375),(136,69825095983126),(149,66527500755040),(150,8275537589216073184804686313168962),(154,9187550532977523703905),(156,122058341245070),(161,124259109511332),(163,7674638260566366494760),(164,1035911485299957784),(169,1035920281392980064),(172,8228184702363708260488),(173,1139547609687769257),(183,9297807599672186118169),(186,139653480300713),(190,12349390995),(191,53330340872217),(192,14765695123),(193,981897982156111924),(194,27381252195),(195,53330340814865),(196,9445872506202891190434),(197,968354193227153521),(198,118211795648564),(199,54168272163194087940543309825207550029),(204,1315075283132653572),(205,1315079681447600132),(206,9408875427566655619232),(209,468430990323638319),(216,810742502202318980),(220,116004181540884),(221,727940178934465571109608914953),(223,2515281263461055152098503842873376),(227,972861641279045684),(230,12147957908),(232,1035923583082487942),(239,14094074003),(241,9371986419920260202521),(242,1135034664614502596),(244,8559852246888528388117),(245,508963938873499696),(246,6936791021115222950025),(247,9298203972522475045060),(253,572019281995980887),(255,88255421988844984502124548),(256,7674638256168252833927),(257,1044953874766004359),(258,38387859393793700307288109),(260,88253798679875045894193156),(262,62126567923729),(263,77076990962235442539315332),(264,9372081034555299676359),(265,14905541237437054664757),(266,102266259734690),(273,1139511872942579848),(275,127006345150599),(281,69521425810964606207918214),(283,12819202210),(285,16913375373),(292,508963937866604583),(293,136903694680233),(295,628938224498873528224683458695),(296,105016045478050),(302,999917878961578119),(311,14942245541958624911366),(312,17114554581),(321,104465551450247),(325,999894786331918496),(327,8744644003431160627348),(331,9445881510103007060174),(333,815235105438089240),(334,981897982156013608),(341,631424985906125165845961572519),(342,15571148935),(344,8486258962214796730392),(346,12349513876),(350,7231938918596048126085),(362,1335320),(363,9150233644884560715838),(364,76775939693605443160678453),(365,563003285574426692),(368,990910129816895621),(369,756665217517879376),(370,563000534983155748),(371,1044962122311327879),(372,76170444013856571874508940),(373,1139510223473844372),(374,70126036425336046155350150),(375,563017031214342189),(376,75566202618122521378521275),(386,103915996954786),(387,9372081034555299414190),(388,139100905914530),(390,1017926228882399405),(398,1148544912465641617),(400,14905541226988136898592),(407,9445881522747390787746),(408,11946811527),(409,140204511453359),(414,623991905836189448848448749733),(415,12080611380),(419,12147925126),(420,7969961802832651796612),(421,950348591616016516),(422,4686036006805034360880),(424,990909028022788132),(425,178125984538628),(433,828746454008995975),(434,1139528367697231896),(439,1468220762757849094),(440,1468229558850871302),(449,65894242622850078675615876),(450,1139528367697362984),(451,959366236432547864),(452,968375085693083783),(454,92368641335345),(459,792713258540826760),(468,127006881759364),(473,109414159106183),(474,15053020595190753755202),(476,923326993851793540),(478,139103791898829),(479,9798992004),(481,53330475032593),(482,7896021699202881994838),(483,118759605084256),(484,9371990951566763475142),(489,558512880086581315),(490,563012079385419817),(492,5111684741020732039563209436364933),(498,1017926227808551053),(500,5050891985501732191076794517225604),(501,1116997172468170904),(506,508966138500735024),(508,28412966872728175315566596),(509,4686036000755170132021),(510,3318039),(511,1121518367436087494),(516,1148536116372553888),(522,15089733919008555704326),(524,4686017992406793510957),(527,932341890627543176),(536,51682885181459),(543,981902380739747986),(545,1135033558257049705),(561,463922444504342535),(562,69825968529475),(563,123615875086324776118198292),(566,8043708269820587851889),(569,112710680453255),(570,584376010969011970168549965992),(573,68725852823612),(586,1010196855158174857030407831584),(587,120960574963893),(588,628948804112657884645628084321),(589,4685968447862754230310),(590,17114489016),(591,52232909922324),(595,1135044009590882452),(596,117109331099757),(597,936832844864536709),(598,122060220711091),(599,29140346839060),(600,84122639843412),(601,67103352950430142594613351),(611,76473118397796776538341508),(612,572025878663061551),(630,12617949353),(631,311992929939422362203222278210),(639,139652943757517),(641,684608721716158485),(643,98531513050719486512644174),(645,103914922221588),(650,5704802357),(654,1121515067693007013),(655,113263389139078),(662,574471281581366882099606397061),(663,77380587570808037050081478),(664,828761299429081140),(665,127558852821127),(666,959381083128144008),(671,9408884439714182652111),(673,9408961004756541432034),(674,972895731307806868),(675,1783494178089844768),(677,8781690627704637227049),(680,8560262141533351903367),(689,127558516768901),(690,131406606483647),(696,468412297619251205),(699,1139547061006074044),(701,968375086297120921),(702,8560307160485383684229),(703,8191282214715092369552),(704,53327991832584),(709,69827176136751),(710,1639371844329504812),(711,1639378441399271468),(715,5132068671379934140420398895186082),(716,138554371571884),(725,124259109511301),(726,562979093835259945),(729,127008760955013),(731,15503892633),(732,6936754982421592703121),(733,127558852427951),(734,139654017433774),(735,309512818435974972918718758944),(738,9150548947440507879476),(744,238713322386694149),(748,1121517267790217412),(765,140754200232089),(766,118211795271732),(770,15503909030),(773,127006948868228),(774,9408965499558397722784),(776,1139547059529613432),(779,92367097765991),(780,1144052860663316666),(782,623997043328264011895606247592),(785,563012079989465129),(787,127006747730084),(789,140204713124013),(790,3837197513300155637798),(792,9335043388883439091857),(794,1010196854899879905402200621122),(798,105015374389413),(804,563003285440167961),(809,262471096758649569834780794900),(810,999903583431557262),(811,118207835963539),(812,126455112474729),(821,990909028627644563),(822,136903493550278),(823,1769950938648330244),(824,138549807710341),(825,14765711573),(826,932333093527847048),(827,1751958533056086060),(828,1823994134176776196),(829,1153060608666992819),(830,1842008532686258180),(831,4575283464424686731308),(832,1076480171736342663),(834,999917878962077875),(835,3318025),(836,3350793),(837,959356890315292805),(838,1153061707238965408),(839,7231862348606625349765),(840,3318037),(841,6789217068524472270909),(842,76170886807767536089759877),(843,136904701411492),(844,262470492037476332793191841836),(845,508967238012510225),(846,837764099899408519),(847,140204511576175),(848,628904371033766610350828535884),(850,3219749),(851,3252517),(852,1819512527668027438),(853,68726725247029),(854,3350821),(855,6788973838407178182750),(857,3252519),(858,1139531116745236676),(859,8121049129),(860,68723637919792),(861,1769972931565568044),(862,5922721114836959459402475278508036),(863,1044959372659425413),(864,122060489080992),(865,1819512527466643500),(866,1842030525603495980),(868,1044942874078519316),(869,70124708129151753072550024),(870,1416251146015577968656245512340924377781076034),(871,572019282331631663),(874,9298203972522273767557),(875,139096341872727),(876,66527500697641),(877,92367097765984),(878,50583239294995),(879,3252549),(880,122056529264703),(881,3318085),(882,34155991565593928158846984),(883,7674638247921714298889),(885,3252551),(886,67623992074276),(887,3318087),(888,121510061416480),(889,14942340130748496445506),(890,14295441555),(891,140754602909886),(892,127008022667411),(893,15053034108739421585474),(894,342311506039324676),(895,127005606879366),(896,572010484829118496),(897,1000293939638874545616090251308),(898,3318097),(899,8389484597),(900,2804215871770080878596),(901,4686035998007800537113),(902,1076486769678467232),(903,3318109),(904,1148517422460141730),(905,1153061707238989984),(907,810731502253547541),(908,3318111),(909,15089819494548301324294),(911,131406136795343),(912,756685010740740136),(913,121510330744965),(914,76170886924889718200516804),(915,1044950026273980580),(916,1143994578694602878),(918,3285357),(919,1035926878462746676),(921,1139528365549494324),(922,7315234848),(923,9297969744653746610197),(924,16711868569),(925,963850593599782998),(926,972894630655205523),(927,684627416702812184),(928,80273342496864),(930,279808000370424893023302664236),(931,1135034664614461636),(934,8560329696077518348423),(935,810728206269186100),(940,124809469690071),(945,129757943079011),(946,4649056922773817229351),(949,37480722203628425615786028),(950,37783101318059662709923844),(956,68722496839697),(961,68725181653069),(963,1116968032187777040),(965,9150242661430939549736),(966,463922444504809551),(967,14295441544),(968,17114325164),(969,1148557009912299708),(970,122609976647877),(971,120960776315027),(973,4612122914324513988628),(975,140754468642997),(976,986407079945846932),(977,140754468946125),(978,122106193763037304974647328),(979,136903493189780),(980,1139537157682937943),(981,2515298598550982951010975776882732),(982,69827377619015),(983,3837386660635610390535),(985,139102651064468),(986,563003285440143392),(987,126451958227040),(988,6641516997551970091060),(991,6198664521646495924264),(997,981902929958592674),(1003,2150098844208105591415721020260358),(1009,77380661420840224699170990),(1015,1117012568181407864),(1017,468430990793498671),(1019,140202430939289),(1021,553977392339886100),(1022,262472306053458114634320543810),(1023,554003234286264358),(1024,1148519071996018850),(1025,1121523315641000132),(1027,1035926878865449012),(1029,1116972980930379896),(1031,67102393535080832861208718),(1033,391830761445163027),(1046,118757994471557),(1053,572025877991931983),(1059,515039277629059442638784151688),(1065,16711590036),(1067,1148554259388268664),(1069,4685981960860659482665),(1071,563017030140862524),(1078,140754603163743),(1079,1139548160517644476),(1080,382835107532316694),(1081,12752191669),(1082,69827377741886),(1083,51682885672982),(1084,563003284902903825),(1085,76473118361778427094761634),(1086,69825297276990),(1087,382838957635182617),(1088,1148536666665402575),(1089,7969961823174690807953),(1090,981899629007347752),(1091,8560329672983143260247),(1092,4685981958661636603942),(1093,51682885394454),(1094,1139532216055480416),(1095,1130524467246309524),(1096,65289927214886079861416034),(1097,1121515067759722629),(1098,972894631594459269),(1099,1148557009912430812),(1100,9372081020809457844379),(1102,119307280253012),(1103,846779545021481100),(1104,743151116342337544),(1105,21104030009139818081447655068085469228),(1106,833265447134494760),(1107,232759024658543935502294384661),(1108,1148557009912398040),(1109,4464621033075656753200),(1110,119307280056406),(1111,968365188880334983),(1112,17114267814),(1113,17114267826),(1114,8191327264454925820049),(1115,4706078642839371661060481414660229),(1116,138553297895631),(1117,572017632124526614),(1119,140204511707358),(1120,833250051756556328),(1121,1153061709319864508),(1122,17114267829),(1123,122060287959175),(1124,140202229817479),(1125,118759605084296),(1126,62128917299217),(1127,2150158270771006118239079124811820),(1128,4649079464411789738028),(1129,118761551667348),(1130,7969952820925654245509),(1132,5132068656567198261872026636910624),(1133,96113661366432238636785710),(1135,968383332164452484),(1136,382845004546236437),(1140,32038674249289998237212676),(1141,4686026999605779816518),(1143,140202229817554),(1144,118757524668552),(1146,1139529467276443796),(1147,136903694426260),(1148,1153060607593136290),(1149,1044953874564694152),(1150,1841985443277717510),(1154,119307280253014),(1155,118761685926023),(1159,140200551743650),(1161,1148557009912398008),(1166,9335052421375286984858),(1167,309519165997544756919495245870),(1168,382843355748802580),(1170,1507491),(1172,118761551708308),(1173,140204444541135),(1175,69827377725500),(1178,972878685320454277),(1179,9371909869178868465806),(1180,127558517170340),(1181,62126433837088),(1182,113260906021007),(1183,382851601616109593),(1184,999900833310261390),(1185,1139529467276443853),(1186,2271904730338006202848682145497134),(1187,77078171576397250046582904),(1190,563009331076177940),(1192,524937356153620029499798626329),(1193,1153060608063275196),(1194,76171071437359852419358856),(1197,101167217803412),(1198,572010484829143110),(1201,16980336855),(1202,139103792021709),(1203,29140078297108),(1205,68726724927508),(1207,6494042131851214160008),(1208,137454121795771),(1209,31434322051474522389135381),(1210,16711876792),(1211,15235268792),(1212,7674638263316085088398),(1213,69827377856604),(1214,563000534983155732),(1217,508960090515693600),(1218,53330475188249),(1219,563003283896442905),(1220,120960574570649),(1221,68723033899040),(1222,563012079385387040),(1223,4612194978515151822873),(1224,468430992672546863),(1225,1148555905367113890),(1226,12752191539),(1227,68727664943149),(1230,508960090515308561),(1231,1787965337157812228),(1234,572010484829167686),(1236,68727664771125),(1237,129755728085129),(1238,277331515939624790701357154348),(1239,4169432557562009690129),(1240,103366442524836),(1241,120960776315013),(1247,563000536660877337),(1248,54407860551667615931891737),(1249,1783483730447679532),(1250,563009333223923732),(1251,14610298737421724516418),(1252,563000536661000252),(1253,77077581330112742876848290),(1254,140202498285778),(1256,70126184012817578937352326),(1257,563003285439946777),(1259,8707709976289488437393),(1260,53332622835737),(1261,9371909852130196578344),(1262,1139548159443697837),(1263,16711663797),(1264,1139538264241578148),(1265,76473745614133375316426920),(1266,77077581330115491655917730),(1267,16845881510),(1268,17114800309),(1269,563003286044188704),(1271,1148555359906652350),(1272,137454121820307),(1274,1745043),(1275,495453140528291910),(1278,136904768684185),(1280,62128917282833),(1281,508960090381033489),(1282,62126568210473),(1283,4058752127208035393543),(1285,391859901389250585),(1287,1067415241476603952),(1288,136904768684213),(1290,572024230469492830),(1291,4169459613796068098093),(1292,8117414164280642797713),(1293,631419546256333135840313393314),(1294,118761685827731),(1295,140754200355000),(1296,69521204589670401026965672),(1297,139654017376430),(1298,314473646016437503046470615084),(1299,130857454854319),(1300,9408965503957450866848),(1301,69827377872990),(1304,1126004373065261234),(1306,1035944471051493460),(1307,1044962122310688903),(1308,15839076485),(1309,3136216737647807332357),(1312,1153061709118161007),(1313,131403989008559),(1315,8560329700476370092167),(1316,12349390911),(1320,1148555358832025663),(1321,9664077865),(1323,139653480439977),(1325,684626311486185496),(1326,1071978770998018193),(1327,1134986279256465449),(1328,69827377872958),(1329,12683968544),(1330,138004548583588),(1331,9445872506202152796324),(1333,17114243225),(1334,16711876777),(1335,9335047913926496157736),(1337,1148555359369805984),(1338,1076490610653593648),(1340,123314603042287727034376258),(1341,138003206561990),(1344,1148557008368713906),(1345,968371786755506323),(1346,14429888659),(1347,3173137230899041058820),(1348,9445881522748464136354),(1349,53332421550148),(1350,572010485097603104),(1352,633902377326325248143867379760),(1354,990909030104211589),(1355,37480611392548597437677612),(1356,468430992672219143),(1358,7969930302377627287687),(1360,1117015317564457080),(1361,572025878663045173),(1363,936845490254913669),(1364,140202431144134),(1368,508960090381459488),(1369,391835709717291015),(1373,120960709206197),(1374,118761685901510),(1375,68725651243067),(1376,15503335559),(1377,4169432591651031081001),(1378,69827176046639),(1379,8560307184677793996933),(1381,103366241058964),(1383,127008492937429),(1384,14899929301),(1386,1040432680335081608),(1387,311992929976338370547801489474),(1389,8389361723),(1390,382828510462550021),(1392,1135029716073300092),(1395,8523702366),(1396,8523595835),(1397,436900846203306001),(1401,572024229395554336),(1402,69827377455136),(1403,108312969494662),(1404,436900847075975229),(1405,414377896640176147),(1406,9408974522153566978238),(1407,15503909077),(1409,990910129817288885),(1411,69826370846779),(1412,1121500772364001442),(1413,1139515171947372722),(1414,1819512527466668073),(1415,69822142816288),(1416,981902380337037398),(1417,4649056922773817245740),(1418,1148548762098712766),(1419,50583642480708),(1420,7859209291242790887558),(1421,1139547059999326328),(1425,122408425186410819356295234),(1426,119688342092277903713206338),(1427,1004420928631717972),(1428,1148557009912430780),(1429,121502545199136),(1430,436899746557460497),(1431,8560329703775375245478),(1432,119860593524848),(1433,9408965508355497230498),(1436,68722698330144),(1438,118761685926095),(1439,1044953874766020741),(1441,2576145827664243249198766473297964),(1442,1139548160517701805),(1443,9445881521098660233422),(1444,8117526762517664243845),(1447,139654017458350),(1449,84122639843424),(1451,200665972908036),(1454,2535563671855448907461402672087084),(1455,130300517253180),(1457,68727664902197),(1458,1153058408234418329),(1459,4169432591649823129647),(1460,572025879736934494),(1461,33853944816841031409844268),(1462,127008090284179),(1465,972895730301075622),(1466,4169450606599229276177),(1468,124255820685381),(1470,118761685311583),(1471,1044942874816946247),(1472,139102448910423),(1473,15503605935),(1474,3911115110478942609412),(1475,136905037242564),(1477,815243901531111464),(1479,136903963353236),(1480,7859128219301800099880),(1481,136904701427847),(1482,55616934111874615582466084),(1484,38387564205351728073662512),(1485,572024230469156911),(1486,136904768676024),(1487,16711868600),(1488,12349513901),(1489,563003285842878496),(1490,139653480333481),(1491,137454457340082),(1493,68725986992195),(1494,17181909208),(1495,62126433706001),(1496,120960574963860),(1497,98967322140813),(1498,1148545463832297679),(1499,15503532167),(1500,69825498636355),(1502,140202162692249),(1503,968361891083747464),(1504,130857454854359),(1505,9408843893572164190248),(1508,8560239617486827618436),(1509,53332488618009),(1510,8560329700476840345736),(1512,8560253137630484283478),(1513,129757943079076),(1515,10773137257317103992836),(1517,136904097587413),(1521,7969952822025636069509),(1522,76473265944723366846775390),(1523,2039961),(1524,140754200355032),(1525,999917878962151559),(1526,139654017573038),(1530,508960090515251217),(1531,139102651064473),(1532,118761685901447),(1533,4686017992406793510960),(1534,9482775003198496850098),(1535,572025879736934462),(1536,2515281263158676100723159224303636),(1539,118761551200403),(1540,14905478176593488027680),(1541,69826371084375),(1543,138554371571901),(1544,508967238012370985),(1546,8523538499),(1547,68723033915428),(1549,8228220748206714683528),(1553,14698610903),(1555,122060489294039),(1556,62128917037073),(1557,508966138500882449),(1561,981901280825409620),(1562,17114218662),(1563,53330340872209),(1566,972895729361166471),(1567,11878776892),(1568,31434026881047496004640776),(1569,1139548160517439581),(1571,138001058357342),(1573,9335169515514951745656),(1575,68727664771117),(1576,887308094182588581),(1577,88859885128367218314510342),(1578,15503769769),(1579,1153060608398819533),(1580,981897982155882520),(1582,1139548159443583138),(1583,1153058406153371744),(1585,828750302635262097),(1588,16040902799),(1589,138551150149807),(1591,32988368936977),(1592,140203303690415),(1593,136903694426133),(1594,2576128491667288936085707345477676),(1595,129757941899301),(1596,14905541230839514701856),(1597,572010485164728345),(1599,1022438075987951764),(1600,436871705521192977),(1602,950360688592978068),(1603,53332622811168),(1604,17181909161),(1605,828696970079412244),(1606,14430150804),(1608,999912929481719953),(1610,9445881522748531531966),(1611,9335178463333262827537),(1612,1153058408234393753),(1615,1004372544080191591),(1616,4686036006804967399511),(1617,572025879535558743),(1618,101165338624136),(1619,563003285574426644),(1623,14295908505),(1624,15503892644),(1625,8744801644812892143752),(1628,131404391710895),(1630,508960089911697440),(1633,1116976830227726456),(1634,12839492372788973043793),(1639,15973802199),(1642,15973802153),(1643,1139548159443484719),(1645,15503892517),(1646,19948751844240868136501252),(1647,163426221028544491710826299398),(1648,32038674249289998237229062),(1649,468400752277233669),(1651,572010485164728352),(1653,1139547610493542569),(1654,119860593524832),(1655,1139532215585275928),(1656,122060287959187),(1659,12148138137),(1660,4686022496006420889679),(1661,75564874335436931207626914),(1663,119687567288493311217205314),(1664,1121515615501484056),(1666,101165808427141),(1671,563003285440184340),(1673,4612235519711716900941),(1674,572025878663061566),(1675,1135006623040782460),(1676,16980025497),(1677,140754200354985),(1678,4685981958661636489264),(1679,122060220809369),(1680,14905541230839514783793),(1681,1116976830026424440),(1682,120960574963733),(1683,68726724984891),(1684,4169459613798484017169),(1685,68723436593188),(1686,8707908162161353261224),(1687,8389492795),(1688,549493036447842323),(1689,127558516908165),(1692,68726724976693),(1694,161083554308100),(1696,756688308402987032),(1699,90713736257556),(1701,1842030525804879918),(1703,1044949476047913093),(1705,32989308690452),(1706,3837161484502867968005),(1708,53330475089945),(1709,97318457409577),(1711,68726725238869),(1712,140754200355029),(1717,508960088367898649),(1718,69827377856572),(1719,572010485164728400),(1722,810740300024455220),(1723,572024229798355023),(1724,68725584339012),(1725,15503532165),(1728,127558852419759),(1729,8523726907),(1731,68726725271643),(1732,1121522761791119462),(1736,490945691066671136),(1737,9408974522153567109310),(1738,16980304085),(1740,15089828501747556081668),(1741,29140078370836),(1744,4021858607171692167176),(1745,12752167081),(1746,2150158270771006118243477641109550),(1747,1819524075560099884),(1748,1010193228122421062065237540896),(1749,4169459613797343174701),(1751,563003286044188697),(1752,314468810091802611547632033836),(1757,572019281391763503),(1758,62870489056614781230874760),(1763,22541666254865)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2610774 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x95414a857d0e9d 0x5d42b080e1174a 0x1f6c0e2851719aa 0x1b9c3a540e183c6) (w 0x31444d781d90452 0x5d63dd81911766 0x85c16f826916b9 0x16646b686210b9e)) (q (w 0x186c1f783b70b06 0x5d429141d98c06 0x1f9c6ba87e50e8e 0x186c53081d9006a) (w 0x1f943dd87d50fc2 0x1f9c0c687d91aea 0x103419f83b7006a 0x72c2a085bd169e))) (q (q (w 0x3842cd85170366 0x18143f581e30fb6 0x1f6c66781e30fb6 0x2be443a40e183c6) (w 0x2c8c6d3870282eb 0x1f843f2858502ea 0x313c56d885f0faa 0x180c3ec84bf12f6)) (q (w 0x16dc19f87dd0fd6 0x26aa070c0e10ed2 0x6840f88ad5045e 0x71462a856113ca) (w 0x38414a8c3482eb 0x8bc51c41d9838a 0x1d3c0cf807f03e6 0x159c0e281d9176e)))) (q (q (q (w 0x159c4e582c6833f 0x1e240cf890f038a 0x264c4b8419f81c2 0x35d43f341d9842a) (w 0x14820f1c19f006a 0x157c1ad854b14ea 0x78c2e287e504ee 0x145c01a819f0f76)) (q (w 0x7405e8182833f 0x1da4501874b00f2 0x1f740708517176a 0x7ba00ec3790abe) (w 0x157c28b83790912 0xd7c3ee84bf003a 0x1f6401c87e90fca 0x78e3078668803b))) (q (q (w 0x760cf80c70039 0xea2063c12f0cad 0x13ec1bc847f0876 0x760cf801d01c2) (w 0x252070c4891169 0x67e19384fb0cd2 0x344c6d38b230fb9 0x2da43018bff132e)) (q (w 0x186c0cf87eb100e 0x1f9439785c5067e 0x1f7c3ea87e10882 0x79e01a87e7003a) (w 0x1f6c3ee88071945 0x1f640c687330fd2 0x1ee218dc0350fce 0x1f6424781c7105a))))) (q (q (q (q (w 0x1da40e3c9f502ee 0x1f6c3f087d50172 0x1f640c687330fd2 0x2e601a87e703ce) (w 0x6360f3801d0635 0x79c0e3c1c70fb1 0x13ec568431b8ed2 0x197c0bc870c867f)) (q (w 0xd420d86690e96 0x2f2c1ccc7e50fba 0x1fac193801d0072 0x349423343a98fba) (w 0xcfc3ed81710faa 0x1f640c687eb0636 0x12a42e643df83ce 0x279c2cd853103c2))) (q (q (w 0x19a432e865f0bd2 0xed41ef87bb0fca 0xea425a84c10a02 0xe43f487d50fc2) (w 0x13742708327006a 0x1fac18d833f0fb6 0x1f740f387d9031a 0xea42aa87e48753)) (q (w 0xd43f3801d0fbe 0xea41cc850e8753 0xc6c193803902e2 0x6343f5801d0fba) (w 0x5e4239874e8733 0x106c33e874b003e 0x60c4fa87e5092a 0x13d421884630a1e)))) (q (q (q (w 0x1f841cc84db09fa 0xe43f481710faa 0xc6c19f87db0fbe 0x6343f5801d0fba) (w 0x144200ec1e70fb2 0x91429e40398b7e 0x60e3f983390482 0x17ac0e185ab0e9d)) (q (w 0x79c3ec801d086e 0x2e461a87ea831b 0x6343ee801d0bde 0x2e416e8530831b) (w 0x79c00e85ef038e 0x7601a87dd031a 0x130428483d10c41 0x2e62f482aa806b))) (q (q (w 0xa5a015c02b06a5 0x15c1d3418d8782 0x79e0818c8c838f 0x71415f817514ad) (w 0xa5e01e801c82eb 0x208a155c8eb1429 0x3e218dc83301f2 0x3741ccc007194e)) (q (w 0x40407783be8753 0x11ae080889487bf 0x2e02247c0dd0f35 0xbe455f44a5805e) (w 0x142602186fc8953 0x20b40918071077d 0x14f62788c268a63 0xf6e1ed83dd0a5d)))))) (q (q (q (q (q (w 0x722a0cc8d105d 0x1e434741e783ce 0x1be421d8a208a97 0x15ec49a83bf052a) (w 0x121c4c4890712 0xa2469845678cb2 0x15f611082a68af7 0x1dfa2d5c3011ada)) (q (w 0x1f2c23f40e981d2 0x16fe3d488288b6f 0x228a2e2c6d7104d 0xd842cc46578982) (w 0x157428b86970a46 0x2d7c69646e78362 0x2ca37cc01d05fa 0xbd443f40b382f2))) (q (q (w 0x2c3c35483208dfb 0x1c0e243831a8643 0x1dba386c48716d9 0x27c440a472f97ce) (w 0x1574156473399e2 0x1b541b38802855b 0x1d2e2ae8517158e 0x20541bc835f0e49)) (q (w 0x1ccc15683bf0e96 0x145c09a864d0c9e 0x274c5f486650aba 0x762392c03d003a) (w 0x16cc30e8b87046a 0x3c28b874b06be 0x2fa43328c7114da 0x1c94230803d0aba)))) (q (q (q (w 0x1cce49d881e8e4b 0x274c17e81710f82 0x337a3a7c03d003a 0x2e4a3b4c2a301a6) (w 0x1d3c4f883bf0c16 0x4d43268a6d0e4a 0x2fa4332855d0a2e 0x27c43a583be8c17)) (q (w 0xd7c0f747258a2e 0x33c40c581ef86f2 0x218c15687250636 0x4d4326864f0c16) (w 0x2fa4332855d0a2e 0x7be28b81ee8317 0x7620f4c1e91391 0x16cc0f7861d035a))) (q (q (w 0x3c01e851706be 0x7be2ae8c7114da 0x10f430e835718b1 0xefc14a8cf117fa) (w 0x193c01e872503de 0x24ac28b81350c9a 0x27f40c58be90cca 0x145c2998a6d0aba)) (q (w 0xfa400d418b8aba 0x27c418386151256 0x1b9c10582070a2e 0x10f45d341ef807a) (w 0x2c240d842ad8c2a 0x2e1c34b8595121e 0x24ac156801b06ae 0x34b2156c295007a))))) (q (q (q (q (w 0x10344a043e98b32 0xe2c2de854d0816 0x4d4066861d0b76 0x123414a855d0a2e) (w 0x199468d8a1f0316 0xedc1f440cd807a 0x1864108820b0792 0x4d401e80cd0be2)) (q (w 0x346c14a855d0a2e 0xe2c3a340cd8cca 0x3341e083bb0792 0x145c29983bf055a) (w 0x121c0c5800f0aba 0x17d432e40cd8316 0x243c2f784710582 0x145c63881d91326))) (q (q (w 0x274c40f42118aba 0x5c44c543c190c6 0xf061e0877a887b 0x1dba238c4bf0df1) (w 0xc6c0d6847112a2 0x35ec24385b30782 0x62c0668493091a 0xf400e855d0a2e)) (q (w 0x62e2438bcc819b 0x10946c08261072d 0xeac1d38a230932 0x3344b281351152) (w 0x1d4a130c55d0a2e 0x36f406e8dc702f2 0x3746e38753071e 0xbcc178438f902a)))) (q (q (q (w 0x16f419d8613063e 0xe940e58421042a 0x371c3a9838f0a9a 0x9dc0b880dd04c2) (w 0x62c1c28365102a 0x16cc5d981ad0066 0x2ec007813506be 0x7428b80cd0aba)) (q (w 0x371c3a94261807a 0x27845d982290166 0x102c2068139042a 0x3745c185bd169e) (w 0x145c1c28365102a 0xf400e80bb001e 0xefc156870d052a 0x334007813504c2))) (q (q (w 0x33ac28b855d0a66 0xa2a059c0cd0aba 0x8c4594413982d6 0x22a410889e10b26) (w 0x846007855d0a2e 0x844243871f0189 0xf405d80b3105e 0x3342ae8517026a)) (q (w 0x29b44f140b397ce 0x145c01e80b3091a 0x2e9a059c0cd0aba 0xb9c57b82950876) (w 0x1992066c55d0a2e 0x12346b087250c9a 0x4d62ae85170a66 0x62a108c4f50d81))))))) (q (q (q (q (q (q (w 0x1a5c11a81b10066 0x62e2ae803d170e 0x288a118c55d1781 0x3341038a7b0c9a) (w 0x157428b85231a5a 0x33b2066cbe9007a 0x1c7c06683e31846 0x2cc0c58231090e)) (q (w 0x209c05d8664819b 0x15744fe8be90317 0x4d440b4231807a 0x22a43b988271416) (w 0x742ae89fd0462 0x32cc3a34135807a 0x6c4019855d0a2e 0x1a5c01e8b87046a))) (q (q (w 0x98605d88268463 0xd3c09a85430315 0x27f45f482610462 0x4d601e855d0a2e) (w 0x8d427f81391319 0xe2c5c386970e8e 0x4d400787c5107a 0x1524513803d003a)) (q (w 0x1d5209cc5170aba 0x5ac0b683931b7a 0xfa411d83dd1316 0x145c51182071a5a) (w 0x1f1413b801d0aba 0x17c20c5c841107a 0x282c1838817089a 0x1d1c1f4834f0416)))) (q (q (q (w 0xf240e582bb076e 0x199462f818b0a9a 0x145c29581390ee6 0x7442081350aba) (w 0x7bc1df4139807a 0x282c40b83610daa 0x742ae8517069e 0xcf434b418b807a)) (q (w 0x157428b8b930316 0x123421f418b807a 0x6c41dd81d9001a 0x2e1c34b8747046a) (w 0x31c4007803d0a2e 0x1dcc0c5838b0aba 0x145c09c8543026a 0x209c05980cd0aba))) (q (q (w 0x4d424980b3019a 0x982006c0b3019a 0xf4066800d17ce 0x14cc37f400d8166) (w 0x34168800f02ea 0x22006c5170aba 0x31e201ecb490cd6 0x1e5c00440b39646)) (q (w 0xbfc36240099366 0x4d618282b2819b 0x125209cc67d0929 0x34409a417588ce) (w 0x62e1828156826b 0x72e26784d71865 0xada0ecc7830d31 0x115a0f7c29101e2))))) (q (q (q (q (w 0x30da105c4330906 0x7a44be423184f6 0x2d0a0f4c4bf05fa 0x10d43d0423b85f6) (w 0xab61ba831c84c3 0xcba15dca37148d 0xca40b242e78cc6 0xc142dc41658136)) (q (w 0x3b409781650e22 0x53c046871081db 0x5c23642f182ca 0x28dc1d343079662) (w 0x441c1431d86fa 0x17bc228828e8023 0x6e00d8306851f 0x42183c6090ff9))) (q (q (w 0x168c48f4011802e 0xc7e24387c2802f 0xcbe24684871029 0x6a19ec48d0e05) (w 0x6a1bac4cf09ae 0x20521c1c4cb09a2 0xf3c3a2438f93a6 0x3021cbc5cf0baa)) (q (w 0x26ca060c7cb09f2 0x2f6c4ed43b789aa 0x123c28687c109b6 0xf3e202866c8793) (w 0x2f6a1f4c4d30415 0x13ec3e9440d8f2a 0x113607b88d2887f 0xa72228c4970039)))) (q (q (q (w 0x13f45e1446d89ee 0x120e27e860c88e3 0x116a247c4fd1921 0x122455e44978bce) (w 0x120423e449986e6 0x13fe20585648997 0x150e4b180370539 0x15263e080050f85)) (q (w 0x194a170c72305c1 0x262c14b455d81ba 0x2a22b2c1710b96 0x1c845c883e7086e) (w 0x34cc3a3874d0a42 0x16562af851706b6 0x16e617e86ed16c5 0x64400e85bb8b06))) (q (q (w 0xd6c65885950a42 0x143e0855f0a2e 0x186c20d87490aca 0x159600687cf0822) (w 0x10cc5f18a1d0e41 0xc460d829c8b2b 0x287448387210b2a 0x120421984770a8a)) (q (w 0xc422a8c8c8063 0x120421984770946 0x72018c3730ce6 0x19243e044558206) (w 0x6a46de44778fa2 0x1c841ac80790082 0x2a145c58179011e 0x104420d87491192)))))) (q (q (q (q (q (w 0x1f3424387d308ee 0x1f043e884bf1382 0x18fc3328bac86b3 0x25f21acc48706b2) (w 0x326400e82fd18e6 0x1f4425f863f0cca 0x1c840bb893488ef 0x151412e88ca8a8b)) (q (w 0x976477843b09f6 0x25f40bb80d10a61 0x10ec12e88c105fa 0x17cc23b87d311de) (w 0x1f4424387c1097e 0xfa212ec3590ece 0x234a12ec25d06aa 0xd6622a8355891a))) (q (q (w 0x1843a48885028d 0x3ea1f4c7bd133e 0x29c3a4808f02f2 0xfa467f850f0822) (w 0xf2c3e487bd04ca 0x16c08380430776 0x47417e81710676 0x4040778721022e)) (q (w 0x29e0b8835501a2 0x29c3b384910899 0x9743e883590f86 0xb4c11988b0814f) (w 0x25f40bb806f0086 0x12fc00687bd05fa 0x43c68088f680df 0x1d9c42989c08467)))) (q (q (q (w 0x1f441aac4bf0466 0x1f0a1acc0a70f82 0x3d400e43bb8732 0x113617e897c87d3) (w 0xeea07ac0f5003a 0x29c3e0835901a2 0x12fc07a40a784ba 0x1f0207ac0d10fa2)) (q (w 0xa7207ac0f501ee 0x2e2a12ecb3d09e6 0xa7427c847d0702 0x1f444e9801d1846) (w 0xd6607a8767014e 0x29c219825d17b5 0x7212ec3590f82 0x9c43e0435993be))) (q (q (w 0x59a1c0c0d10776 0xc9c23bc1690276 0x40407787210142 0x1f041c0829d09fa) (w 0x328a050c0d10776 0xc5c4b383818cae 0x1f4c22a898719ce 0x1f0c1dd87c10142)) (q (w 0x34400687c70f7a 0xc7c12e40a182e2 0x3d43b380a108c2 0x2af2050c0a70fa2) (w 0x1e14611829d0f96 0x9762c2862881eb 0x1246053848701e9 0x722a2c4f90539))))) (q (q (q (q (w 0x10041e742918522 0xf3e05384a3053a 0x116422f851d1909 0x128e246801d059a) (w 0xed46cc80d912cd 0xc6425c84c10d32 0x1f4c1e48987062e 0xbf43e487bd09fa)) (q (w 0x1c821e4c17107de 0xed433e80431366 0x143406980d90982 0x5c41e48ba3022e) (w 0xfbc26d87c90f7a 0x259c46782a28793 0x147619b833b0486 0x14322cac7851311))) (q (q (w 0x16543b345bd8972 0x1f0c22c84370792 0x123422c8435053a 0x29c3e883cf0946) (w 0x1f021e4c4910142 0x2843e883c906aa 0x12d40508b8e86ab 0xf263e884bf0f82)) (q (w 0x20c3b384930245 0x1d9c0b9874902d6 0x19821e7c0a102e2 0xc8c52189db0c2a) (w 0xb3414681350a1a 0x1d9c3c283bb1382 0x4d413087c0826b 0x4d43e042618466)))) (q (q (q (w 0xa741198261091a 0x276c4f489c0826b 0x492119c7670a1a 0x43c2f988a51a02) (w 0x16f44e3426182ee 0xbf412e806f19fe 0x1ef43e68261003a 0x1432037c3ef0f92)) (q (w 0x1f0c119806f13b6 0xd541e483cf026a 0x1f4405380a10922 0x1bc25387c080df) (w 0x62a037c0a1014e 0x25c39040a18206 0x8ac11c89790116 0x18c409781310626))) (q (q (w 0x23c3c2815102ae 0x29e19386f68117 0x40e2d28ac50ba5 0x206a098cb990671) (w 0x1aba09ac859005e 0x864376418b8aaa 0xbec39a833b16c6 0x8ce01b801a8433)) (q (w 0x7ce0f982af03ed 0x7211cc30b0039 0x21cc00e41a98352 0xace159801c84c3) (w 0x72166c2cd0039 0xadc00e40fd81fa 0xae615c801c856f 0x7207fc0ff0039)))))))) (q (q (q (q (q (q (q (w 0x41400e40f181e2 0xabe157801c820b 0x720f6c1ed0039 0xb2c00e42c98592) (w 0xa36146801c8597 0x72154c2a90039 0x6ac00e41a5834a 0x6be0d7801c8357)) (q (w 0x6c216ec29905b9 0xc3c00e41b18532 0xc3e4d8801c8617 0x72189c2991381) (w 0xc1400e42b5856a 0xd56535801c860b 0x721ddca850039 0x2b2c00e43c99606))) (q (q (w 0x1246462801c879f 0x72251cabb0039 0x2e8400e45959716 0x172e14c8c6a8b7b) (w 0x722f8c2991791 0x1e7c00e45f592b6 0x183658c801c8c17 0x72309ccf70039)) (q (w 0x346400e46159b46 0x187668b801c8c33 0x72314c2990e2d 0x1c4400e429b8536) (w 0x13b6276801c8c9b 0x72263c299098d 0xa6403b466b9a66 0x88e111801c80ef)))) (q (q (q (w 0x2ea336c6930039 0xa6417440bb8532 0x1a4e39e801c85d3 0x7234bc2990e6d) (w 0xbb400e42bd857a 0xf9614c83e485db 0x72186c30d0039 0xa6423a40c98192)) (q (w 0xbae175801c88eb 0x721ecc29907b1 0xd1c00e4387870e 0xee14c803a868f) (w 0x72360cc850039 0x3a400e46d59422 0xf161e2801c81d3 0x720e6c1cd0039))) (q (q (w 0x2a5400e41ef83de 0xfe14c803e8dcf 0x72076c0ed0039 0xa3c00e42f185e2) (w 0x286050801c851f 0x72045c2990115 0x24fc224401d83e6 0x20620f9c0250046)) (q (w 0x16ca14cc821001a 0x145c2af84c70a2e 0x15c43b644c78c4e 0x37c51d82a68ae3) (w 0x16ce0c982a681bf 0x189e26684d30035 0x3692376c9af0ea5 0x173c6c382df158a))))) (q (q (q (q (w 0x28ac5308d6d19f2 0x197a37bc6031a26 0x20a20f1c66103c6 0x202a37cc299000e) (w 0x193237fc06d11aa 0x24a2381c3051432 0x14c30682ed0bd6 0x14e34983a10756)) (q (w 0x11f2066c2f70199 0x59418243a189f6 0x1204440416585e2 0xb2c13042f18866) (w 0x1a4e09783be8c1b 0x333a07cc00701f1 0x64c6d040c5818a 0x1c460388bbe8e1b))) (q (q (w 0xee607980e70771 0x1c5e17e84d51065 0x14a4317897d1065 0x1c5c25a835b0ad2) (w 0x17dc0688d47102a 0xd6c01d8717065e 0x274201dc8150ad2 0xfc3d3800b0066)) (q (w 0x15a4197800d0076 0x163201dc81506b6 0x18945b1803f87ae 0x2bcc34c458d85fa) (w 0x15b40d285288bef 0x1c7e5f388308c5f 0x3292392c56903d1 0x6bc148873b00e2)))) (q (q (q (w 0xbcc1f482b90566 0x6941f485f48573 0xae449d882e8e6f 0xd8a39dc7370f86) (w 0x5ac631436387d2 0x1cf41b183c48e7b 0x22b409243638e76 0xd8c3a9818707d2)) (q (w 0x1f0c15c873b02d6 0xfc69c42b98e6e 0x2c43c7403f83fa 0x2d9a058c6f5001e) (w 0x108454e41fd84d2 0x2c60588cae84d3 0x196a1b1c0d10b55 0x5bc3bf43c5921e))) (q (q (w 0x52e0a58bb082df 0x4621b84350021 0x16ae1d28051058d 0x2c521bec37d0749) (w 0xecc2d5465b89fa 0x1df40b8883e8b57 0x3bc60346f58162 0x1cee03682688e6f)) (q (w 0xefa39ec59d1175 0xb74161474593ea 0x1e1a3a5c07300a2 0x1354433898d1406) (w 0x202a3a6c77d096a 0x60463f81010e96 0x2c41ad883f0e9a 0x1d362f686f510c2)))))) (q (q (q (q (q (w 0x1f3c37f81870eb9 0xbf41ce856d072a 0x135441f88670e8e 0x1cdc3a6835b09a6) (w 0x242f7874a8e9f 0x21841ad874f08ae 0x13543a340098162 0x74c3c5818109a6)) (q (w 0x148401982350362 0x1d34004839f1272 0x303c0f6400986b6 0xf3a0f6c35b0c5e) (w 0x14a23a5c519181e 0x9dc2ab874b1142 0x145c42581ed0f9e 0x134c26a87470e97))) (q (q (w 0x21841ad81810522 0xe7c004845500b6 0x1d1c2f6874a8523 0x21841ad84d309aa) (w 0xe7c004845500b6 0x212c2ab89ae8e97 0x6443c5854d0eba 0x24e4335806d00a2)) (q (w 0xa443a58c7f05da 0xd6c007839f0726 0x1154058877d10c2 0x290443440518012) (w 0x30a468e85d3062a 0x1bfc13b875d0836 0xe741ca87cf1096 0x19a40f685530abe)))) (q (q (q (w 0x17bc2f5883f0e8e 0x24a424b88d309aa 0x1154028873708be 0x26430835b0012) (w 0x1f3a028c1e71061 0xacc0d282f31276 0x1bd42f7844f0d82 0x117a0f6c45110c2)) (q (w 0x7b61ad81ed08aa 0x1bd41468a630565 0xa4622a886104ee 0x18bc11183e712a9) (w 0x7b414887cf0ada 0x202a0f6c00906b6 0x740828453038e 0x303c11782b703de))) (q (q (w 0x202a00ec3e70b32 0x7bc08284530aa2 0x71e3198c4b056e 0x18bc0a185ed003a) (w 0x241ad856d034a 0x88e22a82b6803b 0xd6c0e38291981e 0x16620e3c3e70012)) (q (w 0xf9c0e381ab09aa 0x17b41548938838f 0x101c59986668553 0x1bc441f42ed880a) (w 0x189c1bb8744872b 0x14a40d78395074a 0x1bd41ad82a9038e 0x202a0e3c1ed0012))))) (q (q (q (q (w 0xbb420742a984d2 0x19342da80a30cbe 0x20fc59584db121e 0x136c051840e85db) (w 0x264c1c885b50a1a 0x339c43482ed092e 0xe52051c4b5107e 0x28c31342ed8dea)) (q (w 0x1bd41ad800f05da 0xabc64688310356 0xaa2051c1c703da 0xadc0f7810508a6) (w 0x1d7414886331896 0x12d443083e71402 0x8e42da83c4838f 0x115431383cf060a))) (q (q (w 0x12d43348ce710d2 0x298c1e741ed907e 0x28c3e7886104ee 0x1d720f7c6f5003a) (w 0x114c640880b04d2 0x7bc068810501e2 0x71c53281ed1896 0x1bd41ad800f051a)) (q (w 0x28c00e87cf0012 0x14441f80b10efa 0xb1c518869c803b 0x6bc0d5880b046e) (w 0x17bc21b85e7056e 0x3c00e84551762 0x28e179893a80a3 0x1f3c43086f500a2)))) (q (q (q (w 0x1440d2814280a3 0x741ad845518fe 0x19a4436850c803b 0xd6c2b687470bca) (w 0x267a028c6f5107e 0x119c06c80d31566 0xfbc26e8cff076a 0x1434404885504ba)) (q (w 0xbc441880510f9e 0x2c43be862709a6 0x219c41f88610dea 0x1052028c4b5003a) (w 0x142078c4671566 0x14600e886705fa 0x339c4188aa115a1 0x12d441f86f509a6))) (q (q (w 0x1252028c05110d2 0x1bd442a880901e2 0x19cc418886110ce 0x1f3c3be883f00a2) (w 0x11a2082c01d0162 0x13842cf836b13ee 0x743648866838f 0x31fc06881050ada)) (q (w 0x6440a1805106b6 0x19c440541ed820a 0xbf415380d10302 0x4140288867003a) (w 0x34844c541ef83da 0x3644348679066e 0xbf41a882a7186a 0x20240f780430386))))))) (q (q (q (q (q (q (w 0x4c082886110aa 0x219c0f680b10efa 0x14637a801d00a2 0x41623180210271) (w 0x18e209cc66711f1 0x24dc4f380110296 0x16404f832306ee 0x3c3338c5711f2)) (q (w 0x15b402884d50012 0x25944a340118386 0x183c61a8c5d0bda 0x118400781c30022) (w 0x202c2b6805109aa 0x7c02884d50302 0x1f3c031811c8023 0x7406c86f50022))) (q (q (w 0x2ec2008c0b10efa 0x11dc02ccc350bde 0xc9c62e8c690392 0x202c307800f117e) (w 0x27e02884d50302 0x1440088d951061 0x167413c85d28023 0x108442587cf0eba)) (q (w 0x154c2af856d0822 0xdcc43483a70746 0x19cc2408c4b05e2 0x144004886106b6) (w 0x7b626a80508297 0x1620f7c4e30e79 0x27c62e810104b6 0x183c0f6800f117e)))) (q (q (q (w 0x1dc42581ef10d2 0x20fc0a5883100a2 0x2184058877d003a 0xb740f0814280b3) (w 0x31fc2f78c350582 0xc9c058835b1762 0x28a40b4813b09aa 0x183c45f832718d2)) (q (w 0x20c4028801d00ee 0x27e058877d0296 0x19e404f8c7910d1 0x202402c8109020e) (w 0x218400886f510aa 0x1df400e814b1062 0x21546d440598162 0x10c433e88610dea))) (q (q (w 0x212c23188090022 0x16426d805100ee 0x7441f814b1062 0xf9204fc0b10efa) (w 0xfb429a82dd12ee 0x13442c8850f0822 0x11a41b48857064e 0x31e4434809f085e)) (q (w 0x2437a885506b6 0x44218867910c2 0x1dc42584631012 0x16426d8051003a) (w 0x1df441f814b1062 0x9940a340098162 0x1152008c7d11316 0x17a405488b305ba))))) (q (q (q (q (w 0x1da202cc4d30bce 0xb7417e8219132a 0x1f3203bc7670f7a 0x1f245898d270b92) (w 0x32c3a4409f8486 0x2a63c282170ef2 0x4ee57a838119cd 0x19a40bc87130e05)) (q (w 0x143c27089ad071a 0x12d426084b9013e 0x1f4c5898adb1a4e 0xcdc12184550276) (w 0x1e143e4817102fe 0x1efc01785f30f7a 0x27e14b87c70882 0x31ea09dc0f90f7d))) (q (q (w 0x16743e641438cae 0x196448f86f68297 0x28ac60584e90f9a 0x14ac09d87bd0f92) (w 0x52e0a583170632 0x4ec0a58bff0f99 0x1a644cb89448297 0x31ec0a58ae90972)) (q (w 0x328c3de87c90f5a 0x1f1427180350992 0x25120f0c13b0c06 0x1c0428787c70aca) (w 0x1ef43e481710296 0x138c01a84c91946 0x2574217813b0c06 0x1f320a5c7c503c2)))) (q (q (q (w 0x5c4270850f0826 0x6ac32641e18f8a 0x97618281ed856e 0x1dc0e4828d08aa) (w 0xc9c4fa872107d6 0x1e140848d99003e 0x19f203bc10f0f7a 0x11bc010811b0092)) (q (w 0x321c25c83b500ee 0x1ef43e484310a1a 0x5c43e9813b0be6 0x9a60f087c50296) (w 0x22415e82291b79 0x44390814706ba 0x1d24442817913ea 0x9c40b8804300ba))) (q (q (w 0x52c3e9802f0f8a 0x12d4373401180b6 0x2bf42f386010c4a 0x17cc0d782b705e6) (w 0xc9c26d802f0276 0xa340a587d304d2 0x51e0d582b680bb 0x27c0e482f303d9)) (q (w 0x17439080a907d6 0x4ec2f98785051a 0x45c06884db021e 0x27d43e9832702e2) (w 0x1763e2814b04d2 0x2c4c2a386fb1a4d 0x34c121899f0cfa 0x261c17e82191316)))))) (q (q (q (q (q (w 0x4ec3de87c900ba 0x8408b826903c2 0x52c0b8811b0022 0x12543e640118f8a) (w 0x1f4c0b8801100ee 0x17cc3de87c90296 0x732008c7c50276 0x86008876701fa)) (q (w 0x1a3418a8c3f12f1 0x108404e8177091e 0xbf43b3801b08e2 0xf6202ec7490276) (w 0x1c8203ac08f00ea 0x4bc045807500d6 0x54417485cb0456 0x174269808f02ae))) (q (q (w 0x5dc07b80210e92 0x19a413880110ece 0x262a02ec02f0be6 0x1f3402e827b02e6) (w 0x17601087c50276 0x12d400880670ecd 0x4ec01082fd125e 0x1d9c07b805d0fa6)) (q (w 0x2ef43e140118022 0x2e41f540218022 0x13ec459847f08f2 0x1d9c16e8987062a) (w 0x1f142f987d30042 0x8600887c30866 0x12e410e8af50bed 0x5c42c5833b0982)))) (q (q (q (w 0x180c17e892f16c6 0x1ef43e2802100bb 0x13cc2a240678f92 0x10cc25a845880d7) (w 0x19c3b3848501ee 0x180c4d480110f86 0xd841e440218042 0x19e00887c309a6)) (q (w 0x19c03587cb0995 0x8400887c30f0a 0x19c26684a280cf 0x8601080110f86) (w 0x443e1803114dd 0x1f0c33980210fa2 0x13a450a40118022 0x1b542f885d88043))) (q (q (w 0x12341db856906b6 0x1f3c3e2806f09aa 0x1bc3e240118022 0x3384102828c8063) (w 0x176c18a804f058e 0x192c15581b3048e 0x15544448ae9142a 0x2242033c59d0f92)) (q (w 0x175c03387cf063e 0x16743258315142a 0x8842e7406b8f86 0x1d617d82730542) (w 0x443e080f900d5 0x13e0278ce080d7 0x1aa03bc2f51aa5 0x142c31d406b96d2))))) (q (q (q (q (w 0x16441ab85e50a52 0x1b5406e80f512ca 0x1f4403387cf090e 0x1f045b480f90f86) (w 0x1ae03585530022 0x2e7c03582d30ecd 0x3e43e180670f9e 0x1f3400887c116d2)) (q (w 0x1d2427d80e080cf 0x159c3e1878502e6 0x1f4c00887c10a56 0x14f4236406b80ce) (w 0xdc244878501c2 0x12fc20d87d10e92 0x1f4c035850d0a1e 0x159c3e187cd00ce))) (q (q (w 0x1ae00887c10a56 0x146416e8595079d 0x1e4414a8a810582 0x10ec2c985f30fa6) (w 0x1e40bc8dbc8117 0x22c390409f8112 0x940dc85b68117 0x47414e806909ee)) (q (w 0x10c1bd871b1552 0x443e087bd0f0a 0x37428e40258d12 0x27a054c2f30616) (w 0x2a42bb808b0b26 0x1f4453c8037004a 0x1d2425b84110826 0x32f4286850f13d6)))) (q (q (q (w 0x1ac3b3817117ea 0x17cc3e685670f86 0x443e087bd0f92 0x9603387d30a56) (w 0x13dc27885910539 0x1bc1738385112e 0x443c280250f9e 0x963e280670fa6)) (q (w 0x55a033c3191b75 0x1f02035c08901fe 0x343a045c0111b5e 0x22c0f482db114e) (w 0x1f0c07c84290f8a 0x247204fc0110f82 0xa7410a8439026e 0x15dc5da864f0b26))) (q (q (w 0x145c4b2800d0cce 0x96c3c2830911f2 0x157c04f8605199e 0x1092054c0250f8e) (w 0x221420180330e4e 0x2e61af8b3f074e 0x1c8418e86810575 0x157c28b8a1d0172)) (q (w 0x1f4205cc379199e 0x12243b3808b0152 0x157c04f87c50172 0xde405e80250f8e) (w 0x943e3855f013e 0x22e1bc80bc804b 0xa7429f87850271 0x157c006851712ca))))))))) (q (q (q (q (q (q (q (q (w 0x22c3028ccf04b6 0x12fc1898296813f 0x12243b3809f0fa2 0x1f043e2808b0172) (w 0x9243ff408b8022 0x1f1204fc59d0206 0x2a600887c1097e 0xc643618b230f89)) (q (w 0x16746898bff05be 0x189411287bd0f92 0x2a43e6897b0c06 0x2a604587c7004a) (w 0x1aec2eb86e90a0d 0x1ffa05ccb070c8e 0x63a05ecac50482 0x1b1433f86e90df6))) (q (q (w 0x105c59140fd8d76 0x369c07e85cd0f8a 0x1ef43e480b91b06 0x167400887c108c2) (w 0x2e427287c48173 0xfcc6d581ea8173 0x1114015844681fb 0x2c9436686df0bba)) (q (w 0x22ac3e2859d0a02 0x1ef43e48589043a 0x1f042ce80fd08c2 0x191a015c4190022) (w 0xf443b584a10632 0x27c05e83f317f6 0x1ef42ce802b0172 0x1d9c07087488057)))) (q (q (q (w 0x1e140b88173013f 0x9401587cc8173 0x1964054808b0f8e 0x136c3ac402b8116) (w 0x1f3c230831f004a 0x136c23c40a98056 0x1f3c230831f004a 0x14b444940e18056)) (q (w 0x32ca07ec35f0ad2 0x3f429287cb0066 0x2df41a5835f0a42 0x2a4070843b0872) (w 0xac3e7831f0ad2 0x118401284db0f0a 0x1e1417380308057 0xce3e9802509b6))) (q (q (w 0x5cc4558a510671 0x22143a4838d0f8a 0x322054c7cd0822 0x2d1c334859108ea) (w 0xd7c2f583730f96 0xcc3e787850152 0xac3e985e70872 0x9426d808b0f8e)) (q (w 0xce01284db08fa 0x10ec01988c70695 0x11e401284db0f0a 0x150a019c02509b6) (w 0x1d2427780a987de 0x183c3e68659192e 0x192425b84bd0fa2 0x11843de87c90a22))))) (q (q (q (q (w 0x22c00887c10fa6 0x1f3c3b3802b02e2 0xcc24487c5090e 0x16542a540c9804a) (w 0x106c2ae8749035e 0xfcc28087cd197a 0x1f24005835f0192 0x1d9c0b880110f82)) (q (w 0x9401984890f8a 0x36c28487208017 0x194c1dd8b1701aa 0x1ef43e4855d09de) (w 0x32623080110f82 0x140406484170f99 0x1f143b3802b02e2 0x32601280330912))) (q (q (w 0x144425b84bd09dd 0x943de87c90192 0xac3e2817108c2 0x443e084890ece) (w 0x7aa005c00b0066 0x2a43e68659071a 0x1f041f986490fa2 0x1f3c3b3808b0022)) (q (w 0xcc24487c5090e 0x1522005c00b004a 0x1f1a012c0110c2e 0x960f48025052e) (w 0x3e42a485530f8a 0x443e0800b0f86 0xac01887ce8057 0x2e0058011070a)))) (q (q (q (w 0x252015c1af056d 0x10ec23f40318f22 0x22e2de82368067 0x111c1e680db1709) (w 0x53415b40a9888a 0xa3439081af0082 0x1f0406880dd03be 0x194a064c00b0022)) (q (w 0x32206ac44b079a 0x11e41c5837b0726 0x2a421380d508fe 0x14343e184db09ca) (w 0x1f2463d8511151a 0x1f040b8800b096a 0xfa40e640c98022 0x1f4449782fd01c3))) (q (q (w 0x12d424480f509ae 0x170c5b540f58016 0x24bc17f897b0f06 0x328c2648d6f15d2) (w 0x1f0c2a489db01f2 0x1f245f387cf01ea 0x2c25a80110f82 0x32606487670c7e)) (q (w 0x1a145f5802b0e41 0x12243e5829d143a 0xe1426784d70616 0xfa400580110f0a) (w 0x3d6064843e8057 0x32f420d855d013d 0xfcc3c287c90f9a 0x2c25a85110a1a)))))) (q (q (q (q (q (w 0x443e080f50172 0x34417580ca813f 0x1d9c20d80d50e92 0x1e143e4802b0f9a) (w 0x12d4286851107e6 0xa3400887c10016 0xf8418680308057 0x6345a384d90bca)) (q (w 0x22e414b85f30cd2 0x3d405c809f0056 0x4406487d30016 0x3e42a980248017) (w 0x1f0400587c30a92 0xc7c5d6400b8022 0x1f3c0378663000e 0x1f0406487d30016))) (q (q (w 0x6a005c7c50022 0x243c64a40118b22 0x19e419040259512 0x404170402b8ba2) (w 0x1dec4c6877e8063 0x20f421e886280df 0xa5c0a4409f8ef6 0x360c18c8c748173)) (q (w 0x16745ff8b691a26 0x1dd2064c603132e 0x2e406480d5852e 0x1dec3c087770126) (w 0xbc1b240f58efe 0x182a07ac46101ea 0x335400540fd8cce 0x16741fd80d48207)))) (q (q (q (w 0xc54049877b14c2 0x46e276800a81ab 0x35606a83270f01 0x4de3a18a5b1a51) (w 0x12fc4e241398ef6 0x209400388348277 0x1d4400387528297 0x6ac11b82c0829b)) (q (w 0xb343cc828d061e 0x1ebc01541518616 0x63e0d2800a831b 0x16ca0d2c5691225) (w 0x1bcc19c8da70f4a 0x12f425b8c110826 0x16740b882770aae 0x2cc28641b981ba))) (q (q (w 0x6e42e984170393 0x16744ba832f02a2 0x1fc441581a5106a 0x9dc00688290aae) (w 0x1dc40b8882f0016 0x7220d2c5f30e3e 0x20ac2e9841702e2 0x2c13b85570fe2)) (q (w 0x16742f9871f0ee2 0x7260068829105e 0x1dc400581b90075 0x3441485f30e3e) (w 0x20bc0e4882b0fe2 0x198c05188c28077 0x166c2c983c48393 0x198c0e485830b9e))))) (q (q (q (q (w 0xb3401d88350c1e 0x155c3cc8171034a 0x20bc13b800d1052 0x2c2f9871f0ee2) (w 0x198c644803b904e 0x4340018068834b 0x136c32a88468393 0xdd42868421013a)) (q (w 0x1b2c0de815b096a 0x5e404282d10ade 0x68414081f882b7 0x73411b815a839b) (w 0x56e2b782d1010a 0x106c2878cbd0165 0x5c43cc815b0ea6 0x5444138a6d065e))) (q (q (w 0x20bc01d81a5106a 0x1fc42f9871f0ee2 0x13f4588403b9056 0xae20a8c9ef0cc2) (w 0x7e4005415b8596 0xf8c1ee83a2834b 0x77e125800a839b 0x20820f0c55b0009)) (q (w 0x1cbc41041ed8012 0x8162ac800483f3 0x2a10ec5550009 0x7d400542418ad6) (w 0x13e42798cec83eb 0xc5c13686c48493 0x2c3c6a583370676 0x9a61e883068497)))) (q (q (q (w 0x77213cc3d10cfd 0xc9c1ac41bb8376 0x81c04b81d083bb 0xc9c27d80cb02ce) (w 0x28412d8d928523 0xbc02cc4d300b2 0xa443b880050ede 0x8442478c59011e)) (q (w 0xc9c16a828d058e 0x1244164877d0562 0x5cc1aa874303ba 0x7761aa877302d6) (w 0x23c0028059102d 0x33b441385c502a6 0x123c30a8291107e 0xc9c61a821106b2))) (q (q (w 0x5ac146879d0eaa 0x7740b8816d021e 0x3d43b84059852e 0x2494045826081eb) (w 0x1d0c0b887548117 0x5b40b9877282a7 0x8f405582bc83bb 0x55c0d483e707c2)) (q (w 0x23414d873f18b2 0x15404e81330472 0xeec0b381630196 0x21d2055c28d058e) (w 0x12d43128157865a 0x55c42f41638c06 0x1cfa0abc6030ede 0x55c05080310662))))))) (q (q (q (q (q (q (w 0x13e462c808f02c6 0x54c05584db09e6 0xa3406a81dd0ee6 0xeec3c082d502d6) (w 0x22c166877d01ea 0x1cfa018c05901c2 0x33bc62c806b08e6 0x258c18583bb09f2)) (q (w 0x1dec05f897880d7 0x15dc2c1822f1a82 0x1df4005815502ba 0xbaa050c08d0616) (w 0x33bc04e8161028a 0x1ac06580ab0142 0x5ac14681dd02a6 0x3a407a82d50592))) (q (q (w 0x3843be80590062 0x20da018c08b059a 0x20f42ce806b852e 0x92404e86e08143) (w 0x180426b83750c8e 0xc2c2e286370aee 0x31d43fe40ab907e 0xd3418c832d08f6)) (q (w 0x21042c38a611456 0x360c17183d10156 0x54c0b585830142 0x20e43fa80e102da) (w 0x20f436d82770cce 0xb3441f80591086 0xb24005803102e2 0x2fec03540a18116)))) (q (q (q (w 0x2c41e82770142 0x20fc02c88430592 0xc40b8808b059a 0x13c427b801a8063) (w 0x22e26a81ca80b3 0x4d2050c0f907a5 0x16fc37c40ab81f2 0x3860ee8152817f)) (q (w 0x2b0a07ac17908e5 0x15cc5b541358aae 0x54e2ab81fc828b 0x19b20aac00d1b11) (w 0x3c43d415785fa 0x5862b989ac82bb 0xf20b1c4891105 0x64076403d82f2))) (q (q (w 0x2f612280bc8033 0x5a076c00d03c5 0x13d40ce40178b4a 0x6a6301858a833b) (w 0x3e20b2c17902c9 0x36c0f941cb8e16 0x776140800a81b7 0x2a0f1c5610015)) (q (w 0xb4400541f38ada 0x8be13f800a83fb 0x2a040c0810015 0x21c0054085810a) (w 0x1ee03d800a810f 0x2a039c0730015 0xb240054245859e 0x6f60de800a8493))))) (q (q (q (q (w 0x2a0e0c1c10015 0x68400541c5838a 0x69e0d3800a8343 0x2a03fc07f0015) (w 0x7c400541c38386 0x2e0fb800a83e3 0x6c20e8c1d303a1 0x74c16e41b183a6)) (q (w 0xc043868d6c83a7 0x148411a81b083ef 0x7142a642358a4a 0x9fe559802a84c3) (w 0x267c586803f0a8d 0x1cc43eb80d30cf2 0xbf40788ab30ba2 0xfcc23d8038807f))) (q (q (w 0xa9201cc50d0a22 0x8e06c81190046 0xa06122808703e9 0x19bc148c28917ad) (w 0x10242bf429b8d4a 0xefa14ecc35064e 0x16c407642a18386 0x1b7433c42a98652)) (q (w 0x70c5b942af84de 0x12240938cc306f6 0x83a093c245010e 0x241447788c90876) (w 0x1ec422080f90c22 0x1f4478420f90ce 0x3e4107890501e6 0x69c1af8694841f)))) (q (q (q (w 0xae604b81d08563 0x149a15dc1c30589 0xbc3b742bd98fe 0xbc05f42c98efe) (w 0xa8a167c4610176 0xbe41438d2b0052 0xb4635286bb0053 0x49461e80e7077d)) (q (w 0x13408c41258252 0x1c8c4d940498092 0xa7627d829c85ab 0x34406e8c8d102d) (w 0x115c25a897c85b7 0x80c17e81e50bd6 0x3bc1df856906b6 0x20fc06884550202))) (q (q (w 0xbcc15b40ef8c36 0x69c35f42dd8322 0x27f2170c1e30a2e 0x7f40ef42e38482) (w 0x8d62f5823483bf 0x5f4160825703a1 0x1f43a0817d852a 0x1f6169800d00e2)) (q (w 0xb14161863d0015 0xb140de821484af 0xbae400890f0526 0x22cc45882950541) (w 0xbc612085f885db 0x232a171c49305c5 0xb4c171807d0926 0x64c1368b9480fb)))))) (q (q (q (q (q (w 0x2c440b42e3842e 0x1f441f8307800a 0x1f441f812b061b 0xc4e0c785f4861f) (w 0x9143fa8a4907f5 0xb0a18ec837038a 0x20dc0e28245051a 0xc3c18e831f861e)) (q (w 0x20fc23085c51082 0xc3c035431d80fa 0x205c1b3852680d7 0x85c0d6814503c2) (w 0x136c14541ad8b06 0x20ec0bb86a10517 0x2c440b84290976 0xc5c31f879d035a))) (q (q (w 0x18945b183d70352 0xfec5c1860305fa 0x210418e87f500d6 0x1f441f84610b8a) (w 0x6b618788370a2e 0x5dc35082170515 0x10a425d81451076 0xc5c31f879d03c2)) (q (w 0x2d8c1eb81a907f6 0x1ac30182fd0c4a 0x2104187831d0fea 0x1f441f84610b8a) (w 0x10dc44c80ce8517 0xefc145881701d6 0x89c31f8517035a 0x1ac5c183fb062a)))) (q (q (q (w 0x210418788370fea 0x1f441f84610b8a 0x7842bd80e2819f 0x5140ca8691030a) (w 0x305c1518da70d8a 0xf5c06782850b5a 0x2d8c18b86250352 0xc7403582fd07f6)) (q (w 0x180c08788390fea 0x1f441f85c51082 0xaca035c30f08c2 0xfa418282cb051a) (w 0x20f2067c23f0f3a 0x1ec09040e384d6 0x70c14a8b53077e 0x5ac18a82c51166))) (q (q (w 0x914071898b066a 0x1b64183407b85fa 0x3ae03e883f01c7 0x171442080cf00f6) (w 0x210c03e883f08c2 0x189c01e407b80d6 0x6b617c8d52819f 0x161c6958b130d71)) (q (w 0x171c18642278b72 0x1ac41c85b9044e 0x1714420883d00f6 0x1ee03e883f08c2) (w 0x99412281f30349 0x20f413d87550102 0x1ee075807b0322 0x17a40e287e30cb9))))) (q (q (q (q (w 0xbac16082c5040e 0x1ec35c8315048a 0x1ac421879d01d6 0x20fc2e286691082) (w 0x38c18f807d08c2 0x7d2035c07d107e 0x9440f8407b84ae 0x12340ef407d857e)) (q (w 0x38e0318d548103 0x366c13b8da70669 0x9dc2ab80e30cf2 0xd6c11a85d881d7) (w 0x26c15c41f18ad2 0x89e27d8a7283eb 0x68404681dd0479 0x164c0d08522846b))) (q (q (w 0x1ae0358826847b 0x25627d83270129 0xe2128c3531af1 0x1caa01cc2fd097e) (w 0x6a0ccc1990d4e 0xc12108c4090422 0x95e08d807d037a 0x95a145c2450251)) (q (w 0x26400d4257831e 0x26610080b5011e 0xa2a0ccc1990b19 0x806244808702ee) (w 0x114034829b0d05 0x374438811d01b6 0x5ac0bc869b0e86 0xc54330859b044e)))) (q (q (q (w 0x89a145c4fb0a2a 0x1a214ac74302f2 0x47434380db008a 0x5c406e88711812) (w 0x11840138c29052a 0x70c45740698516 0x11241a78041077e 0x4f4009842d0322)) (q (w 0x11dc0b48a87025e 0x31a402d80db008a 0xc9c45f811d044e 0x1dec281817110e2) (w 0x1454230860f00d2 0x8042f9819f09f6 0x83466b8b128083 0x5a40bc81410eaa))) (q (q (w 0x22fc0b58c6912ce 0xc9c334860f044e 0x20f437e84fb012a 0x17cc02087730c52) (w 0x1184013800f0c7e 0x34f45eb40418402 0x10b436e8449097a 0x36c0228a870512)) (q (w 0x1a606e8871023a 0x16d400840db82e2 0x50409f8c5d0aee 0x183c27d88bf12c6) (w 0x4645f8c6902d2 0x13ec193813d844e 0x5244e984430c1e 0x1043db800f0be6)))))))) (q (q (q (q (q (q (w 0x88438440418402 0x37c15389210986 0x37417e89bf12d6 0x18fc5938a728443) (w 0x166c34d428b8c1e 0x5e445f8751052b 0xa2c14dc63f164e 0x206440f85550c1e)) (q (w 0x10440b85f3033e 0x181c0cc8d2a8083 0x5144b541999626 0x3640cc428b835a) (w 0x1b1c13e88790516 0x5fc19b824305a2 0x66617e81710432 0xb1468280e70541))) (q (q (w 0x21c12283270242 0x36c3b8427d82ee 0x1454002882704fa 0x20bc0f480f88543) (w 0x7a442642b3907a 0xacc2aa8837017e 0x1dca150c2a10aa6 0x171403588410442)) (q (w 0xa8602082a08443 0x5ec3fb848f0035 0x8d62c9823482f7 0x12c2159c35f0d1d) (w 0x5dc09082c50386 0xa840438245064e 0x281c27e869e8573 0xa1c0ce87690036)))) (q (q (q (w 0x9cc1218b1302f2 0x18fc4c2817f062a 0x207c40c87ed1036 0xccc40742bf8ea2) (w 0x6c11a84fd013a 0x5e415f819d05e6 0x207c64b8751006e 0x2054193860f001e)) (q (w 0x1da42e08a06857f 0x34bc14382fd0332 0x262c12182191626 0xafc411898702e2) (w 0x18fc40b82b90ede 0x205440c87ed1036 0x2c4a020c0410542 0x68e0d682a30346))) (q (q (w 0x1020d6c1f30561 0x106150881901ca 0x167c11284b70ed5 0x1a6c6158a03175e) (w 0x12ec30f839681cb 0xfd40ec85d48543 0x7cc12b41d99abe 0x20ba12bc249051a)) (q (w 0x3c12b42b18aaa 0x87441340418082 0x26541514257906e 0xafe03587728573) (w 0xb1a168c37518b9 0x23ec00d42eb8bde 0x18ec328859685f3 0x15342a785ed12a6))))) (q (q (q (q (w 0x1812183c3090c1e 0xc3e020830d838a 0x243c2f7830919f5 0x6c4e684f50552) (w 0x183c11e896506ea 0x145c0f48bb50636 0x88402081e3001e 0x1e4450d4221861e)) (q (w 0x914140800b0452 0x1040e281e3010e 0x37409d400b801e 0x2340ee80b68503) (w 0xa5c02042a982f2 0x67a18fc221063b 0x2c167434b8c36 0xc3c40a80410a56))) (q (q (w 0xa43624351863e 0x125410c826b0d5a 0xa617e817102fe 0xc6c014800b0edd) (w 0x206c187881506a2 0xc7c40f88170fda 0xc3e15480ca8017 0x98a005c00b0639)) (q (w 0x704194809b045e 0x32e459941c18b62 0x12b2131c207064a 0x12e16086610096) (w 0xe5a18ec177044d 0xbd425b84130ed6 0x24ec286850f05f6 0x156c28a82770c36)))) (q (q (q (w 0xc76307831c863f 0x13ec025c2630095 0x17cc18e81d3064e 0x98e307800b001e) (w 0x56405782530c61 0x3d4211808f0772 0xc7c0b987530106 0x136c00d83750796)) (q (w 0x5dc3fb8a290906 0x183c4148327001e 0x566003882f0016 0xc7c0bc84db1451) (w 0x5c46408cbd0ea6 0xc9c0ac836501ba 0x98c4148827105e 0x1e005860f000e))) (q (q (w 0x2c4a0acc5f3033d 0x78431188291322 0x814417419f8ab6 0x175c303819f1092) (w 0xb9431281930af2 0x56418d84bf05fa 0x67e003800b0c7e 0x67c41e809504ad)) (q (w 0x1e2f980070cd2 0x2561528c770895 0xefc019839319e1 0x12a0cfc07900da) (w 0x7d449e404b8bd2 0x89c204816713ce 0x96c0e84257864e 0x17bc1d98661058e)))))) (q (q (q (q (q (w 0xe82152c5e704c7 0xc7600383790912 0xc7e2e785830aed 0xc962f980ed0b36) (w 0x3b419285af06e9 0x11fa192c32701db 0x1c27d8379093a 0x17cc005831d03a6)) (q (w 0x145c2af8964863b 0x1fdc241801b0653 0x5dc3078007064e 0x209c2af81e886a3) (w 0xd4418d800b03c2 0xb421a8c31d000e 0x3564589823f055a 0x183c13b86fd1b36))) (q (q (w 0x20ac003800f0c7e 0x3744138c810ea6 0x78418e83510ee2 0x157c04a42d18016) (w 0xa0468785830bc2 0x374168831b097e 0x1c41383510ee2 0x1e18e800b03c2)) (q (w 0x3e441e855303d1 0xc74003882f000a 0x256396858e800f 0x2a2a140c3f50839) (w 0x8943b5858f16ae 0x89645585cf0826 0x15c2168c079077d 0x12fc09d844b0b92)))) (q (q (q (w 0x104c687842b0ab6 0x35e45bc8d5e8277 0x51e11c8146863b 0x95a11cc2570015) (w 0x275a1a8c4fb02f2 0x6ae18581ab0b26 0x1e60d780790565 0x17cc30783270021)) (q (w 0x56427d8239001e 0x1832008c007052e 0xdc0a84159862a 0x89430787530b36) (w 0x9dc3f8831b01ca 0x156c0f088271052 0x8fc12e40e58016 0xbfc09d8b1301a2))) (q (q (w 0x3c31f80e50c92 0x24ec16f8cbd051a 0x5643b88add062a 0xc441382770672) (w 0xa5c00581e11056 0x2122072c011000e 0x20bc0028559052e 0x2c003801101ca)) (q (w 0x28a418880ec800f 0x5ac18a8b270196 0x61c49d8a050ea2 0x9dc40b800f0c7e) (w 0x1c40f855b0c1e 0xa6c51440118016 0x183c31f8315164e 0x2c40f855b1046))))) (q (w 0x5ac11340e5800e 0x207c13b80e50672 0x1c411860f0016 0x394593832481cb) (w 0x205c31f801105e6 0x207c2ad882304ee 0x8c00b000e 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,66527433515093),(3,140201960611925),(4,16644743288),(5,140201960611880),(6,2040039),(7,163),(8,1148536116707557497),(9,29139474259987),(10,67294743390343628106073905321132367893),(11,314474553079813667132507963450),(12,9408839364679943987252),(13,14631420108),(14,136353737015348),(16,4686022496006085206095),(17,238718269719232517),(18,9445881522746383761570),(19,876630),(20,2535581006945450578922961417601049),(21,2576128482901322207637952708886534),(23,139102516093015),(24,426017),(25,122060220711059),(26,563017030140936269),(27,16980222097),(28,4612122914324916641824),(29,139104932773974),(30,8117526762516657520753),(31,1393949039022580203987372255935178107510849561),(32,1148544363044741160),(35,175654130839355399),(36,39034340671495),(37,631418941461494528488978669730),(39,32039153918680209994088487),(40,138555109843064),(41,70125667490469417653125172),(44,140202699579596),(46,38388006936217794929664025),(51,69826572435503),(52,240186362662729247103459262489),(53,14362550368),(55,9297843589432784191512),(57,9195020328),(58,4169459613795531243565),(59,3959857172),(60,81373592330292),(61,1044936279760896040),(62,574461306762596789910957735976),(63,9195003944),(64,16711852072),(66,9731907624),(67,10268778536),(69,139103053660244),(72,2435235959247418310662),(73,548888),(74,1806011627611979820),(76,65894131807253458274287751),(79,1134990676497702960),(80,68177841807427),(81,103911432462368),(82,391835709247488007),(83,17181958363),(84,262471096943148539071091556377),(85,68177841971287),(86,5172638428141446196029594300121212),(88,1745049),(89,2576145826152753955805151369797664),(92,684613670860652568),(93,1139537709519003701),(94,572014334193311791),(95,1139537163924963430),(96,65894427130824865577451665),(98,139653480636622),(99,14429618323),(100,314474553079791146386464628802),(101,122057334734993),(102,1842040974185308206),(103,7859240820287332204657),(106,105013562023960),(107,50583239565331),(109,29319624348477691296808985),(111,46733271146501),(112,10201727009),(113,3837161484502868107269),(116,138546787024920),(117,1416251145350903029438536022168789097935683590),(119,7969952788485162074208),(120,123615875086331373792002073),(122,13758505095),(124,8322211925),(125,7674566190327542120583),(126,1144053410217762868),(127,10000310324),(129,15973802024),(130,1393950400152372483059559863547632979720454162),(133,4685945929314459148375),(136,69825095983126),(141,12616892456),(146,7969961814928219381892),(147,1117010915356508200),(149,66527500755040),(150,8275537589216073184804686313168962),(152,38387564205351728073539616),(154,508963389318750249),(155,376377297441721344018107146264),(156,45944494303102277114994712),(158,5172640922158068707450505907388578),(161,21104030009139818081420627972226121753),(162,4132561606655657492524),(163,97868145918004),(164,1035911485299957784),(165,1144053407936053374),(166,1139528367697166352),(168,77078245444443837413441622),(169,508963388110790697),(170,136899936329830),(171,6789203543979815764029),(173,117658012532788),(174,9335097456271780651216),(176,33853944744784538091667500),(177,968383332164509841),(178,77077212084469148891095092),(183,9297843639466133823521),(186,20771479608897131142536893335381155860),(189,1148530067917447313),(190,1035929079231070249),(191,53330340872217),(192,14765695123),(193,468430990793367584),(194,27381252195),(195,53330340814865),(196,9445872506202891190434),(197,6788973842805828673630),(198,172881056776406523951808351626602993623058),(199,11073388584),(204,311998672964326893837600751641),(205,1315079681447600132),(206,1148544363515068576),(207,122060220276873),(208,11611185192),(209,20937876497287605657161592192580812820),(210,8560118009300698333224),(211,11074052136),(212,69827377463343),(213,1139507474359001140),(214,1134988479085715496),(215,11074052148),(216,774709854475821097),(220,172882219891467664331151523019825797734425),(221,88859885123836129285840932),(222,11745419304),(223,2515281263461055152098503842873376),(224,1148544910317723688),(225,11208286248),(226,15503515688),(227,4169432591650964299855),(228,688374454119786135678038908934),(229,572010484829167641),(230,1067471872701546632),(232,1035923583015108649),(233,1116994422614433833),(236,170159960996672405586308530137545950216236),(238,97318390079528),(239,16711876648),(240,544997683157966889),(241,15638257704),(242,1135034664614502596),(243,14430150708),(244,1044903839536947253),(245,508963938873499696),(246,16643981396),(247,4685981958111478079510),(248,9187469457732225376297),(249,1908776),(250,1035919733248090153),(251,38388006927186405009727496),(252,116556286296088),(253,572019281995980887),(254,16711622696),(255,88255421988844984502124548),(256,14429659176),(257,1044953874766004359),(258,544992185599828009),(260,88253798679875045894193156),(261,1121517267924459716),(262,62126567923729),(263,9408956454420421214293),(264,1148536116171227296),(265,14905541237437054664757),(266,102266259734690),(268,68723033874464),(270,544997684231725141),(272,9408794307239032037416),(273,959370086669647924),(274,11327987038224917561610492190658365418733796982788),(279,97318524297256),(280,62128917020689),(281,139102852333713),(282,1139514071428767784),(283,12819202210),(285,21103786620225480697436294949458362421),(286,1139538264241578024),(288,16712015912),(290,12416393256),(292,12415565864),(293,15090008667724762652704),(295,628938224498873528224683458695),(296,11954053159750694699012),(299,9408875427566386937897),(304,1044962122311188520),(305,631424986385772043557475434537),(308,21103989439369757278445521596268003394),(311,14942245541958624911366),(312,17114554581),(316,4575283467173465800748),(318,17114013736),(319,2576128489248662430008816125026322),(320,6815169433920674243140822487138320),(321,104465551450247),(325,37783064275932384474791956),(326,1466420),(327,8744716073670656098356),(328,10773137251818203668484),(330,1076422440328634385),(331,1892404),(332,116556286443604),(334,1148536114426151056),(336,170159960915535336206920132221527258431532),(338,77077507502621645390463017),(340,936843839980765224),(341,4685981958661636603974),(342,140203236384913),(343,122407133819733020384477188),(344,963836847758041174),(346,12349243444),(347,846774597487591476),(348,855785088297115668),(349,104465953775656),(350,8707854111820072910996),(351,14362083352),(356,5608368711287790272536),(357,12416393268),(358,16711622708),(359,9334737114967692730421),(360,80274080735366),(362,118761551675525),(363,9150233644884560715838),(364,76775939693605443160678453),(365,968326699999764501),(366,801722101626470437),(368,127007888285736),(369,6789131459442910797865),(370,563000534983155748),(371,9408979025201693687970),(372,76170443977821176980406325),(373,14161526950),(374,140200081653800),(375,563017031214342189),(376,140754199969832),(380,8560271153681080565896),(386,103915527094324),(387,42374274389747919133416040308187381922),(388,139100905914530),(389,16980090932),(390,15503908904),(391,8191291206519707729960),(393,101165002293288),(397,138552828133500),(398,1017903684128563285),(399,626472621396632657399726800944),(400,14905541226987667136544),(404,16980435149),(407,136903760986196),(408,11946811527),(409,140204511453359),(414,138555176984700),(415,17114521813),(419,10000318516),(420,7969961802832651796612),(421,140204377301117),(422,4686036006805034360880),(424,1148544363246264361),(425,178125984538628),(426,17114013748),(428,16711663668),(433,671106171855609901),(434,1139528367697231896),(439,1468220762757849094),(440,1468229558850871302),(442,16980353230),(446,8560329696077518274695),(449,139103053717710),(451,959348643239198744),(452,118209849327769),(455,64685353331873199203721241),(460,53332153114644),(464,140202229817542),(468,436896998315434009),(475,139102718173317),(476,923326994321678470),(477,14429610036),(478,139103791898829),(479,9798992004),(480,9298113859841017258037),(481,53330475032593),(483,118759605084256),(490,563012079385419817),(493,77380587480733295253758150),(495,14295408774),(500,10268876852),(508,28412966872728175315566596),(509,4686036000755170132021),(510,3318039),(511,1121518367436087494),(518,136903627808965),(527,932341890627543176),(536,51682885181459),(545,1135033558257049705),(550,68725651185684),(554,14295408692),(562,69825968529475),(565,118761551708293),(571,122058542588046),(583,1148531717184946321),(584,17114267700),(586,1010196855158174857030407831584),(588,14430101657),(589,4685968447862754230310),(591,52232909922324),(594,139096342003799),(595,1135044009590882452),(596,68725651234869),(597,936832844864536709),(599,29140346839060),(600,84122639843412),(601,67103352950430142594613351),(611,1139537712472424501),(612,572025878663061551),(639,16040845503),(641,684608721716158485),(643,98531513050719486512644174),(650,5704802357),(655,113263389139078),(663,77380587570808037050081478),(664,972865490711117970),(665,127558852821127),(670,140202431152343),(671,9408884439714182652111),(672,117107921387606),(689,127558516768901),(699,1139547061006074044),(702,490925348289355796),(704,53327991832584),(711,1639378441399271468),(725,8560226106688616677511),(726,562979093835259945),(731,8191336271657402204322),(733,130300516933668),(734,12349448244),(735,1139537163924217958),(738,139102583201888),(744,238713322386694149),(765,140754200232089),(766,118211795271732),(770,15503909030),(774,12751937588),(776,1139547059529613432),(777,11745304628),(780,16979796020),(782,1134998374019203124),(785,563012079989465129),(787,14832804046),(788,684599925623136277),(789,140204713124013),(790,3837197513300155637798),(792,9335043388883439091857),(794,1010196854899879905402200621122),(804,563003285440167961),(806,1148513574035144756),(813,1148548762098589886),(825,14765711573),(826,932333093527847048),(827,1751958533056086060),(828,1823994134176776196),(829,1153060608666992819),(831,4575283464424686731308),(835,3318025),(837,959356890315292805),(839,7231862348606625349765),(841,10402971780),(843,9297843628468399939605),(844,262470492037476332793191841836),(845,508967238012510225),(851,3252517),(852,1819512527668027438),(853,68726725247029),(854,3350821),(855,6788973838407178182750),(857,3252519),(858,1139531116745236676),(859,8121049129),(860,68723637919792),(861,1769972931565568044),(862,5922721114836959459402475278508036),(865,1819512527466643500),(866,1842030525603495980),(868,1044942874078519316),(871,572019282331631663),(875,139096341872727),(876,66527500697641),(879,3252549),(881,3318085),(882,34155991565593928158846984),(885,3252551),(886,529881862313081466608471539737),(887,3318087),(889,14942340130748496445506),(891,314474553079809162984198832194),(893,15053034108739421585474),(894,46733204037657),(896,572010484829118496),(898,3318097),(899,8389484597),(903,3318109),(904,968361891083747463),(907,8154424768003639320629),(908,3318111),(914,1121465033202245685),(916,1143994578694602878),(919,136903425425432),(921,954809304517779488),(922,7315234848),(924,16711868569),(925,972891332120027271),(931,1135034664614461636),(945,129757943079011),(946,4649056922773817229351),(949,37480722203628425615786028),(963,1116968032187777040),(966,463922444504809551),(968,17114325164),(969,1148557009912299708),(977,140754468946125),(978,122106193763037304974647328),(981,2515298598550982951010975776882732),(983,3837386660635610390535),(985,139102651064468),(986,563003285440143392),(997,981902929958592674),(1003,2150098844208105591415721020260358),(1015,1117012568181407864),(1017,468430990793498671),(1019,140202430939289),(1021,553977392339886100),(1029,1116972980930379896),(1033,391830761445163027),(1046,118757994471557),(1053,572025877991931983),(1069,4685981960860659482665),(1071,563017030140862524),(1079,1139548160517644476),(1080,382835107532316694),(1083,51682885672982),(1086,69825297276990),(1087,382838957635182617),(1088,1148536666665402575),(1091,8560329672983143260247),(1092,4685981958661636603942),(1093,51682885394454),(1094,1139532216055480416),(1095,1130524467246309524),(1096,65289927214886079861416034),(1102,119307280253012),(1103,846779545021481100),(1109,4464621033075656753200),(1115,4706078642839371661060481414660229),(1119,140204511707358),(1123,122060287959175),(1124,140202229817479),(1126,62128917299217),(1128,4649079464411789738028),(1132,5132068656567198261872026636910624),(1133,96113661366432238636785710),(1135,968383332164452484),(1136,382845004546236437),(1140,32038674249289998237212676),(1143,140202229817554),(1146,1139529467276443796),(1148,1153060607593136290),(1150,1841985443277717510),(1155,118761685926023),(1161,1148557009912398008),(1167,309519165997544756919495245870),(1168,382843355748802580),(1175,69827377725500),(1180,127558517170340),(1181,62126433837088),(1185,1139529467276443853),(1190,563009331076177940),(1198,572010484829143110),(1201,16980336855),(1202,139103792021709),(1203,29140078297108),(1205,68726724927508),(1207,6494042131851214160008),(1209,31434322051474522389135381),(1211,15235268792),(1213,69827377856604),(1217,508960090515693600),(1219,563003283896442905),(1221,68723033899040),(1222,563012079385387040),(1223,4612194978515151822873),(1224,468430992672546863),(1227,68727664943149),(1230,508960090515308561),(1231,1787965337157812228),(1234,572010484829167686),(1239,4169432557562009690129),(1241,120960776315013),(1247,563000536660877337),(1249,1783483730447679532),(1254,140202498285778),(1257,563003285439946777),(1260,53332622835737),(1262,1139548159443697837),(1267,16845881510),(1269,563003286044188704),(1272,137454121820307),(1274,1745043),(1281,508960090381033489),(1282,62126568210473),(1287,1067415241476603952),(1290,572024230469492830),(1291,4169459613796068098093),(1298,314473646016437503046470615084),(1300,9408965503957450866848),(1301,69827377872990),(1306,1035944471051493460),(1321,9664077865),(1326,1071978770998018193),(1327,1134986279256465449),(1329,12683968544),(1331,9445872506202152796324),(1338,1076490610653593648),(1341,138003206561990),(1345,968371786755506323),(1347,3173137230899041058820),(1350,572010485097603104),(1352,633902377326325248143867379760),(1355,37480611392548597437677612),(1356,468430992672219143),(1360,1117015317564457080),(1361,572025878663045173),(1363,936845490254913669),(1364,140202431144134),(1368,508960090381459488),(1369,391835709717291015),(1376,15503335559),(1383,127008492937429),(1384,14899929301),(1387,311992929976338370547801489474),(1390,382828510462550021),(1392,1135029716073300092),(1395,8523702366),(1396,8523595835),(1397,436900846203306001),(1401,572024229395554336),(1402,69827377455136),(1405,414377896640176147),(1407,15503909077),(1413,1139515171947372722),(1414,1819512527466668073),(1415,69822142816288),(1417,4649056922773817245740),(1421,1139547059999326328),(1425,122408425186410819356295234),(1427,1004420928631717972),(1430,436899746557460497),(1431,8560329703775375245478),(1433,9408965508355497230498),(1436,68722698330144),(1438,118761685926095),(1442,1139548160517701805),(1444,8117526762517664243845),(1449,84122639843424),(1454,2535563671855448907461402672087084),(1458,1153058408234418329),(1460,572025879736934494),(1466,4169450606599229276177),(1471,1044942874816946247),(1473,15503605935),(1474,3911115110478942609412),(1485,572024230469156911),(1486,136904768676024),(1487,16711868600),(1493,68725986992195),(1494,17181909208),(1495,62126433706001),(1496,120960574963860),(1498,1148545463832297679),(1500,69825498636355),(1512,8560253137630484283478),(1513,129757943079076),(1515,10773137257317103992836),(1522,76473265944723366846775390),(1523,2039961),(1526,139654017573038),(1530,508960090515251217),(1531,139102651064473),(1532,118761685901447),(1535,572025879736934462),(1536,2515281263158676100723159224303636),(1541,69826371084375),(1544,508967238012370985),(1546,8523538499),(1553,14698610903),(1556,62128917037073),(1557,508966138500882449),(1562,17114218662),(1568,31434026881047496004640776),(1569,1139548160517439581),(1571,138001058357342),(1575,68727664771117),(1577,88859885128367218314510342),(1579,1153060608398819533),(1582,1139548159443583138),(1588,16040902799),(1591,32988368936977),(1594,2576128491667288936085707345477676),(1596,14905541230839514701856),(1599,1022438075987951764),(1600,436871705521192977),(1603,53332622811168),(1605,828696970079412244),(1606,14430150804),(1608,999912929481719953),(1611,9335178463333262827537),(1615,1004372544080191591),(1616,4686036006804967399511),(1617,572025879535558743),(1630,508960089911697440),(1633,1116976830227726456),(1634,12839492372788973043793),(1639,15973802199),(1645,15503892517),(1646,19948751844240868136501252),(1649,468400752277233669),(1656,122060287959187),(1666,101165808427141),(1671,563003285440184340),(1673,4612235519711716900941),(1674,572025878663061566),(1679,122060220809369),(1681,1116976830026424440),(1685,68723436593188),(1692,68726724976693),(1703,1044949476047913093),(1708,53330475089945),(1709,97318457409577),(1717,508960088367898649),(1718,69827377856572),(1723,572024229798355023),(1729,8523726907),(1736,490945691066671136),(1738,16980304085),(1740,15089828501747556081668),(1741,29140078370836),(1747,1819524075560099884),(1752,314468810091802611547632033836),(1763,22541666254865)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2610774 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39668f826308f9 0x462f9834b0021 0x2062076c4c11561 0xbd4468413b852e) (w 0x1a6c0c383c30e6a 0x5662ad81731856 0x8a40a7868f0d25 0x2bc1298d5b0456)) (q (w 0x108c25880af816e 0x23c07a83570106 0x1fdc3a8848f0036 0x206c31f815902ee) (w 0xc9c0058817103e 0x105c2c740b7800e 0xb3c12681530b9e 0xbd441187311626))) (q (q (w 0x5fc4c580f105f6 0x206c13b8d5902e2 0x2dc3b7855b0fda 0x2c40b881f0c7e) (w 0x2de0088007102a 0x4cc0b2414f86aa 0x2542e7413389ea 0x2a5c181824d0da2)) (q (w 0xccc119409585be 0x67404a82170c9a 0xc54007852b02f2 0x206c64b87511ab2) (w 0x5fc17988d9082e 0x156c411860f016e 0x9dc0a7876f02e2 0x1c40b881f0016)))) (q (q (q (w 0x25600380b70276 0x1ab40668ce30d79 0x5fc24a817505fe 0x156c13b8d5902e2) (w 0x53c3b78095019b 0x4440a8817016e 0x2c40d87ed103e 0xc449d4007800e)) (q (w 0xce2005c3d505fe 0x1122008c6230062 0x2de216809586a6 0x4ee22484bd06a5) (w 0xfa0a7c26d1671 0xb0201fc14f04ce 0x1a2a025c00f0096 0x2b440034159834e))) (q (q (w 0x5d61f7801a82cb 0x1ca20b2c4fb02c9 0x6920cec0e701e6 0x1fec32541a18342) (w 0x13e406541a58c8a 0x16442c989630036 0xc4431b4227801e 0x190c34d42298bce)) (q (w 0x622115c8cd0786 0x5f43944189801e 0x74402b847e8467 0xb0416184db0646) (w 0x15e2f385e9188e 0x16211cc5ad0289 0xb9c331860f0f46 0x9040fe8b9c80b3))))) (q (q (q (q (w 0xde40e2830684a7 0x28a4108820703c6 0x13ec30781790196 0xb5c108c00f064e) (w 0x98e129886904bb 0x84433082950eb9 0x94c434860f09f6 0x84625a8263062a)) (q (w 0x1dc19b823b0c95 0x94c404823b8166 0x118401384bd096e 0x98e0b880dd0422) (w 0x85c06580371541 0x104c20d86990eba 0x3c4048461004e 0xa5405989d8852b))) (q (q (w 0xc5c18c82531012 0x9c25e84b704c6 0x8460b8821108c2 0x98e12981270ef9) (w 0x94c43042118422 0x12dc11d42118422 0xb45c2423b897a 0x31e2016c921054e)) (q (w 0x12d412e42958de6 0x183c09e425d90c2 0x2cba09ec00f09f6 0x13ec09e8379038a) (w 0x8442a9825d062a 0x9760078c5c827b 0x6f455082eb0b6d 0x3c4b188f918ae)))) (q (q (q (w 0x98c06e823b062a 0x12d409e88690cce 0x202442a82110aa6 0x126417c413d90c2) (w 0x1df40b1848912c6 0x5cc0b887870eba 0x3c1088553027a 0x58e0078058827b)) (q (w 0x84625e84b70529 0x4f60f682530279 0x16600780591049 0x208209ec2530279) (w 0x219c25f805180a2 0x1034105423b827a 0x12a131c4b50417 0x12e00681fd064e))) (q (q (w 0x22da14ac1fd05e1 0x14f423c847d0bd6 0x220400d429b801e 0x1fc14d42b3939a) (w 0x2c9c4648cf1077e 0x12fc2438241104a 0x7f42ff429b84c6 0xa6c161c63f0cca)) (q (w 0x4f411d8241090e 0xf742f582b28537 0x69c1d585290a4a 0x33c41df807f06be) (w 0x90425a8ae11192 0x121c161886b090e 0x8ec09e829b0482 0x85414982c0827b)))))) (q (q (q (q (q (w 0x14211dc00f046e 0xbf439940518c36 0x12fc0b886730527 0x7e214dc4b5027a) (w 0x12fc028829b0416 0x2aa400d4051896a 0x145c2af83290a7e 0x96c47c866706f2)) (q (w 0x219c4258ccf0c0a 0x7e600784b500a2 0x27742bb8a751665 0x3c307817114c6) (w 0x14443384b509f6 0x6e4434855704ee 0x240fc882110c2 0x7e642a8809027a))) (q (q (w 0x1444338bf71041 0xefa14dc1f90efa 0x299a159c711105a 0xd5c2c882070362) (w 0x199c416801b11f2 0x258c10781770932 0x219c09e84b50912 0xa6c0fc877d00a2)) (q (w 0xdc0ba41f9801e 0x2fd43ab821102eb 0x83e42287f902e2 0x11f423c83bd0f95) (w 0x121c2b4820f09b6 0x83e007800d12c6 0x83c3ba817702a9 0x19cc14c8163109e)))) (q (q (q (w 0x14442684b51092 0x6a0aac1f9001a 0x3c4b180370182 0x30434d87508183) (w 0x8463398822841f 0x83a02cc67300b1 0x207c51a8557065e 0x1184108805904c6)) (q (w 0x14409e800d096a 0x14c202cc15503f2 0x344570817719e2 0x19942fd420f8916) (w 0x1a5c245820f0c7e 0x25942f68a82841f 0x1264298801b025e 0x122c2b4896302ee))) (q (q (w 0x34425a81630f02 0x4da108c20f01ba 0x1ce406e84870182 0x84410785570b3a) (w 0x4dc5f3877a826f 0xa9423c413781ba 0xcf4570832708fa 0x1d82107c86b001a)) (q (w 0x121c0b180c11b8e 0x8440b187808423 0x17945a281b082c7 0xd5c2c889650a52) (w 0x15a424c882d0036 0x58c245896302ee 0x58e09b84b5041e 0x6e43bf82d316c9))))) (q (q (q (q (w 0x9c31f880d0cca 0x30409c41b188c2 0x6c42ce8557090e 0x58c23080270372) (w 0x58c2ab84650e72 0x30624380c082c7 0x1dea0d8cc810eb6 0x58c43181b10e72)) (q (w 0x14409e8059026e 0x205a028c15503f2 0x16602884b50416 0x1d5209bc4871759) (w 0x4f63b980c11b8e 0x8d20aac1df0c52 0x121c0aa41638622 0x55602880590e72))) (q (q (w 0x4de31f8665026d 0x210c0dcc4fb04ad 0x1d540068179026e 0x4de3b986291b8e) (w 0x77e31f86650529 0x77c42184fb0095 0x14402c8155026e 0x69c2b1404b8e72)) (q (w 0x21c09440598482 0x8f40de823a8253 0x6a09bc977058a 0x12c41f4155811e) (w 0x8bc4b7404b80a2 0x69e20b869880a3 0x1141fe8afb0219 0x5c408e887118f2)))) (q (q (q (w 0x104418741df81ba 0x16c50185110eba 0x37402584fb023a 0x20840ef800f10d2) (w 0x12c23088610012 0x20fc3be817110aa 0x23412f8d5a83bf 0x103c33a8167016a)) (q (w 0x2a843e5809d0842 0x258c00781790fde 0x219c08e805b006e 0x374640875d13a6) (w 0x20840ef883f02e2 0xefa04ec77d0012 0x27d44838b3d05aa 0x6a05ac4810866))) (q (q (w 0x1fc0d641df9846 0x7e60078214835b 0xc12105c00f0611 0x3c3e5420f801e) (w 0x85600782368423 0x23e2117c00f0c99 0x3c0654235801e 0x8de00786308197)) (q (w 0x14a11ec00f0691 0x3c1dc4053801e 0x97e00788de84af 0xb8a012c00f0049) (w 0x3c03e4263801e 0x3e007813280fb 0x392099c1f30341 0x13ec19388ef0bce))))))) (q (q (q (q (q (q (w 0x73429740e58912 0x2c6c3f780e704be 0x12644b18123105a 0x2720d0c48902ee) (w 0x31c4054127824e 0x1d7214ac071023e 0xbf407a893b02e6 0x68409188671986)) (q (w 0x20b41c487ef052a 0x49c0bb84991846 0x274244883f0cce 0x39409341a190c2) (w 0x7e2072c09d0342 0x146028820b113e 0x13e423f82290195 0x89c0c4837506fe))) (q (q (w 0x12241d081a0824f 0x2760728379013a 0x6e2072c4df0ed5 0x10041ff416b82d6) (w 0x1ad41c1815d0422 0x10cc4a1835b0ce6 0x94c04e415d890e 0x320406087568313)) (q (w 0x343ba881901ba 0x167464f84b28343 0x8a606080e08423 0xc542ce85d71121) (w 0x84413b85570672 0x155c1148339062a 0x15a4332815d0342 0x68613b8487175a)))) (q (q (q (w 0x57440f85030361 0x121c5d685690cca 0x2740c481a10ef6 0x320406087608343) (w 0x19940ae882501ba 0x1e042438bad0ad2 0x30604e81890342 0x2eb433282db0279)) (q (w 0x30404e8189090e 0x2102060c0c10ee6 0xd443af413d889a 0x57641180dd1902) (w 0xcfc0ae89d30525 0x121c0068bad0cc6 0x198c09e415d82e2 0x5742438bad05b6))) (q (q (w 0x198c0b5806e827b 0x4f40068487175a 0x27402581890182 0x2132025c09d17ce) (w 0x59a04ec81913a6 0x2430840c183ea 0xb209ec04b10ce 0x33a016c0dd05fa)) (q (w 0xf2067c2ad1582 0x274c0f6403d9582 0x4f641f877d027a 0x48a0aec4d5046d) (w 0x22744fa80f71a46 0x3e2091c1771042 0x12c418812305b2 0xd5c0574123827a))))) (q (q (q (q (w 0x5ec047842301ea 0x8c4068875d0106 0xc9c13e8177089a 0x208407c84bf05fa) (w 0x48c09e88610012 0x2641f804b1062 0x1dea057c0b10efd 0x244c41141238162)) (q (w 0x4f612081fd0102 0x1e9433c80630b01 0x45c409810901d6 0xee01d883280c7) (w 0x123426a83b703e1 0x6a0b3c00901d7 0x204004416b8842 0x1444208820282f7))) (q (q (w 0x12341ad84a707be 0x18c0898c408313 0x2ee413b855702e2 0x5ea031c4e315ce) (w 0x26cc0f8411382ce 0x6220d0c33d02cf 0x62625a84d30ad2 0x44c00481710342)) (q (w 0x3ac42041a182f6 0x6860bd81a10012 0x2be0d08113015d 0x1d4409b81630429) (w 0x4f40a584e317ea 0x205c41181fd0482 0x2401d80f9015e 0x28c3c941138096)))) (q (q (q (w 0x22c31580248147 0x960a586630146 0x205c089817103de 0x2bc411800d017e) (w 0x12c004803b01f2 0x28c03180248147 0x3405f81710226 0x3e405788171046)) (q (w 0x9602580090076 0x208c0128be706c9 0x2401d80f9015e 0x20440f40258096) (w 0x94025803b01f2 0x3ac43140638012 0x9403180f9103e 0x9602580090076))) (q (q (w 0xee03f8073077d 0x59a031c3770c4d 0x1fe246861b0312 0x2060bd898f0049) (w 0x59c26980ef094d 0x5ec040848d0c36 0x22040c009004a 0x20f40b8802500fe)) (q (w 0x38203fc17b0102 0x129c1ef898d0e76 0xd6c0b3862709a6 0x5ec058848d0c36) (w 0x1fc09180250012 0x20941d4884280ff 0x28e1c788268103 0xbb204ec09d106d)))))) (q (q (q (q (q (w 0x285202cc97700b2 0x2be30184c318ea 0x8c43a881dd0265 0x7f403d81bd0476) (w 0x1fc4e9858100b6 0x24120802505fa 0x20940d682ec80b7 0x7f402d80d109c6)) (q (w 0x1fc02580a30c36 0x2fe012800913a6 0x2fc24a8d990209 0x16c06980d902e2) (w 0x186c04e881b0fda 0x1fc02580a3001a 0x24ec004802513a6 0x16e01282fd02e2))) (q (q (w 0x2419381fd00b1 0x8401640599086 0x26fc25d84c30c06 0xb60f58ad68043) (w 0x12ec2618b851241 0x155c071802d0f1a 0x12ec010805904ee 0x18a421489bf0986)) (q (w 0x16c3fa8839102e 0x12c08780a3013a 0x1fc30d8009001a 0x22006c02505fa) (w 0x92010c07f0e5e 0xafc01080090e4a 0x2a42006c00d0096 0xf02010c4db0a0a)))) (q (q (q (w 0x24006883d17ce 0x2603f80250c36 0x1f5a006c3170289 0x86c50b40258352) (w 0x168c2728644805b 0x16633381268097 0x1fb202dc5bf1099 0x2c4c311407f8a2a)) (q (w 0x21fc47482a6813b 0x14dc02785388147 0x1ae413585c1017f 0x52070c5df0346) (w 0x7dc6b68da707ae 0x5617e83fb125e 0x20a2071cc8b1409 0x20ca075c84f02ca))) (q (q (w 0x221a077c86b02ca 0x118402d8105838a 0xf5c00641138012 0x15d46518838801b) (w 0x49e0b288428247 0xc646ac4133904e 0x59442e40bd817a 0x59440841379056)) (q (w 0x1b5c420413d8fe2 0xc042be894c828b 0xa8c2ef8a9882cf 0x1fcc19a417b8fae) (w 0xa042ea418984ce 0x40c41b41a18cfe 0x6f608680228363 0x77608b80450239))))) (q (q (q (q (w 0x7b641a87b31049 0x9ec4ce841b0261 0x4740ee81c88263 0x323451a41c9822e) (w 0x40e2cd810300b6 0x19fc059812d0b99 0x1732096cd830d8a 0x40c09684171b22)) (q (w 0x72406880dd0012 0x31e434383fd0262 0x166c0d8410382e2 0xde40e2854e83df) (w 0xa420f8c82703c6 0x1860e4810d00c2 0x47408b83fd0d0e 0x209a0fac6a703ba))) (q (q (w 0x1eaa0fbc817159e 0x127c27583ad07e6 0x7d40d284db03ee 0x1b0c4e1871d03de) (w 0x40c41b80770d8a 0x6c608181b0834b 0xbcc1958a0f17c9 0x223446d82090c96)) (q (w 0x205c26d840b0c96 0x1a9c2cd884103ee 0x360c35d89c30da6 0x37406c81b10b36) (w 0x40e0818837034a 0x13543a981c1046d 0x30a40e441a5992e 0x1b0c1fe86871626)))) (q (q (q (w 0x70603b81b182e2 0x2f5c02180030379 0xb1c4f88285077e 0x71428b82e113ce) (w 0x7c40fb881709fe 0x11041108842837b 0x1a9c0e081bd0393 0x1dc36189c307fa)) (q (w 0x6f6004810301d6 0x7061708181077d 0x59430781a5104d 0x34406e81ed000e) (w 0x40c07580ef037a 0x356413441038012 0xc642e981eb1736 0x9ac36785a500ce))) (q (q (w 0x1c0b28716834b 0x160c33d863b0cce 0x173c0e289e7058e 0x5fc18a824d05e6) (w 0x9ac00485f31ab2 0x205c6ca8826837b 0x2407781bd0392 0x2408181a501d6)) (q (w 0x17b45c18bec8207 0x7142a6854f165e 0x212441781e306f2 0x1a645918aea837b) (w 0x18fc0de41c98d52 0x59443241bd8206 0x6f40f6c82f03d7 0x40e01381030012)))))))) (q (q (q (q (q (q (q (w 0x1fc428a8aff0fd9 0x2cc4c141bd8ff2 0x2ce5468cbd0de6 0x212463c8d951032) (w 0x6f4426883702e2 0x3aa0f7c027061a 0x7be00481ef061a 0x7c628b85330381)) (q (w 0x154c06d881509aa 0x20cc41481bd0206 0x40e0f7882703de 0x16c0f181130289) (w 0x189a089c00908c2 0x78c28b81f1176a 0x2ed42d7865a837b 0x11840de831a83df))) (q (q (w 0xb3c02d811310d6 0x40e004810308c2 0x34406e87b31031 0xbec0bf883683e3) (w 0x7d642681f1095e 0x9842f68215058d 0xde40f18217038a 0x1420fac10303ea)) (q (w 0x27d41df80890202 0x644263408982f2 0x37449082a7069e 0x2145608089102a) (w 0xbec10b8c6f0ea6 0x7d402d81030176 0x6f443541018012 0x404419831b0226)))) (q (q (q (w 0x40600481f500b6 0x4ea081c4f91921 0x43415781138186 0x20641fe86e3008a) (w 0xc842e88117023a 0x7c441b81711b2a 0x118401381010ff2 0x5ae211816a8277)) (q (w 0x321c28680951989 0x178c30486410a1e 0x30c0ea81851ab2 0x11401582890026) (w 0x92c2e88117023a 0x5c4190870f0dc6 0x242ad86e4808b 0xac02f881f030b))) (q (q (w 0x5c402280dd01a6 0x2bfc03f8461004e 0x772015c13b0202 0x21f4151899f065a) (w 0x13ac60085e1085a 0x6840ca83ad075e 0x1c1438c86b30376 0x9dc0d286c31386)) (q (w 0x1dc6e380270ab6 0x205c41e81958012 0x6ee57f807f08c2 0x6ec0dec0dd102d) (w 0x40409d8aff0056 0x1d842f980588057 0x240b280dd1b8e 0x5940758aff104a))))) (q (q (q (q (w 0x404015800908c2 0x2bfc0bf81bc8057 0x4ec17d826d1b36 0xa9a02cc02b0202) (w 0xbec57f882501ba 0x594230805901d6 0x40401581930012 0x366c0ca88628057)) (q (w 0x2bfc41180dd008a 0x203442c884d01de 0x40400484610056 0x17c0c2882e8057) (w 0xc842e880d30cf2 0x1fc44158171008a 0x16c05d8101104e 0x1d4a022c0090056))) (q (q (w 0xbcc38b8065007a 0x20d4003893b023a 0x1bb202cc1710012 0xbcc38b829f007a) (w 0x1c0b8893b00b2 0x209c004855b106a 0x40402280bb105e 0xf6004802b00b6)) (q (w 0x138c0b8843104fd 0x20340808145008b 0xac01e883310b2 0x138437d40598012) (w 0x2fd45018b7501e2 0x20343af816f14be 0x156c015803d1066 0x33a032c1010012)))) (q (q (q (w 0x21ac032893b05e6 0xf418d817100b2 0x24015810100b6 0x20cc0a2803d10c6) (w 0xae004802b007a 0x18201ec0ab004d 0x270c34383fd0d4e 0x45c08e81dd0d86)) (q (w 0x1660b8807712ce 0x854028810302a9 0x2140bc816b0552 0x1643a880d112c6) (w 0x15540d280b30262 0x1fc230817118f2 0x37440f40518012 0x14406d881e80c3))) (q (q (w 0xf42308d9500fe 0x2092028c0090056 0x14409e8d9500d2 0x5c4004846102ca) (w 0x574103808880a3 0x4c433c87530086 0x2401787f118f2 0x34406c80d3105e)) (q (w 0xec0b880bd00b2 0xac4004802f13ea 0x162032c009005e 0x129202cc81501ba) (w 0x138c38081bf03f6 0x5c405e805901f2 0x166004806500fe 0x1a603f80db1029)))))) (q (q (q (q (q (w 0x138c380810b037d 0x1fc02c806901f2 0x144015817100ca 0x20aa02cc009007a) (w 0x8fc12e40658156 0x259c41a860f0362 0xbc26a817100ee 0x5ac2d540698012)) (q (w 0x1e441df85ef086a 0x6040b181591762 0x21426a81f306b6 0x325c3a9806901a2) (w 0x2401788350c1e 0x194017882f0aaa 0x1c0a540698012 0x14402c80690113))) (q (q (w 0x4b2028c02b0012 0x24ec45582fb082e 0x242ac82770b3a 0x1564009818c80b3) (w 0x89c33d40138012 0xc54160875b0cce 0x5ec0ea82f30672 0x17cc6e38117023a)) (q (w 0x64c004855902e2 0x1640098d9500c2 0x2c3c31f85f303a6 0x144015803d02e2) (w 0x365403f40138012 0x16441740138026 0xf40b88b0f008a 0x2843f840598012)))) (q (q (q (w 0xac004801300b2 0x241c119401380a2 0x166219848108d6 0x12f425b81751709) (w 0x30c06b89630892 0x371c0ee8a870ec2 0x16441280dd10e2 0x14ac2308165026e)) (q (w 0x16600481710ba2 0xbd4589824d063d 0x24ec19c82f305f6 0xbc26a882f04ee) (w 0x17cc02c80650112 0x166004855902e2 0x4c02c80a10279 0x242f9805103a6))) (q (q (w 0xc6424d40138056 0x1462ac85a9036a 0x2fc62985a706dd 0x408680230bbe) (w 0x1b0c37783fd0006 0x9c03b86bb0d62 0x2a64023853a8003 0xa2433c80038092)) (q (w 0x1a8c0008bd70bbe 0x1dc01386c30cee 0x2a1c66e81188003 0x177c14481970006) (w 0xbec0b682a3054e 0xb6c230800112ce 0x1c52000c02b0026 0xfdc28384eb0dd6))))) (q (q (q (q (w 0x192c2eb86090a6e 0x42d483190c8e 0x1714015801308c2 0x4aa000c0130012) (w 0xac00480010026 0x11ac0be83be8003 0x205c2408433120e 0xf440d040038a56)) (q (w 0x9dc2ce885b1156 0x1b0c382883d0ab2 0x3746e386fd1b36 0x24028803d0006) (w 0x17cc00081d30b8a 0x2401580130fea 0x2409385c48003 0x208a000c0130002))) (q (q (w 0x218a001c001016a 0x5c438081bf03f6 0x20cc2718859101a 0xe01580010006) (w 0x72c000880d01b5 0x44c33c40138006 0xc840ee86e3055e 0x4c0b8887115ba)) (q (w 0x2164406800301ba 0xe00088410002 0x5e40568097077d 0x19e4132875f003e) (w 0x2c4c3618d59041a 0x21ac00389f5064e 0x259c03b8859101a 0x5c408b810703ba)))) (q (q (q (w 0x1d8a009c00901de 0x35642c1899103e6 0x7e2d0826b0b9e 0xec29584430026) (w 0x24435800713ea 0x244361401390c6 0x6b41df80430cf2 0x3640688859101a)) (q (w 0x9cc0bf402381a6 0x7c011403b85f6 0x2429584430076 0x1c4fa801310c6) (w 0xac000800310d6 0x4e00088410012 0x2a9c1df806d0131 0x2d2407a83be803f))) (q (q (w 0x5e424786270036 0x320415c875f05e6 0x2400389f504e2 0x1aa449d88628047) (w 0x25cc0bf403b90b2 0x19e401d81b504ce 0x2acc2e8802301a6 0x17cc193817103a6)) (q (w 0x14ac4358443101a 0xc077802b0026 0x442080010012 0xe00388248003) (w 0x6a009c0290331 0x2f4a011c1ef04e2 0xae2c1802983e6 0x17403f80b50fe1))))))) (q (q (q (q (q (q (w 0x644015403b8e0e 0xc6958d390057 0x90c01d8b130012 0x261c383817f0432) (w 0x417e817113a6 0x2ee4091805c807b 0x1262608634808f 0x178a009c7070025)) (q (w 0x181c0098343068a 0x8641218b13050e 0x5c44c3870702fe 0x401e804705fa) (w 0xefc0f285aa8027 0x11740c08c7f0bde 0x4241b8403d86b6 0x139c217811108d2))) (q (q (w 0x37c05140518762 0x1c3c02884c501ba 0x84c17785850dde 0x180c0d4892f1ada) (w 0xba2028c70705fa 0x189c1ef8179011e 0x2b040b580230552 0xc9c0538085055a)) (q (w 0x19a43aa81e3000e 0x17cc02888371086 0xbf40048baf0c36 0x1c1c23280c88047) (w 0xa8a028c0090aaa 0x25ac03b816701c2 0x242aa870705fa 0xf403183be80b3)))) (q (q (q (w 0x7cc1ad81ad074a 0x9c44fa808502d6 0x3444218755064e 0x874028800300b2) (w 0x245d7861b0046 0x4009883d05fa 0x4c16d88268047 0x6a405140598046)) (q (w 0xbf406f8167004e 0x209c05a881680c3 0x8c000801300c2 0x4c011813300b2) (w 0x9dc1a640138012 0x6a41458b5d0ab6 0x130c0b3802700ee 0x2406e8515089a))) (q (q (w 0x2d4413402385fa 0x160c15e403b8076 0x34ac69c84b50322 0x8c40b40598952) (w 0x1fc013805d0076 0x8e00080130076 0x294012c2fd0049 0x5201dc60305de)) (q (w 0xbf4028893b022a 0x20f200ac0090ab6 0x48c00a4047808e 0x11c091803b182a) (w 0x30540918045182a 0x5600980010046 0x4cc4c781ed0011 0x5400980010012))))) (q (q (q (q (w 0xee17e80e28047 0x20f404f8171007d 0x4c000861b100a 0x20201fc8510046) (w 0x272022c009000e 0x45402c81db048e 0x74c1ad803b01a2 0xbf413b893b140a)) (q (w 0x1141ea855b0be6 0xfc0048023002a 0x7a009c0010026 0x1c1c009401582d6) (w 0x4e3bd80018002 0x19c2ed8075009d 0x136c44482ab142a 0x2140b582a90196))) (q (q (w 0x167434d8d830e86 0x258c18687750292 0x2d43b78aa30efe 0x1dc40b287810eee) (w 0x43b980130012 0x8e0008772803f 0xf9c0e0807306f9 0xd6c290874703ca)) (q (w 0xee0f1861b0a2e 0xec00381050f01 0x7c011800103c6 0xac172403b8012) (w 0x6b401e84b50d56 0x186c17e86c901a2 0x1dbc1ad81f301aa 0x7c01d8775043a)))) (q (q (q (w 0xae000877b0012 0xac01dc0f90591 0x7e0048001003e 0xcc0cf8d4f077d) (w 0x100c0e7840b0272 0x333c30280c50b36 0x59401183790abe 0x24009855b0002)) (q (w 0x1bcc109402b803e 0x28542ce84df1a26 0x180c025802b0eea 0x4c2ad87770126) (w 0x5943c08023003e 0x392019c0010012 0x105c20986af04c6 0x9dc60881d310b6))) (q (q (w 0x156c01180930be6 0x1dd42ce8033003e 0x5943c080130056 0x43b880010012) (w 0xd6c2dd85208057 0x1dbc66d855f0a2e 0xec00f801303c2 0xce00480010056)) (q (w 0xfe4589836d0311 0x840688ce300b2 0xbf4334806f0346 0x1ddc2f982770c46) (w 0x1e0406a83d50c36 0x1dd41ad80231942 0x1dbc01d855b0066 0x24009802b03c2)))))) (q (q (q (q (q (w 0x2c4000c001003e 0x7e09480008027 0x21c12281c500f5 0x21da010c1e30002) (w 0x2694271839911c2 0x122424c81de8047 0x213c10e88648057 0x840098041104a)) (q (w 0x8c40c40338012 0x28941b181208047 0x24bc26084b902ee 0x138c011808705fa) (w 0x4c010810f0126 0xcc3018001048a 0x1292011c00100d6 0x412284e30316))) (q (q (w 0xc6c010805b0066 0x171400480130046 0x4c00480230636 0xbf442f88268047) (w 0x10441a8603102a 0x8c00480210026 0x20bc614814c8043 0xc5410a839b0552)) (q (w 0xefc0e182c500f6 0x21c682812101ce 0xc6c0118177003e 0x401082450026) (w 0x200fc023104e 0x72200fc01f0402 0x31c11e402185f6 0x40bb882d0e22)))) (q (q (q (w 0x82c045863a8047 0xf6c3af40339046 0x1044287866702e6 0xcc224834f0746) (w 0x17bc21384db0662 0x3d453d81cd004a 0x10c0388907118e 0x39c079825704be)) (q (w 0x59408780930be6 0x126423080270012 0x3446cd80010056 0xce0098023003e) (w 0xcc426b820b0c75 0x73401285ef1082 0x97c021890714f6 0x39c0798b53023e))) (q (q (w 0x9c0878093078e 0x366c000802b08c2 0xcc011801f01a2 0xbcc62180ee804b) (w 0x5cc19d80390a1a 0x3d426d876104ea 0x47c4638a7b039a 0x494412825f0036)) (q (w 0x3dc07380f317f2 0x43c049819d02ee 0x240b28461003e 0x210c01180011846) (w 0x12240048165004a 0x23f402440238002 0x222c4ae883b009a 0x5c11c85e10512))))) (q (q (q (q (w 0x35b401a83170972 0x345465184e3125e 0x43c04984c90c06 0x5e17e801f0002) (w 0x2052012c023105d 0x2cb2019c0230026 0x2c3c17a8021097a 0x24c0b98187151a)) (q (w 0x4035801f021e 0x12ac1df40218046 0x57c28f812f0802 0xc8c04d824f0196) (w 0xd60008023040e 0x107c33a822d1ab5 0x20c01a823506ea 0x199c00f8001006e))) (q (q (w 0x5dc0a680090be6 0x2240038021006b 0xcc220882b0012 0x8600080231066) (w 0x1c40a8aa31069 0x4004806b0026 0x207a010c0230042 0x2401080050026)) (q (w 0x1ac11580348067 0x1c41280230002 0x8400280131046 0xce00f80330012) (w 0x8c000801700d5 0x4c40d8007104a 0xcc0048021000a 0xc6c2ad84a4802f)))) (q (q (q (w 0x2400f80230026 0x5c2ad8025002e 0x207a010c009003e 0x4c00f80170ab6) (w 0x5c2a981e90012 0x8c000806b0042 0x4185886e8003 0x40f388328013)) (q (w 0x71c60581be8027 0x16c22188630b3a 0x203422084e3052e 0x2c43bf817110b2) (w 0x4e000801308c2 0x187200bc0010921 0x40c881d70366 0x24ec13b82f30446))) (q (q (w 0xa3422180170492 0x4c4358863052e 0x4058877f02e2 0x17cc07e40139082) (w 0x173200bc63f0002 0x5442cd853716fe 0x30ac3a98791010a 0x20bc2aa8017106a)) (q (w 0x17942898827005e 0x24e42c185930b22 0xd6c0f9802917a2 0x4c01780b5031e) (w 0x7cc03e401f8002 0x46c124828d031e 0x2fe41c140218002 0x4c33985fd0902))))))))) (q (q (q (q (q (q (q (w 0x5c00940238002 0x146c2d583be802f 0x60400482b7035e 0xd6c14684d508aa) (w 0xc5446c84110002 0x9dc49d8d5905e6 0x20d4307855b02e2 0x7c4178017005e)) (q (w 0x2c4009802f0ee2 0xbc01188270046 0x4e000801d0026 0x23d4004828f08bd) (w 0x426a84550616 0x426a8455111e 0x17ac22a845a8013 0xd6c2b4805303ca))) (q (q (w 0x4009833d002f 0x4c2468008803f 0xf440b04009803e 0xe1c0e180208027) (w 0x7e00082490626 0x86000815b0ee1 0x115449d82dd03ad 0xb1c0d9803104ee)) (q (w 0x2406a828d003e 0x8fc117401f8002 0x1dec05c801e8047 0xc4a00fc0010162) (w 0x96000824908aa 0x2da400580ed1b61 0x1fc4414803117fe 0xa5c0048c8d104e)))) (q (q (q (w 0xa60008455004e 0x4417b80231625 0x9dc00588351276 0x15040148c8d0062) (w 0x51c01380250012 0x8e0008455051a 0xa66518af50285 0xbe000828d0505)) (q (w 0x99452981790029 0x6bc15b82f302fe 0x8bc053802f077e 0xa44fa821510ca) (w 0x51c14b8849100a 0xc40a78455051a 0x2c4a014c0010012 0xd043fc8bb90306))) (q (q (w 0x24ec066801105ee 0x1adc334802904ee 0xc40a782970c36 0x7c01280230012) (w 0x32441e401f8002 0x75a014c83708ca 0xbdc15b81910eca 0x9dc49d801105e6)) (q (w 0x7c35b8029107a 0xa3414b8031029e 0x11540048023004a 0x1564424401f8002) (w 0xa5c012801f0ab6 0x76000801d0002 0x74004861b002d 0x2600e848d0002))))) (q (q (q (q (w 0xfa40bb83bb0565 0x4a00bc0010912 0x2bcc286851109be 0x7600080788027) (w 0x8ba00fc06d05a1 0x2341bb8a5d04aa 0x7c07a80fb0036 0x6e00081790032)) (q (w 0x6c1a3801d077d 0x40bc8019002a 0x6600083ba802b 0x136c007816b0029) (w 0x12fc687850d01a2 0xada007c0010852 0x414640158002 0x7e000819a8037))) (q (q (w 0xd62011c001035d 0x415a40258002 0xbe000820e8053 0x2a5a019c00106a9) (w 0x42de40358002 0xe60008612806f 0x7fa01dc0010c31 0x4117403d8002)) (q (w 0x1060008296807f 0xb2a021c00101d1 0x416640458002 0x12e00083e8808f) (w 0x3fa026c001068d 0x4018404f8002 0x14600082488063 0xc4a029c0010235)))) (q (q (q (w 0x40d540598002 0x176000814680b7 0x2082000c0010c19 0x4cc41f40038006) (w 0x20c4003883480c3 0x1df4003878080c7 0x161463a8a2a80cb 0x2440f40678c42)) (q (w 0x13419182ba80d3 0x14c0288059005e 0x216c0168278805f 0x24ec5878d831156) (w 0xbc2ab82770062 0x2084001802d8b3a 0x104004881900d2 0x1460238b9e809b))) (q (q (w 0x4c4bd404d809a 0x53c36280490027 0x180c3f688171aee 0x2440c8af5161e) (w 0x9c01780310082 0x24026800308c2 0x369c59188168093 0x2ffc0058b691a26)) (q (w 0x156430180490b3a 0x9c01788210006 0x2440c87ed08c2 0x126028804d0082) (w 0x15c10585910c6d 0x1dec02280390056 0xbc31f80410cce 0x136c065402b8086)))))) (q (q (q (q (q (w 0x12f405b403980b6 0x1b8c13782af0cf2 0xd041a2853a8087 0x1a9c02f803c809b) (w 0x9b458689c30086 0x1242308027005e 0x87c0218da6807b 0xcec0ed81d700be)) (q (w 0xb1c0d9804d007a 0x9c00d8315062e 0x12456e8b0f08c2 0x13601785590062) (w 0x2c3401e81b70085 0x1242308027005e 0xf401c8ae8807b 0x3564132880514a6))) (q (q (w 0x12456e8b0f009a 0xac01785590062 0xd2015c83d10c6 0xe618b8461004e) (w 0xae020802b1091 0xefc1988b0b03f1 0x218201ec01b0032 0x218423081ed0056)) (q (w 0x75c10f80388057 0xce418a82c70366 0x6c2ad833b161e 0xe601782770062) (w 0xec3be8d6b005d 0x743ae4043907e 0x87c01e89af009e 0x11840138035042e)))) (q (q (q (w 0x104425855710ce 0xc5401d877d005e 0x219c02183170632 0x24ec179802b0072) (w 0x76015802f0062 0x16840d9862d1625 0x6c65e8225058e 0x4f402080eb004e)) (q (w 0xb7c017855b08c2 0x19456e8061062a 0xcec19c83150002 0x12423080310012) (w 0x74017802b04ee 0x5a40a0825c8057 0x6e445f8c6904b6 0x6c1938c3509f6))) (q (q (w 0x21a4307802f0082 0x760158867003a 0x4e30184bf0025 0xa6022804b0051) (w 0x1240a780130ee6 0xae049802f0062 0x247c0008a8d0ee5 0x441a681d9062a)) (q (w 0x24c01582770ab6 0x2bd40a78461004e 0xbc0188049161e 0x465d580128003) (w 0xabc21684c30129 0x1b643d7826f0cf2 0xbc02087f5106e 0x1ed459189ea8027))))) (q (q (q (q (w 0x2b7400f80131756 0x1b0c35386df0002 0x53c57a8b0f1386 0x12423080270062) (w 0x740f58001805e 0x64418e80a88027 0x75c1f885dd0a26 0x6d43f9813502a6)) (q (w 0xce417b8b130542 0x53c00982771276 0x4f42ac801700ca 0x104004800101d6) (w 0x11840138031005e 0x302000c049003a 0x4430401382f2 0x139426f81a6803f))) (q (q (w 0x12fc4f585d3189e 0xc5c3018809107e 0x16742ab83390632 0xc4017801f04ee) (w 0x740248461004e 0x7602080011096 0xc9c61a84fb0181 0x6c13a875d02f2)) (q (w 0x74434802f0082 0x5c3be8d590002 0x17200bc001107e 0x74401f805508ee) (w 0x7e01780410036 0x5a4011813f0029 0xcc412c83bf08ee 0x30d414e8019003e)))) (q (q (q (w 0x13ec00984fb0036 0x6c00b8315186a 0x74434802f0082 0xdc10a40018002) (w 0x1440004013804a 0x213c10288688003 0x24001802f0082 0x4e0238012802b)) (q (w 0x3200bc001105d 0xcdc497826704da 0xc6c0ab833b1ada 0x1dbc00180450076) (w 0xc4017801b0012 0x8143be400d8002 0xa401780410eea 0x1b62006c017001a))) (q (q (w 0xc4002814f0022 0x5c03480f9005e 0x140e5883e800b 0x1600b8069001a) (w 0x1400a800710c1 0x1600980170012 0x161448f8add04a1 0x369c37b834d0dc6)) (q (w 0xb400582f70632 0x155c19d83390b3a 0x1fc4414883100c6 0x240108815004e) (w 0x9dc00080310082 0xb2000c02f000a 0xbc00285570192 0x1fb440c88210006))))))) (q (q (w 0x402080091036 0x265c05780668007 0x180c19c8319062e 0x3e413b80310b3a) (w 0x78442588551012 0x1402080010006 0x3c3ae4007805e 0x3e401886490836)) (q (w 0x1c00a80330efa 0xc017800503c2 0xc0f0883f0002 0x4c000802f000a) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h15 h28 h32 h44 h58 h59 h64 h75 h78 h79 h91 h96 h100 h112 h114 h120 h122 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2610774 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4093,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1052 21),(R u101 Z1986 101),Z3105⟩,⟨Z184,Z1220,(R u100 Z2251 100),Z3351⟩,⟨(R u78 Z503 78),Z1518,Z2437,Z3691⟩,⟨(R u21 (R u1 Z836 1) 21),Z1809,(R u101 (R u85 Z2746 85) 101),Z3939⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4121,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1083 21),(R u100 Z2044 100),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z344 79),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2290 37),Z3475⟩,⟨(R Z612 u75 75),(R u79 Z1595 79),(R (R u114 Z2588 114) u122 122),Z3769⟩,⟨(R u114 Z922 114),(R u100 Z1865 100),Z2813,Z4004⟩⟩,⟨⟨⟨Z87,(R Z4139 u112 112),Z87,Z87⟩,(R u21 Z1130 21),Z2117,Z3227⟩,⟨(R u1 Z420 1),(R (R u91 (R Z1390 u75 75) 91) u123 123),Z2343,Z3522⟩,⟨(R u78 Z701 78),(R u37 (R u1 Z1672 1) 37),Z2627,Z3870⟩,⟨Z969,(R u101 Z1895 101),Z2863,Z4023⟩⟩,⟨⟨⟨Z152,(R Z4162 u120 120),Z152,Z152⟩,(R u85 Z1171 85),Z2170,(R Z3263 u123 123)⟩,⟨(R Z480 u14 14),(R u21 Z1452 21),Z2387,Z3637⟩,⟨(R u79 (R Z772 u75 75) 79),(R u114 Z1755 114),(R u114 Z2677 114),Z3917⟩,⟨Z1017,(R u101 Z1936 101),(R u57 Z2928 57),Z4044⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4097,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1061 85),(R u101 Z1997 101),(R u57 Z3117 57)⟩,⟨(R u78 Z284 78),(R u57 Z1245 57),(R u100 Z2258 100),Z3359⟩,⟨Z521,(R u78 Z1536 78),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3743⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1845 100),Z2769,Z3984⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4126,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1103 85),(R u57 Z2067 57),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z378 u136 136),Z1316,(R u101 Z2311 101),Z3493⟩,⟨(R Z616 u75 75),(R u79 Z1599 79),(R (R u114 Z2593 114) u122 122),Z3811⟩,⟨Z926,(R u100 Z1869 100),Z2824,Z4008⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4150 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1142 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z441 65),(R u91 Z1422 91),(R Z2354 u14 14),Z3553⟩,⟨(R u78 Z708 78),(R u101 (R u65 Z1698 65) 101),(R Z2641 u123 123),Z3900⟩,⟨(R u91 Z979 91),(R u101 (R Z1904 u69 69) 101),Z2875,Z4028⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4166,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1189,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨Z488,(R u85 Z1481 85),Z2399,Z3644⟩,⟨(R u79 (R Z776 u75 75) 79),Z1765,(R u114 (R u100 Z2687 100) 114),Z3923⟩,⟨Z1026,(R u101 Z1940 101),(R u121 Z2941 121),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4101,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1066 85),Z2011,(R u121 Z3137 121)⟩,⟨(R u78 Z293 78),(R u121 Z1271 121),Z2265,Z3418⟩,⟨Z566,(R u78 Z1546 78),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3749⟩,⟨Z883,(R u100 Z1852 100),(R u114 Z2796 114),Z3992⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4130,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1107 85),(R u57 Z2080 57),Z3199⟩,⟨Z402,(R Z1336 u122 122),(R u101 Z2320 101),Z3500⟩,⟨(R u79 (R u78 Z647 78) 79),(R u32 Z1620 32),Z2607,Z3817⟩,⟨Z930,(R u37 Z1879 37),Z2850,Z4012⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4154 u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1157 85),Z2152,Z3246⟩,⟨Z459,(R u91 Z1429 91),Z2372,Z3602⟩,⟨(R u78 Z719 78),(R (R Z1733 u36 36) u50 50),(R Z2646 u123 123),Z3907⟩,⟨Z985,(R u37 Z1908 37),(R (R Z2883 u64 64) u184 184),Z4032⟩⟩,⟨⟨(R u100 Z176 100),(R u32 Z1196 32),Z2197,Z3320⟩,⟨Z495,Z1496,Z2420,Z3651⟩,⟨(R u32 Z796 32),(R Z1788 u36 36),Z2700,Z3930⟩,⟨Z1037,(R u37 Z1959 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4117,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1077 21),Z2026,Z3155⟩,⟨Z333,Z1288,(R u37 Z2278 37),Z3428⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u32 Z1562 32),(R u114 Z2574 114),Z3755⟩,⟨(R Z906 u50 50),(R u100 Z1859 100),(R Z2803 u120 120),Z3998⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4135 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1111 85),(R u121 Z2102 121),(R Z3207 u122 122)⟩,⟨Z406,(R Z1340 u122 122),Z2332,Z3506⟩,⟨(R u79 Z656 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R Z2616 u59 59) u179 179),Z3824⟩,⟨(R Z957 u27 27),(R u101 Z1890 101),(R Z2854 u120 120),Z4016⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4158,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u85 Z1167 85),(R Z2166 u122 122),(R Z3258 u123 123)⟩,⟨Z473,Z1436,(R Z2376 u112 112),Z3613⟩,⟨(R u79 Z759 79),(R u100 Z1751 100),Z2656,Z3913⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1932 101),(R u57 Z2924 57),Z4039⟩⟩,⟨⟨(R u100 Z180 100),Z1201,(R (R Z2219 u75 75) u123 123),Z3325⟩,⟨Z499,Z1507,(R u79 Z2426 79),Z3666⟩,⟨(R u79 (R u78 Z805 78) 79),(R u100 Z1799 100),(R u37 (R u21 Z2720 21) 37),Z3935⟩,⟨Z1041,(R u37 Z1970 37),(R (R Z3100 u122 122) u123 123),Z4089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4094,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1057 21),(R u101 Z1987 101),(R u57 Z3106 57)⟩,⟨(R u100 Z185 100),(R (R Z1230 u96 96) u120 120),Z2252,Z3352⟩,⟨(R u78 Z504 78),(R Z1525 u14 14),Z2439,Z3692⟩,⟨(R u21 (R u1 Z842 1) 21),Z1810,Z2753,Z3981⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4122,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1084 21),(R u100 Z2050 100),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z346 79),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2304 101),Z3488⟩,⟨(R Z613 u75 75),(R u91 (R u79 Z1596 79) 91),(R (R u114 Z2589 114) u122 122),Z3773⟩,⟨Z923,(R u100 Z1866 100),Z2814,Z4005⟩⟩,⟨⟨⟨Z88,(R Z4140 u112 112),Z88,Z88⟩,(R u21 Z1131 21),Z2135,Z3231⟩,⟨(R u1 Z421 1),(R (R u91 (R Z1391 u75 75) 91) u123 123),Z2346,Z3524⟩,⟨(R u78 Z702 78),(R u37 (R u1 Z1677 1) 37),Z2630,Z3895⟩,⟨(R u91 Z970 91),(R u101 Z1896 101),Z2865,Z4024⟩⟩,⟨⟨⟨Z155,(R Z4163 u120 120),Z155,Z155⟩,Z1180,Z2181,Z3291⟩,⟨(R Z481 u14 14),(R u21 Z1458 21),Z2388,Z3639⟩,⟨(R u79 (R Z773 u75 75) 79),Z1756,(R u100 Z2681 100),Z3920⟩,⟨Z1020,(R u101 Z1937 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4098,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1062 85),(R u101 Z1998 101),(R u57 Z3118 57)⟩,⟨Z286,(R Z1256 u27 27),Z2259,Z3384⟩,⟨(R (R Z533 u15 15) u27 27),(R u78 Z1543 78),(R (R Z2457 u44 44) u176 176),Z3745⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1846 100),(R Z2774 u50 50),Z3989⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4127,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1104 85),(R u57 Z2070 57),Z3186⟩,⟨Z385,Z1322,(R u101 Z2313 101),Z3495⟩,⟨Z617,(R u32 Z1608 32),Z2594,Z3813⟩,⟨(R u114 Z927 114),(R u100 Z1870 100),Z2829,(R Z4009 u120 120)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4151,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1143 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z449 65),(R u91 Z1423 91),Z2361,Z3557⟩,⟨(R u78 Z709 78),(R u101 (R u65 Z1703 65) 101),(R Z2642 u123 123),Z3901⟩,⟨(R u91 Z980 91),Z1905,Z2878,Z4029⟩⟩,⟨⟨⟨Z172,Z4167,Z172,Z172⟩,(R u32 Z1191 32),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3317⟩,⟨Z489,(R u85 Z1488 85),(R Z2404 u15 15),Z3645⟩,⟨Z777,Z1782,(R u114 Z2688 114),Z3926⟩,⟨Z1027,(R u101 Z1941 101),(R u121 Z2942 121),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4102,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1068 85),Z2019,(R u121 Z3138 121)⟩,⟨(R Z296 u69 69),(R u121 (R u91 Z1274 91) 121),(R u100 Z2269 100),Z3424⟩,⟨Z567,(R Z1548 u96 96),Z2488,Z3752⟩,⟨Z894,(R u100 Z1853 100),(R u114 Z2797 114),Z3995⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4131,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1108 85),(R u121 Z2093 121),Z3204⟩,⟨Z403,(R Z1337 u122 122),Z2325,Z3501⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R u32 (R Z1627 u28 28) 32) u160 160),Z2610,Z3820⟩,⟨Z936,(R u37 Z1880 37),Z2851,Z4013⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4155 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1158 85),Z2156,Z3247⟩,⟨Z462,(R u91 Z1430 91),(R u78 Z2373 78),Z3608⟩,⟨(R u78 Z720 78),(R (R Z1735 u36 36) u50 50),Z2647,Z3908⟩,⟨Z989,(R u37 Z1910 37),(R (R Z2884 u64 64) u184 184),Z4033⟩⟩,⟨⟨(R u100 Z177 100),(R u32 Z1197 32),Z2198,Z3321⟩,⟨(R u78 Z496 78),Z1500,(R u79 Z2421 79),Z3661⟩,⟨(R u32 Z797 32),(R u100 Z1796 100),(R u37 (R u21 Z2710 21) 37),(R Z3931 u112 112)⟩,⟨Z1038,(R u37 Z1960 37),Z3052,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4118,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1078 21),Z2031,Z3158⟩,⟨(R u79 Z334 79),Z1294,(R u37 Z2281 37),Z3430⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R Z1579 u15 15) u27 27),(R u114 Z2580 114),Z3756⟩,⟨(R Z908 u50 50),(R u100 Z1861 100),Z2806,(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4136 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1112 85),(R u121 Z2106 121),(R Z3209 u122 122)⟩,⟨(R u1 Z408 1),(R u91 Z1369 91),Z2335,Z3517⟩,⟨(R u78 Z698 78),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R Z2618 u59 59) u179 179),Z3854⟩,⟨(R Z962 u27 27),(R u101 Z1891 101),(R Z2855 u120 120),Z4017⟩⟩,⟨⟨⟨Z141,Z4159,Z141,Z141⟩,(R u85 Z1168 85),(R Z2167 u122 122),(R Z3259 u123 123)⟩,⟨Z474,Z1440,Z2382,Z3632⟩,⟨(R u79 Z760 79),(R u114 (R u100 Z1752 100) 114),Z2665,(R Z3914 u120 120)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1933 101),(R u57 Z2925 57),Z4040⟩⟩,⟨⟨Z181,(R u32 Z1202 32),(R (R Z2220 u75 75) u123 123),Z3326⟩,⟨Z500,(R u32 Z1511 32),(R u79 Z2427 79),Z3668⟩,⟨(R u79 Z808 79),(R u100 Z1800 100),(R u101 (R u85 Z2736 85) 101),(R Z3936 u120 120)⟩,⟨(R u21 Z1044 21),(R u37 Z1972 37),(R (R Z3101 u122 122) u123 123),Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4095 u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1995 101),(R u57 Z3111 57)⟩,⟨(R u100 Z186 100),Z1235,Z2253,Z3353⟩,⟨Z505,(R u78 Z1532 78),Z2444,Z3694⟩,⟨(R u21 (R u1 Z847 1) 21),Z1811,Z2767,Z3982⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4123,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1085 21),(R (R Z2061 u112 112) u120 120),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z349 u69 69),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2307 101),Z3489⟩,⟨(R Z614 u75 75),(R u91 Z1597 91),(R (R u114 Z2591 114) u122 122),Z3774⟩,⟨(R u114 Z924 114),(R u100 Z1867 100),Z2815,Z4006⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4148,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1133 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z437 65),(R (R u91 (R Z1392 u75 75) 91) u123 123),(R Z2351 u14 14),Z3525⟩,⟨(R u78 Z704 78),(R u37 (R u1 Z1678 1) 37),Z2636,Z3898⟩,⟨(R u91 Z971 91),(R u101 Z1898 101),Z2869,(R Z4025 u112 112)⟩⟩,⟨⟨⟨Z158,(R Z4164 u120 120),Z158,Z158⟩,Z1182,Z2185,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨(R Z484 u14 14),(R Z1470 u157 157),Z2390,Z3641⟩,⟨(R u79 Z774 79),(R u114 Z1757 114),Z2682,Z3921⟩,⟨Z1022,(R u101 Z1938 101),(R u121 Z2939 121),(R Z4046 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4099,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1064 85),(R u101 Z2000 101),Z3129⟩,⟨(R u78 Z287 78),(R u121 (R u91 Z1265 91) 121),(R u100 Z2263 100),Z3412⟩,⟨(R (R Z538 u15 15) u27 27),Z1544,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3746⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1848 100),(R Z2776 u50 50),Z3990⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4128,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1105 85),(R u57 Z2074 57),Z3187⟩,⟨Z400,Z1325,(R u101 Z2316 101),Z3496⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u32 Z1609 32),Z2600,Z3814⟩,⟨(R u114 Z928 114),(R u37 Z1873 37),Z2830,(R Z4010 u120 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4152,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1144 21),Z2145,Z3239⟩,⟨(R u65 Z450 65),(R u91 Z1424 91),(R u78 Z2362 78),Z3559⟩,⟨(R u78 Z717 78),(R u101 (R u65 Z1704 65) 101),(R Z2644 u123 123),Z3904⟩,⟨Z981,(R u37 Z1906 37),(R (R Z2880 u64 64) u184 184),(R Z4030 u120 120)⟩⟩,⟨⟨(R u100 Z174 100),(R u32 Z1193 32),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3318⟩,⟨(R u78 Z491 78),(R u85 Z1490 85),(R Z2406 u15 15),Z3647⟩,⟨(R u32 Z794 32),Z1785,(R u114 (R u100 Z2689 100) 114),Z3927⟩,⟨Z1029,Z1957,(R u121 Z2943 121),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4114,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2020,(R u121 Z3143 121)⟩,⟨(R (R Z326 u5 5) u15 15),(R u121 (R u91 Z1277 91) 121),(R Z2272 u112 112),Z3425⟩,⟨Z576,Z1553,(R Z2511 u50 50),Z3753⟩,⟨Z897,(R u100 Z1854 100),(R u114 Z2798 114),Z3996⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4132,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1109 85),(R u121 Z2096 121),(R Z3205 u122 122)⟩,⟨Z404,(R Z1338 u122 122),Z2329,Z3503⟩,⟨(R u78 Z651 78),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2613,Z3821⟩,⟨Z943,(R u37 (R Z1888 u5 5) 37),Z2852,Z4014⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4156,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1159 85),Z2161,Z3252⟩,⟨Z463,Z1434,(R u78 Z2374 78),Z3610⟩,⟨(R u78 Z721 78),(R u100 Z1749 100),Z2652,(R Z3909 u112 112)⟩,⟨Z1001,(R u37 Z1911 37),(R (R Z2885 u64 64) u184 184),Z4036⟩⟩,⟨⟨Z178,(R u32 Z1199 32),Z2201,Z3322⟩,⟨(R u78 Z497 78),(R u32 Z1501 32),(R u79 Z2424 79),Z3663⟩,⟨(R (R Z799 u14 14) u15 15),(R u100 Z1797 100),(R u37 (R u21 Z2716 21) 37),Z3933⟩,⟨Z1039,(R u37 Z1961 37),Z3097,(R Z4085 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4119,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1080 21),(R Z2033 u36 36),Z3168⟩,⟨(R u79 Z335 79),Z1296,(R u37 Z2284 37),Z3441⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u91 (R u79 Z1591 79) 91),(R u114 Z2583 114),Z3757⟩,⟨Z920,(R u100 Z1863 100),Z2811,(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4137 u112 112) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1128,(R u121 Z2109 121),(R Z3210 u122 122)⟩,⟨(R u1 Z414 1),(R u91 Z1372 91),Z2340,Z3519⟩,⟨(R u78 Z699 78),Z1659,(R (R Z2619 u59 59) u179 179),Z3866⟩,⟨(R u91 Z967 91),(R u101 Z1892 101),(R Z2856 u120 120),Z4020⟩⟩,⟨⟨⟨Z146,Z4160,Z146,Z146⟩,(R u85 Z1169 85),(R Z2168 u122 122),(R Z3260 u123 123)⟩,⟨Z475,(R Z1446 u96 96),Z2383,Z3633⟩,⟨(R u79 Z764 79),(R u100 Z1753 100),(R u114 Z2675 114),Z3915⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1934 101),(R u57 Z2926 57),(R Z4041 u112 112)⟩⟩,⟨⟨(R u100 Z182 100),Z1205,(R (R Z2221 u75 75) u123 123),Z3327⟩,⟨Z501,(R u32 Z1513 32),(R u79 Z2428 79),Z3670⟩,⟨(R u78 Z814 78),(R u100 Z1801 100),(R u101 (R u85 Z2742 85) 101),Z3937⟩,⟨(R u21 Z1046 21),(R u37 Z1973 37),(R (R Z3102 u122 122) u123 123),Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4096 u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1060 85),(R u101 Z1996 101),(R u57 Z3112 57)⟩,⟨(R u100 Z187 100),(R u57 Z1242 57),(R u100 Z2257 100),Z3357⟩,⟨Z516,Z1533,Z2450,Z3742⟩,⟨(R u21 (R u1 Z849 1) 21),Z1817,Z2768,Z3983⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4124 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1102 u150 150),Z2064,(R (R Z3183 u58 58) u190 190)⟩,⟨Z372,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2310 101),Z3491⟩,⟨(R Z615 u75 75),(R u91 (R u79 Z1598 79) 91),(R (R u114 Z2592 114) u122 122),Z3810⟩,⟨(R u114 Z925 114),(R u100 Z1868 100),Z2823,Z4007⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4149,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1140 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z440 65),(R (R u91 (R Z1393 u75 75) 91) u123 123),(R Z2353 u14 14),Z3546⟩,⟨(R u78 Z705 78),(R u101 (R u65 Z1692 65) 101),Z2639,Z3899⟩,⟨Z972,(R u101 Z1901 101),Z2872,Z4027⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4165,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u32 Z1187 32),Z2188,(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨(R u78 Z486 78),(R u85 Z1475 85),Z2394,Z3642⟩,⟨(R u79 (R Z775 u75 75) 79),(R u114 Z1758 114),(R u100 Z2683 100),Z3922⟩,⟨Z1023,(R u101 Z1939 101),(R u121 Z2940 121),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4100,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1065 85),Z2009,(R u121 Z3132 121)⟩,⟨(R u78 Z288 78),(R u121 Z1268 121),(R u100 Z2264 100),Z3417⟩,⟨Z565,(R u78 Z1545 78),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3747⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1849 100),(R Z2778 u50 50),Z3991⟩⟩,⟨⟨⟨(R Z61 u130 130),(R Z4129 u120 120),(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 Z1106 85),(R u57 Z2076 57),Z3198⟩,⟨Z401,Z1328,(R u101 Z2317 101),Z3498⟩,⟨(R u79 (R u78 Z645 78) 79),(R u32 Z1614 32),Z2606,Z3816⟩,⟨(R u114 Z929 114),(R u37 Z1875 37),Z2849,Z4011⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4153,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1156 85),Z2147,Z3245⟩,⟨(R Z455 u75 75),(R u91 Z1428 91),(R u78 Z2365 78),Z3560⟩,⟨(R u78 Z718 78),Z1712,(R Z2645 u123 123),Z3905⟩,⟨(R u91 Z982 91),(R u37 Z1907 37),(R (R Z2881 u64 64) u184 184),Z4031⟩⟩,⟨⟨Z175,Z1195,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3319⟩,⟨(R u78 Z492 78),(R u85 Z1493 85),(R Z2408 u15 15),Z3649⟩,⟨Z795,(R Z1787 u36 36),(R u100 Z2693 100),Z3929⟩,⟨Z1036,Z1958,(R u121 Z2944 121),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4115 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1076,Z2025,(R u121 Z3144 121)⟩,⟨(R u79 Z331 79),(R u121 Z1280 121),Z2276,Z3427⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u32 Z1557 32),(R u121 (R u114 Z2516 114) 121),Z3754⟩,⟨Z900,(R u100 Z1858 100),Z2799,Z3997⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4134 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1110 85),(R u121 Z2100 121),(R Z3206 u122 122)⟩,⟨Z405,(R Z1339 u122 122),Z2330,Z3505⟩,⟨(R u78 Z654 78),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R (R Z2615 u59 59) u179 179),Z3823⟩,⟨Z946,(R u101 Z1889 101),(R Z2853 u120 120),Z4015⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4157,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1166 85),(R Z2164 u122 122),Z3257⟩,⟨Z469,Z1435,(R u78 Z2375 78),Z3612⟩,⟨(R u78 Z723 78),(R u114 (R u100 Z1750 100) 114),Z2654,Z3911⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1913 37),(R u57 Z2923 57),Z4037⟩⟩,⟨⟨Z179,(R u32 Z1200 32),(R Z2217 u123 123),Z3323⟩,⟨(R u78 Z498 78),(R u32 Z1504 32),Z2425,Z3665⟩,⟨(R u79 (R u78 Z804 78) 79),(R u100 Z1798 100),(R u37 (R u21 Z2719 21) 37),Z3934⟩,⟨Z1040,(R u37 Z1969 37),(R (R Z3099 u122 122) u123 123),(R Z4086 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4120 u120 120),Z35,Z35⟩,(R u21 Z1081 21),(R Z2034 u36 36),Z3178⟩,⟨(R u79 Z343 79),Z1305,(R u37 Z2287 37),Z3473⟩,⟨Z605,(R u91 Z1592 91),(R u114 Z2586 114),Z3765⟩,⟨Z921,(R u100 Z1864 100),Z2812,Z4003⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4138 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1129,Z2112,Z3211⟩,⟨(R u1 Z417 1),(R (R u91 Z1389 91) u123 123),Z2341,Z3521⟩,⟨(R u78 Z700 78),(R u37 (R u1 Z1666 1) 37),(R (R Z2620 u59 59) u179 179),Z3868⟩,⟨Z968,(R u101 Z1894 101),Z2862,Z4021⟩⟩,⟨⟨⟨Z149,Z4161,Z149,Z149⟩,(R u85 Z1170 85),(R Z2169 u122 122),(R Z3262 u123 123)⟩,⟨Z479,(R u21 Z1449 21),Z2385,Z3635⟩,⟨(R u79 (R Z771 u75 75) 79),(R u114 (R u100 Z1754 100) 114),(R u114 (R u100 Z2676 100) 114),Z3916⟩,⟨Z1016,(R u101 Z1935 101),(R u57 Z2927 57),Z4043⟩⟩,⟨⟨(R u100 Z183 100),Z1214,(R (R Z2222 u75 75) u123 123),Z3328⟩,⟨(R u78 Z502 78),(R u32 Z1515 32),(R Z2429 u112 112),Z3689⟩,⟨Z830,Z1808,(R u101 (R u85 Z2745 85) 101),Z3938⟩,⟨(R u21 Z1048 21),(R u101 Z1985 101),(R Z3104 u122 122),Z4092⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
