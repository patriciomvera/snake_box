import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s2722623 : Store4 := (node (node (node (node (node (lf 57349) (lf 3691405331) (lf 62129856946225) (lf 57349)) (node (lf 10403111059) (lf 69823350956087) (lf 1148555359906676926) (lf 10403111059)) (node (lf 12550627475) (lf 15906513101) (lf 3227975) (lf 12550627475)) (node (lf 483375) (lf 1876069) (lf 3441021) (lf 483375))) (node (node (lf 11074117765) (lf 846776247694688404) (lf 679987) (lf 11074117765)) (node (lf 10268876933) (lf 140200551866551) (lf 3416479) (lf 10268876933)) (node (lf 1318945) (lf 13893165199) (lf 3424597) (lf 1318945)) (node (lf 11611185293) (lf 13208364209366475784230) (lf 1474612) (lf 11611185293))) (node (node (lf 13355901063) (lf 104465886920854) (lf 3080313) (lf 13355901063)) (node (lf 3691175943) (lf 1153027620231151776) (lf 3522847) (lf 3691175943)) (node (lf 15369412773) (lf 186922480205844) (lf 3457381) (lf 15369412773)) (node (lf 11745419407) (lf 16175145189) (lf 1867876) (lf 11745419407))) (node (node (lf 11611021453) (lf 4362575917) (lf 1007725) (lf 11611021453)) (node (lf 1261025489527685140) (lf 56630687883271) (lf 3375413) (lf 1261025489527685140)) (node (lf 15503646887) (lf 16644776150) (lf 3482023) (lf 15503646887)) (node (lf 106114751783057) (lf 69826572574767) (lf 106114751783057) (lf 106114751783057)))) (node (node (node (lf 1204359) (lf 12550856883) (lf 1657386792527724592) (lf 1204359)) (node (lf 1220629) (lf 4228341815) (lf 141303956250817) (lf 1220629)) (node (lf 103364831690900) (lf 6376005711) (lf 3424585) (lf 103364831690900)) (node (lf 12483674284) (lf 1603336999258325028) (lf 3383707) (lf 12483674284))) (node (node (lf 1105927) (lf 9002857884217955877012) (lf 2007251) (lf 1105927)) (node (lf 1237015) (lf 1581121) (lf 3383707) (lf 1237015)) (node (lf 35736342700049) (lf 7583965263) (lf 3359063) (lf 35736342700049)) (node (lf 8707709976289488437388) (lf 1071984270166999238) (lf 1490998) (lf 8707709976289488437388))) (node (node (lf 1677795335) (lf 16845873339) (lf 3080313) (lf 1677795335)) (node (lf 100615582834835) (lf 1613893) (lf 3309861) (lf 100615582834835)) (node (lf 125905692565637) (lf 1540278906820018198) (lf 3408231) (lf 125905692565637)) (node (lf 1450033) (lf 7584194661) (lf 2080894) (lf 1450033))) (node (node (lf 26939175854089) (lf 12685107381) (lf 1720444884832075870) (lf 26939175854089)) (node (lf 119307280507029) (lf 117661570228358) (lf 3522869) (lf 119307280507029)) (node (lf 1035927981531652230) (lf 1826911) (lf 3375481) (lf 1035927981531652230)) (node (lf 16174686381) (lf 140203907735783) (lf 16174686381) (lf 16174686381)))) (node (node (node (lf 2483101701) (lf 29140480991253) (lf 8892402629997261095088) (lf 2483101701)) (node (lf 29138736029701) (lf 69823216672815) (lf 3162371) (lf 29138736029701)) (node (lf 2214813719) (lf 7449862223) (lf 3195211) (lf 2214813719)) (node (lf 7315267629) (lf 8707908163813707907236) (lf 3506559) (lf 7315267629))) (node (node (lf 2617434119) (lf 1396149973036711958) (lf 1859763) (lf 2617434119)) (node (lf 1677910023) (lf 11806208975238779502624) (lf 3522835) (lf 1677910023)) (node (lf 1351717) (lf 131955422773452) (lf 3490135) (lf 1351717)) (node (lf 7449485359) (lf 1071983720075411622) (lf 126456722931776) (lf 7449485359))) (node (node (lf 9731907719) (lf 16845856923) (lf 136905574121688) (lf 9731907719)) (node (lf 118209782161559) (lf 13691822212) (lf 3309863) (lf 118209782161559)) (node (lf 56628540203047) (lf 119311441649815) (lf 3211631) (lf 56628540203047)) (node (lf 35737416605713) (lf 130307497500845) (lf 136354877866086) (lf 35737416605713))) (node (node (lf 7674638256168252850312) (lf 12685058221) (lf 141304358985919) (lf 7674638256168252850312)) (node (lf 119307280490633) (lf 180325276237892) (lf 3506487) (lf 119307280490633)) (node (lf 11879620745) (lf 8523604047) (lf 3473785) (lf 11879620745)) (node (lf 16174817457) (lf 140203773452495) (lf 16174817457) (lf 16174817457)))) (node (node (node (lf 9463472261) (lf 1387137825643986964) (lf 1007699) (lf 9463472261)) (node (lf 10182836929063844724740) (lf 140200686117051) (lf 3252619) (lf 10182836929063844724740)) (node (lf 6375858209) (lf 16040730831) (lf 3457359) (lf 6375858209)) (node (lf 11879686309) (lf 1612349146651181126) (lf 98966247473176) (lf 11879686309))) (node (node (lf 10134560903) (lf 100617327796375) (lf 16712114357) (lf 10134560903)) (node (lf 47832447000599) (lf 141300197744801) (lf 3424537) (lf 47832447000599)) (node (lf 12148121765) (lf 14430134419) (lf 3309923) (lf 12148121765)) (node (lf 11879702695) (lf 136905372803303) (lf 125358687682646) (lf 11879702695))) (node (node (lf 10268778629) (lf 4362575931) (lf 8523833403) (lf 10268778629)) (node (lf 963870385950048390) (lf 6912925767) (lf 3309867) (lf 963870385950048390)) (node (lf 12282355879) (lf 972895731106496662) (lf 3375473) (lf 12282355879)) (node (lf 11216124826914795126800) (lf 69826572574823) (lf 11216124826914795126800) (lf 11216124826914795126800))) (node (node (lf 82814444134824463330082835) (lf 4362592315) (lf 1153061709118554334) (lf 82814444134824463330082835)) (node (lf 972861642219094152) (lf 2703438) (lf 3408193) (lf 972861642219094152)) (node (lf 1044931881714614408) (lf 6913040483) (lf 3219847) (lf 1044931881714614408)) (node (lf 3691421747) (lf 1144046262788145326) (lf 3691421747) (lf 3691421747))))) (node (node (node (node (lf 141838207991812) (lf 12282405043) (lf 1657386792662171728) (lf 141838207991812)) (node (lf 12013723795) (lf 4362592303) (lf 141304358969585) (lf 12013723795)) (node (lf 14698111123) (lf 15906480325) (lf 3342663) (lf 14698111123)) (node (lf 163831125229612) (lf 59930162520101) (lf 3473789) (lf 163831125229612))) (node (node (lf 11074183301) (lf 1098981675319574692) (lf 1666398938913718322) (lf 11074183301)) (node (lf 12147957909) (lf 140200551833775) (lf 3449251) (lf 12147957909)) (node (lf 2214797329) (lf 16040845519) (lf 3473749) (lf 2214797329)) (node (lf 15906218149) (lf 128108608413863) (lf 139650057355316) (lf 15906218149))) (node (node (lf 13356032135) (lf 855784546461073558) (lf 3080313) (lf 13356032135)) (node (lf 5838659591) (lf 9445602264933595480224) (lf 3178789) (lf 5838659591)) (node (lf 15369281669) (lf 1761367) (lf 3506533) (lf 15369281669)) (node (lf 16040452263) (lf 16712016101) (lf 1884262) (lf 16040452263))) (node (node (lf 13758505101) (lf 4094074925) (lf 892989) (lf 13758505101)) (node (lf 1261021641035644936) (lf 12027736550504854511622) (lf 3391797) (lf 1261021641035644936)) (node (lf 15503515783) (lf 14564376728) (lf 3359091) (lf 15503515783)) (node (lf 132504104607919) (lf 69826438291535) (lf 132504104607919) (lf 132504104607919)))) (node (node (node (lf 9798992004) (lf 12282388627) (lf 141303419363505) (lf 9798992004)) (node (lf 29138736029715) (lf 69823216705591) (lf 141304291852528) (lf 29138736029715)) (node (lf 103364831690892) (lf 7449747535) (lf 3457353) (lf 103364831690892)) (node (lf 1417261) (lf 1603340847750348836) (lf 3408255) (lf 1417261))) (node (node (lf 1543577607) (lf 1098981675319459988) (lf 2007219) (lf 1543577607)) (node (lf 1677910035) (lf 35738356260913) (lf 3457287) (lf 1677910035)) (node (lf 10805780625) (lf 7583965201) (lf 3408215) (lf 10805780625)) (node (lf 1433647) (lf 1071984270166999206) (lf 139650191573046) (lf 1433647))) (node (node (lf 1677795333) (lf 12819325083) (lf 141303956185305) (lf 1677795333)) (node (lf 118207768879251) (lf 827461) (lf 3162407) (lf 118207768879251)) (node (lf 125906229436549) (lf 1540282755446259734) (lf 3424615) (lf 125906229436549)) (node (lf 35737416622097) (lf 7584194605) (lf 126459138850916) (lf 35737416622097))) (node (node (lf 6493974569610265067656) (lf 106115557138605) (lf 1720444884832075838) (lf 6493974569610265067656)) (node (lf 119307817394327) (lf 126457663250566) (lf 3359031) (lf 119307817394327)) (node (lf 11208532105) (lf 69825364418639) (lf 3408249) (lf 11208532105)) (node (lf 106114751766673) (lf 132507192058063) (lf 106114751766673) (lf 106114751766673)))) (node (node (node (lf 4630585349) (lf 33538661720085) (lf 9445818464106941382832) (lf 4630585349)) (node (lf 1677893637) (lf 8523341879) (lf 3187075) (lf 1677893637)) (node (lf 4228128795) (lf 100949364644900102929432590) (lf 3244363) (lf 4228128795)) (node (lf 4094009381) (lf 9003056068993060733092) (lf 3539327) (lf 4094009381))) (node (node (lf 4764917767) (lf 1396146124410372118) (lf 1728691) (lf 4764917767)) (node (lf 3691192343) (lf 1441187619047604256) (lf 3178773) (lf 3691192343)) (node (lf 55528894341157) (lf 712787) (lf 3539287) (lf 55528894341157)) (node (lf 4228243495) (lf 132506789404901) (lf 136352327729216) (lf 4228243495))) (node (node (lf 10268778631) (lf 9224227824150620029082) (lf 140754200363224) (lf 10268778631)) (node (lf 118209782145171) (lf 1630279) (lf 3162411) (lf 118209782145171)) (node (lf 56628540137479) (lf 122609976533143) (lf 3244399) (lf 56628540137479)) (node (lf 62126769446957) (lf 131957301805228) (lf 139653412798566) (lf 62126769446957))) (node (node (lf 7674638256168252833928) (lf 864795044787683500) (lf 141304358887647) (lf 7674638256168252833928)) (node (lf 119307817394313) (lf 180324605132808) (lf 3522871) (lf 119307817394313)) (node (lf 15637717129) (lf 140202699612375) (lf 3506553) (lf 15637717129)) (node (lf 132504104607889) (lf 140203773452463) (lf 132504104607889) (lf 132504104607889)))) (node (node (node (lf 10000343173) (lf 11363464594523139899412) (lf 1007667) (lf 10000343173)) (node (lf 10268876947) (lf 106115691372719) (lf 3293443) (lf 10268876947)) (node (lf 6375858199) (lf 14027448463) (lf 3178833) (lf 6375858199)) (node (lf 12685025453) (lf 1612349146651181094) (lf 100065759117336) (lf 12685025453))) (node (node (lf 11208302727) (lf 104465887019174) (lf 16443547829) (lf 11208302727)) (node (lf 3691175955) (lf 141300197728417) (lf 3490073) (lf 3691175955)) (node (lf 11611185285) (lf 14698569875) (lf 3375461) (lf 11611185285)) (node (lf 12819243183) (lf 16175145191) (lf 131955757547606) (lf 12819243183))) (node (node (lf 10268844169) (lf 4094124085) (lf 17114816731) (lf 10268844169)) (node (lf 1253401) (lf 5839052807) (lf 3326251) (lf 1253401)) (node (lf 11745419399) (lf 999917878962077846) (lf 3408241) (lf 11745419399)) (node (lf 12953460911) (lf 62129856897103) (lf 12953460911) (lf 12953460911))) (node (node (lf 10134659219) (lf 69823350956091) (lf 1153061709118554302) (lf 10134659219)) (node (lf 972865490711134344) (lf 1695949) (lf 3440961) (lf 972865490711134344)) (node (lf 127554490237064) (lf 194620404039779) (lf 3375485) (lf 127554490237064)) (node (lf 3959857203) (lf 1144045712428351662) (lf 3959857203) (lf 3959857203))))) (node (node (node (node (lf 1106053) (lf 12550840499) (lf 1657386792662171696) (lf 1106053)) (node (lf 14161207443) (lf 69823350956079) (lf 141304358969537) (lf 14161207443)) (node (lf 119859250946194) (lf 15906480269) (lf 3375433) (lf 119859250946194)) (node (lf 1433773) (lf 1603340847750594628) (lf 3539325) (lf 1433773))) (node (node (lf 13221666949) (lf 1098981675319574676) (lf 2056437) (lf 13221666949)) (node (lf 99516071190661) (lf 864796144299327662) (lf 3514795) (lf 99516071190661)) (node (lf 4362346521) (lf 16040714383) (lf 3490133) (lf 4362346521)) (node (lf 15906349229) (lf 127008828350631) (lf 105565330604086) (lf 15906349229))) (node (node (lf 1122313) (lf 4228358203) (lf 3080313) (lf 1122313)) (node (lf 5838921751) (lf 1153027620231053472) (lf 3195173) (lf 5838921751)) (node (lf 99517413499013) (lf 1540282755446358086) (lf 3539301) (lf 99517413499013)) (node (lf 12819226767) (lf 16712081641) (lf 1966192) (lf 12819226767))) (node (node (lf 1140973575) (lf 106115557187765) (lf 208915397443644) (lf 1140973575)) (node (lf 1261025489527685128) (lf 127008023109831) (lf 3424565) (lf 1261025489527685128)) (node (lf 127005875364007) (lf 14967070875) (lf 3391859) (lf 127005875364007)) (node (lf 12953460909) (lf 69826438291503) (lf 12953460909) (lf 12953460909)))) (node (node (node (lf 1089541) (lf 12550824083) (lf 141303419347121) (lf 1089541)) (node (lf 1677893651) (lf 8523341883) (lf 141304291786944) (lf 1677893651)) (node (lf 103364428988556) (lf 6375989319) (lf 3490121) (lf 103364428988556)) (node (lf 3288703013) (lf 9003074085041039229124) (lf 3441023) (lf 3288703013))) (node (node (lf 2617319431) (lf 1499191) (lf 2056419) (lf 2617319431)) (node (lf 30238247673875) (lf 1441187619047702576) (lf 3178761) (lf 30238247673875)) (node (lf 12953329817) (lf 1513271052884099088) (lf 3424599) (lf 12953329817)) (node (lf 3288719399) (lf 1044962122311188646) (lf 1572928) (lf 3288719399))) (node (node (lf 1677860873) (lf 16845889723) (lf 140754200461544) (lf 1677860873)) (node (lf 100615582834823) (lf 565253) (lf 3211559) (lf 100615582834823)) (node (lf 1026919682631049348) (lf 122610110881991) (lf 3457383) (lf 1026919682631049348)) (node (lf 62126769446959) (lf 7315693613) (lf 136354743648356) (lf 62126769446959))) (node (node (lf 7674566190327676371080) (lf 12953559221) (lf 1720444884831944766) (lf 7674566190327676371080)) (node (lf 119307280507017) (lf 5436399685) (lf 3408183) (lf 119307280507017)) (node (lf 11879637129) (lf 6376054863) (lf 3424633) (lf 11879637129)) (node (lf 132504104607917) (lf 132507192058031) (lf 132504104607917) (lf 132504104607917)))) (node (node (node (lf 2483200005) (lf 1387141674136125476) (lf 9445818463007429755056) (lf 2483200005)) (node (lf 3556974613) (lf 8523341871) (lf 3195139) (lf 3556974613)) (node (lf 4228128791) (lf 14027448519) (lf 3293515) (lf 4228128791)) (node (lf 7315234853) (lf 9003074085041038983332) (lf 105562780467216) (lf 7315234853))) (node (node (lf 4765048839) (lf 1396149973036613654) (lf 1126034062429536434) (lf 4765048839)) (node (lf 5838675991) (lf 1441187618913386528) (lf 3375385) (lf 5838675991)) (node (lf 55528894275589) (lf 679955) (lf 3318163) (lf 55528894275589)) (node (lf 7449468967) (lf 136904835916005) (lf 139650862661696) (lf 7449468967))) (node (node (lf 84122371432581) (lf 1548349) (lf 1040507) (lf 84122371432581)) (node (lf 118209782145159) (lf 5839118407) (lf 3195179) (lf 118209782145159)) (node (lf 1324087980348203014) (lf 999917878962176198) (lf 3309935) (lf 1324087980348203014)) (node (lf 62126769446929) (lf 130307430383788) (lf 139654083887216) (lf 62126769446929))) (node (node (lf 1543675923) (lf 1564735) (lf 141304358887615) (lf 1543675923)) (node (lf 720660063086346376) (lf 180325276237832) (lf 3350935) (lf 720660063086346376)) (node (lf 96768164659336) (lf 140202699579599) (lf 3539321) (lf 96768164659336)) (node (lf 8855301943827497320592) (lf 131407143362735) (lf 8855301943827497320592) (lf 8855301943827497320592)))) (node (node (node (lf 11074084997) (lf 1387141674136010772) (lf 811091) (lf 11074084997)) (node (lf 99516071190675) (lf 140200686117047) (lf 3326211) (lf 99516071190675)) (node (lf 10551960982613844508686) (lf 14966972615) (lf 3375445) (lf 10551960982613844508686)) (node (lf 15906250925) (lf 1612345298024710182) (lf 1245208) (lf 15906250925))) (node (node (lf 13355786375) (lf 104465887019158) (lf 136355885383860) (lf 13355786375)) (node (lf 5838659603) (lf 869299194305052832) (lf 3522841) (lf 5838659603)) (node (lf 15369347237) (lf 679957) (lf 3391845) (lf 15369347237)) (node (lf 16040468655) (lf 16712016103) (lf 136353804124246) (lf 16040468655))) (node (node (lf 684626317392527492) (lf 35738221977645) (lf 17114816699) (lf 684626317392527492)) (node (lf 10330320810210796666888) (lf 6912794631) (lf 3178801) (lf 10330320810210796666888)) (node (lf 15503581351) (lf 999917328870719638) (lf 3441009) (lf 15503581351)) (node (lf 11879702673) (lf 62129856897071) (lf 11879702673) (lf 11879702673))) (node (node (lf 10403094675) (lf 35738356211759) (lf 1153061709118423230) (lf 10403094675)) (node (lf 972865490711117960) (lf 14631420108) (lf 3522881) (lf 972865490711117960)) (node (lf 127555161342088) (lf 15504023779) (lf 3391869) (lf 127555161342088)) (node (lf 3557187603) (lf 1974385) (lf 3557187603) (lf 3557187603))))) (node (node (node (node (lf 1204357) (lf 12148170899) (lf 1657386792661942320) (lf 1204357)) (node (lf 7748434236364146507923) (lf 8523358271) (lf 141304358904001) (lf 7748434236364146507923)) (node (lf 12684894363) (lf 5436465223) (lf 3408201) (lf 12684894363)) (node (lf 1532077) (lf 1603340847750594596) (lf 3359103) (lf 1532077))) (node (node (lf 7231862348606289805445) (lf 1098977826827436180) (lf 2007267) (lf 7231862348606289805445)) (node (lf 12147925125) (lf 1144019871287689390) (lf 3547567) (lf 12147925125)) (node (lf 4362346513) (lf 1712209) (lf 3539285) (lf 4362346513)) (node (lf 15906218125) (lf 131407143297191) (lf 117659958689846) (lf 15906218125))) (node (node (lf 1140924423) (lf 12819341499) (lf 3080313) (lf 1140924423)) (node (lf 47832446984199) (lf 1153027620096835744) (lf 3227941) (lf 47832446984199)) (node (lf 125906229502117) (lf 1540282755446358038) (lf 3359079) (lf 125906229502117)) (node (lf 16040583343) (lf 1941613) (lf 2031736) (lf 16040583343))) (node (node (lf 5301739535) (lf 12953559227) (lf 2089087) (lf 5301739535)) (node (lf 1261025489527668744) (lf 127008023044231) (lf 3506485) (lf 1261025489527668744)) (node (lf 127005875298439) (lf 16846119067) (lf 3252619) (lf 127005875298439)) (node (lf 11879686289) (lf 13503521126143398363182) (lf 11879686289) (lf 11879686289)))) (node (node (node (lf 1409359877) (lf 1482805) (lf 9445818464107210014896) (lf 1409359877)) (node (lf 3556941843) (lf 4228309039) (lf 141303889133760) (lf 3556941843)) (node (lf 103364831641740) (lf 7449731143) (lf 3162443) (lf 103364831641740)) (node (lf 4094042157) (lf 9003074085041039229092) (lf 3473791) (lf 4094042157))) (node (node (lf 4764803079) (lf 1396149973036711974) (lf 2056371) (lf 4764803079)) (node (lf 47830433718291) (lf 1441187619047702560) (lf 3391763) (lf 47830433718291)) (node (lf 12953329809) (lf 132505178579089) (lf 3473751) (lf 12953329809)) (node (lf 4228259887) (lf 1071984270166769830) (lf 125357211287616) (lf 4228259887))) (node (node (lf 9739988966106397196292) (lf 12550824091) (lf 140754200461528) (lf 9739988966106397196292)) (node (lf 118207768879239) (lf 6778560517) (lf 3227943) (lf 118207768879239)) (node (lf 1368103) (lf 122610110881943) (lf 3506535) (lf 1368103)) (node (lf 62125695688721) (lf 132507057823917) (lf 139653278580836) (lf 62125695688721))) (node (node (lf 7674638256168252850316) (lf 12953559213) (lf 1720444884026638398) (lf 7674638256168252850316)) (node (lf 119307817394325) (lf 4765294601) (lf 3424567) (lf 119307817394325)) (node (lf 15637733513) (lf 8523604055) (lf 3449251) (lf 15637733513)) (node (lf 12953460881) (lf 140203907735727) (lf 12953460881) (lf 12953460881)))) (node (node (node (lf 4630814725) (lf 1387141674136125460) (lf 1007715) (lf 4630814725)) (node (lf 3556941829) (lf 106115691405495) (lf 3227907) (lf 3556941829)) (node (lf 6375612439) (lf 14966989007) (lf 3342667) (lf 6375612439)) (node (lf 7315365933) (lf 1892455) (lf 1179664) (lf 7315365933))) (node (node (lf 79187223900077411688054791) (lf 11437260579116744491030) (lf 16712114405) (lf 79187223900077411688054791)) (node (lf 30238247673863) (lf 141300197744817) (lf 3408153) (lf 30238247673863)) (node (lf 1315106069726666756) (lf 5839151123) (lf 3514795) (lf 1315106069726666756)) (node (lf 7449600047) (lf 15638257893) (lf 1753174) (lf 7449600047))) (node (node (lf 9731907717) (lf 35738222026805) (lf 1007675) (lf 9731907717)) (node (lf 963853893275631750) (lf 6912860231) (lf 3244331) (lf 963853893275631750)) (node (lf 1324114368627269638) (lf 999917878962176150) (lf 3342703) (lf 1324114368627269638)) (node (lf 11215908654132681342992) (lf 1957999) (lf 139654620758136) (lf 11215908654132681342992))) (node (node (lf 1812127763) (lf 35738356244535) (lf 141304358756543) (lf 1812127763)) (node (lf 972865490711134356) (lf 180325276221448) (lf 3375425) (lf 972865490711134356)) (node (lf 127555161342116) (lf 1859683) (lf 3187075) (lf 127555161342116)) (node (lf 1466419) (lf 1080995317645164718) (lf 1466419) (lf 1466419)))) (node (node (node (lf 13221568645) (lf 103915996881045) (lf 811059) (lf 13221568645)) (node (lf 12147925139) (lf 140200686117039) (lf 3350935) (lf 12147925139)) (node (lf 10551960982613844475918) (lf 16040714439) (lf 3391829) (lf 10551960982613844475918)) (node (lf 12684992677) (lf 1612349146650951718) (lf 136349643374616) (lf 12684992677))) (node (node (lf 11208417415) (lf 100617260679318) (lf 2039929) (lf 11208417415)) (node (lf 47832446984211) (lf 1153027620231151792) (lf 3293467) (lf 47832446984211)) (node (lf 12148056197) (lf 565269) (lf 3424613) (lf 12148056197)) (node (lf 12819226791) (lf 136905372803301) (lf 139652339056726) (lf 12819226791))) (node (node (lf 9731940485) (lf 4362575925) (lf 139654822838458) (lf 9731940485)) (node (lf 10330320810210796666888) (lf 56630151012359) (lf 3326257) (lf 10330320810210796666888)) (node (lf 12282290311) (lf 136903762043033) (lf 3457393) (lf 12282290311)) (node (lf 16174686383) (lf 69826572574799) (lf 16174686383) (lf 16174686383))) (node (node (lf 14161191059) (lf 4362592311) (lf 1153061708313116862) (lf 14161191059)) (node (lf 155035032051730) (lf 14027432133) (lf 3547567) (lf 155035032051730)) (node (lf 127555161325704) (lf 15436906723) (lf 3416479) (lf 127555161325704)) (node (lf 3959873587) (lf 62129856946257) (lf 3959873587) (lf 3959873587))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x8aa2ecc2d90689 0x9c4110c2210856 0x8f20a2c0a7028a 0x4fc110422b8406) (w 0x115423645db814e 0xd1a2efc2930bbb 0xa7c0c445e18666 0x106423642998532)) (q (w 0x14f62bf853c8bc7 0x25410b45e58ab6 0x8922f4c1f90bcf 0x162429445eb84da) (w 0x8ca2f7c5050bdb 0x13aa2f8c39d083e 0x8c425a85f38b12 0x17d604a81f901c2))) (q (q (w 0xe522fbc57f0af9 0x4da1c8c391084e 0xc24884930986 0x17e621883aa872b) (w 0x11aa2fdc0b901c1 0x17b425a45fd87b2 0x180620d82308bff 0x1634278860388da)) (q (w 0x14b429884a3094a 0x181e21083468c0b 0x314304c1f90461 0x18362c485868c17) (w 0x3141a4460f8af6 0x18141a346118666 0x181619980c506de 0x15a2309c3790731)))) (q (q (q (w 0x185622285870b12 0x185e29485890a39 0x158e25485630845 0x144230cc57f09f1) (w 0x185c1a045118af2 0x186e2b784e48c2f 0x18762a685610a5d 0xe2230fc5f309c1)) (q (w 0x15fc28f4621883a 0x128c2b684448c47 0x12a625484e08947 0x138a312c1610759) (w 0x115423446278c32 0x14862b785208c53 0x149425284e70431 0x18ae20c8468894b))) (q (q (w 0x1284316c56b0889 0x18be22a846a8943 0x18c622a828108d9 0x13ea319c58909ed) (w 0x18de15986358946 0x62231cc5f309ed 0x1284271463b83ca 0x18f60fc82190943)) (q (w 0x156231fc1f90431 0x14d428a46418b12 0x190e0c182f909b2 0x892322c15f047d) (w 0x4e41104647840e 0x60c24f84da8c93 0x192e214835889b7 0x1936271857f0ad5))))) (q (q (q (q (w 0x902327c29d0479 0x82c11e465182be 0x19561ec846e8ca7 0x89232bc42b047d) (w 0x6640c446598406 0x138e2bf84e28cb7 0xd0232ec53709cd 0x197e0fc84a5894a)) (q (w 0x19862a085610a45 0xeba331c3890682 0xa840c4466582c2 0x18ce31985868ccf) (w 0x1492334c6270569 0x4b42d6466b8a6e 0x13ec2b7856c8cdb 0x19c62c485468cdf))) (q (q (w 0x10cc11f46738a76 0x19de21083408ceb 0x161a26cc4d90305 0x19e620386418c82) (w 0x2a33dc16302f9 0x19fe066867d8192 0x1602340c639055d 0x15bc2c0461b8c36)) (q (w 0x6fc0dc82bc8d07 0xa04340822e8d0b 0x186630c857c8d03 0xf4a343c0a101f9) (w 0x14442a846898606 0x14b2288c3e705f2 0x1a2e2c6852d8ade 0x15bc284468d868a)))) (q (q (q (w 0x13be2b784ee8d1f 0x11b411786918b1a 0x1a562b384968d27 0xf4a34bc00309ae) (w 0xe361c683930346 0xf4c0ce81a302fd 0xc34a85128d33 0x7e410a469585f2)) (q (w 0x1a7610182268d37 0x1272117c1f9045d 0x1034344449d893e 0xe3c0bf8393033a) (w 0x10741c2440d8282 0x29c04f800a893f 0x1a8629b85308d3f 0x27c32346a389e2))) (q (q (w 0x1a962ed800b0c8f 0x8ba353c2090311 0x10741a046a98502 0x1ab621c844c8d57) (w 0x114a357c2970581 0xb2c2d746b1869a 0x1ac61d186b08d67 0x10c358831d05d1)) (q (w 0x1ad619983448d63 0x189e10b8627055d 0x1ac423c84250899 0x622358c3a70746) (w 0x186423246b788ba 0x1ae635182328c33 0x12f235dc5370a19 0x10dc22644bd894e)))))) (q (q (q (q (q (w 0x1afe29085808d7b 0x125e24c84970005 0x103c209830107a9 0x594353823c87ab) (w 0x1b0610182228933 0x18fa279c4a709e5 0x129c274463f812a 0x13a634b8182894f)) (q (w 0x10d234bc1470d81 0x62419c845d041a 0x11760a1813d0016 0xe1226bc4d70305) (w 0x144c17c46c3882e 0x99613281888a27 0x1b1613882690311 0x1a622afc5610abd))) (q (q (w 0xc0c16886c7803e 0x1b2621b838f0726 0xbc2365c53d0a0d 0x67c11246cd8d76) (w 0x1b3e04a8218833f 0x1b4605982930be9 0x8d2285c5610a15 0x106c23646d38166)) (q (w 0x124c24880028dab 0x124e14986d28923 0x2e42fd85ff0691 0x1ae41a446d38666) (w 0x1b5e1b184508d73 0x13ec25cc56f0971 0x8d236dc0e10db3 0x7e411946dd84fe)))) (q (q (q (w 0x1b8621083488dbf 0x1b8e15a86d901c9 0x10e40ae86c50d49 0x1b9604880e68d4b) (w 0x1b9e054836906ad 0x38425d865d042d 0x14162c485048cbb 0xa9a374c05500d9)) (q (w 0xd7c22846eb8202 0x181614986048ddb 0x1ae2377c27f045d 0x93c21a46f1818a) (w 0x98c232424f84a2 0x14b41a242518796 0x7060e0806a8de7 0xd2237ac1d50561))) (q (q (w 0x114237bc2370d46 0x10e422846f9886e 0x99613582648df7 0x190623486410809) (w 0x8d230fc61f042d 0x1bba31cc2b30c72 0x172237ec57f09da 0x10641a046b18d62)) (q (w 0xc0c1c7441988ca 0x1b6e36d82b48dff 0xccc0a781f90de1 0x1bc435285a08de3) (w 0x16dc0b085a905a6 0x10c35246f18086 0xf2416584188d4b 0x170422e86c88833))))) (q (q (q (q (w 0x10c24185c50832 0x15bc29b85810a4a 0x25410b84e509ce 0x1a942d0825f03f2) (w 0x12142d683a50746 0x1bc40b085a902ba 0x16721d2c6b10b92 0xe8c37883a50dda)) (q (w 0xe9637e857c8747 0x13ac20cc5890a75 0x119420b822f070a 0xf24165827f074a) (w 0x5842d4814f04be 0x120c2e284370b82 0x16b41d184390b42 0xe8e35885c9090a))) (q (q (w 0xe961b7828708d9 0x11762098301081d 0xb1416081e104c9 0xb1c0f5829889cb) (w 0xf6423444eb8582 0x15f620c85868a4b 0x16322c4c67908d1 0x61c15346798ade)) (q (w 0x1406b46a5830a 0x1a0c29f46b1800e 0x1b261c5868388ca 0x1bc6069833906b1) (w 0x188616586210681 0x153a37ec0d30015 0x9bc0c447018a6e 0x1acc1a0426784ce)))) (q (q (q (w 0xe7c30e83488e07 0xe74380850c8c3b 0x1c062bf85488a1b 0x1c160208043047d) (w 0xfe2383c1310441 0x1b2c1794709863e 0xf8c1f286428e17 0x1c3e2b7855c8e1b)) (q (w 0xe72388c1e30589 0x14c420f85370a9e 0xb1c14d82668a63 0x99c357454f858a) (w 0x153c0f681e30312 0x1c4e20b83988d5f 0x14c61a485310ded 0xe1229fc56f0a7d))) (q (q (w 0x12a42c346f78cc2 0x161e33c854a8953 0x15322c4c4550b11 0x1c0428f454d8ac2) (w 0xf24232451f873a 0xb2c1e486c88cf3 0x15062b085408d93 0x1c0607d801b01ed)) (q (w 0x114a38ac3b50df1 0x1c3c28447178772 0x1c662f685688a13 0x1c6e1998441068e) (w 0x8ea38ec2970311 0x18542ee471f853a 0x1c1e04487068e43 0xe2420cc4190a51))))))) (q (q (q (q (q (q (w 0xde416c82cb0692 0x1c8e04482208a53 0xeb232dc1bb0cb5 0x1c642204725807a) (w 0x1ca61b7871a8e4f 0x1cae21384310445 0x89a396c32b05ed 0xa397c4270862)) (q (w 0x91c153449d893a 0x199e15186668e63 0x1cce21d814b044d 0x8fa39ac1c30475) (w 0x6fe101822b037e 0x1cc239bc3790735 0x89a398c22b037e 0x1c3c2b6419f833e))) (q (q (w 0x1c00280d88adb 0x53c13a824081b3 0x1ce616c85b08e1f 0x102227ec4ff09f9) (w 0x199c115473b8656 0x1cfe1bc839c8e7b 0x1a2c1a3474185b2 0x1d0e22a836f074a)) (q (w 0x1cc610187310449 0x11ea3a2c29d0455 0x141417947478d6e 0x14163a082cb0a8e) (w 0x152a2a3c03f0475 0xdbc379454b8ade 0x1154364456f8b1a 0x130627f84c08de7)))) (q (q (q (w 0x18da3a4c4550749 0xfbc35b474b850e 0xb1a3a6c47f08fa 0x17723a7c26b03da) (w 0x10e4360475186de 0x1a7621c869c8ea7 0x1b722f5c0a30bd5 0x10e42064755818a)) (q (w 0x126e24d8002881b 0xda001c4950005 0x12bc03c40378956 0x1e62588078892b) (w 0x60a255c4d30305 0x143c17c418389aa 0x12c628a82f8895f 0xc4a17cc51705f1))) (q (q (w 0x14e41bd43138a32 0x108e2b2842286f7 0x108a24ac57f0929 0x158401b44238afe) (w 0xc4e2b08312806f 0x1e225dc5370975 0x15dc265407989fe 0x12ae2bb84aa8997)) (q (w 0x1312257c577095d 0x15e400144c58af2 0x60e2bc81828007 0x133a263c567098d) (w 0x159c28044cf8ace 0x12fe29a84be89a7 0x12c224dc5350935 0x13d426f44b18a6a))))) (q (q (q (q (w 0x126624c824089ab 0xad2206c3c30819 0x7ec27444df8c6a 0x31411844f583fa) (w 0x6ec0fa44ff84fe 0x110c326821683eb 0x199c11e450183f2 0x111433782ae8a1f)) (q (w 0x1cea28bc2870a2b 0x103a28cc1d50792 0x125a29ac3bb07d2 0xd1c1a5833705b6) (w 0x14e61b684b08a6f 0x13fa2b0c2cb0b9d 0x75431b456583f2 0x15de0af800a8acf))) (q (q (w 0x5ec11d82a10cb5 0xfa41dd85f902fa 0x187c30542a182c2 0x10222bcc27f03f2) (w 0x102619584410ada 0x15b61f481610755 0x8522bfc29f0589 0x7ac38e461f8cd2)) (q (w 0x18d616382c103c2 0x1a52326c1f70461 0x19dc10b4335866a 0x622334c4e30c46) (w 0x125a0f5c1eb03c2 0x9d415e466f815a 0xf5c1b484788e3b 0xa4c05986028e77)))) (q (q (q (w 0x80610082308c07 0x2ac0704757815a 0x10841184759811a 0x142628482f68eb7) (w 0x1d761bc83d90731 0x8c2337c0b70cdd 0xf241c2475f8166 0x1d8e22a86788ec3)) (q (w 0xb1c15e829d0915 0x1d9e06a86fc8ecb 0x1da60d781b108d5 0x1d32257c4af0a35) (w 0x121c14e82bf04d6 0x6bc0d682348a37 0x1dae019839c835f 0x1db60d881ad0e6d))) (q (q (w 0x1daa3b7c5410ae1 0x12f42ba476b8062 0x1dce22380e50ee3 0xe12209c3e90825) (w 0x1dc4224477586f2 0x1de61bc876a8eef 0x1dee1e6818f08c9 0x1df623083830ac5)) (q (w 0xe2a361c6c308c9 0x9e4157477f88c6 0x154c1f3478184b2 0x1e0e14182b28aa7) (w 0xf9a22cc45908d5 0x5941d545578aae 0x7b43a6478587da 0x146e243829d0a36)))))) (q (q (q (q (q (w 0xaba3a6c42d0901 0x39a3c3c4b909f6 0xa643a346d98db2 0x7b624381ed03c6) (w 0xeba3a3c60d08d9 0x1864157478987da 0x1e2e09782c68c33 0x1e3605482d306b9)) (q (w 0x8c23c7c53d0709 0x2a3c8c4f70be6 0xfbc23d47938672 0x1e5e18c83f88f2b) (w 0xaca3c1c1cb0f05 0x12417147998eda 0x8ca3cdc2f705e2 0x126c337879d82a6))) (q (q (w 0xe623cfc4d909ae 0x1ba3d0c30b060e 0x8ea3d1c0710032 0x12dc07047a582b2) (w 0x15b61dd856c8f4f 0xeaa36ec0b30db9 0x1ea623383a90746 0xba23d5c25f08c9)) (q (w 0x1eb6020831d06a6 0x11c6238824d08bd 0x892227c35f089d 0x115432047af8146) (w 0x142428c464187b2 0xfa40f645098656 0x1ec616582f283db 0xd5a392c03b0e49)))) (q (q (q (w 0x17b42f047b381a2 0x1ede2f685d88f6b 0x1ee6068867506b1 0xbaa3ddc48308a5) (w 0xce41ac8357063a 0xf6c16b83988f7b 0x1d3c14c82c08f7f 0x1f0e06285e08f83)) (q (w 0x1f1607b803901f9 0xb642ec873b0731 0x120c1df844c8e77 0x28402a80f48f8f) (w 0x1cd60e3873480ab 0x151e10185470455 0x1d823e4c36308a5 0xb2c331476186f2))) (q (q (w 0x13439647cb86f2 0x12d63da84b48e5b 0x1772394c0b50e51 0x11aa3dac6a10b22) (w 0x1bdc1a047cd8b0e 0x1a5e13886968def 0xd023e7c0a70e65 0xde41c3449f893e)) (q (w 0x115430a846a8fa3 0x1f5605c83488fa7 0x9d431747278e4e 0xb04125865a8faf) (w 0x17cc2b447d9858e 0x1f7611884450fb7 0x1a1a3efc1f9042d 0x12f4070468780b2))))) (q (q (q (q (w 0x1f8e13f82b28fc3 0x18423f2c3ef08fd 0x1dbc1c247e78bda 0x504110476f8886) (w 0x1fae1f484788fd3 0x15123ecc7d90441 0x17fc07047ed894e 0x7e43af45ff8692)) (q (w 0x1e463c882ae8fdf 0x8923f8c1e908b9 0x10dc3e347f38872 0x1fd628582f28f8f) (w 0x13cc3fbc2930fdd 0x4161b281048ff3 0xd961c285e50805 0x14922f2c3c50899))) (q (q (w 0x106c3ee47fb88aa 0x1ff614987208fbb 0xa4c3ffc3d90fa5 0x200e13687e89003) (w 0x9fc402c125055d 0x15d405987e0900f 0xce404347e1888e 0x2026065809d040e)) (q (w 0xe4a405c1a707a5 0xc6423f480d86fa 0xa041184317862e 0xf4a407c1f908ff) (w 0xef42284811834a 0x20561e284529027 0x1ca40bc25f0429 0x14aa031c32f00c6)))) (q (q (q (w 0x28c084432f8f1e 0x82c11f478f825a 0x206e10884229033 0x1ee240ec161047d) (w 0xe923dcc03b007a 0x115422085690c1a 0x80c21d8226903f 0xcec08180869043)) (q (w 0xcee0a783a08207 0x94a1d0c1411041 0xb9c3c948218202 0xfe21adc35b06ae) (w 0x76c31d41bd837a 0x5740ef817c8c77 0x208e1f483ae8f27 0xa2e14582910c85))) (q (q (w 0xe641ce81b502a9 0x209e1be8624904b 0x12723b7c3c90edd 0x8c2414c08f012e) (w 0x5434a46078c0e 0x85a415c215042e 0xd8407b44f589ea 0x4ec0f38178905b)) (q (w 0xedc413482f80ae 0x8cc01a8348904f 0x15d42b484f30bda 0x1a842f04831818e) (w 0x20ce30580c509e2 0xf9a41ac3bd0df5 0x1ddc07045518aa2 0x14a619985288eef)))))))) (q (q (q (q (q (q (q (w 0x38241bc0a50e65 0xa6c3d247878f0e 0x20ee16583889073 0x354322483d8a7a) (w 0x11143b880e68c8b 0x4fc00d817a8ee3 0x18ae3158346907f 0x113a3dcc7b901f5)) (q (w 0x1a44235444f8872 0xf14241844c9083 0x211618182d09087 0x36c1b14847803e) (w 0x1e260ae87889093 0x1d3c13282990e21 0xc7c17447118f82 0xfa43d4474f8756))) (q (q (w 0x212e104823a8f83 0xaba250c4a10429 0x109c3d4484d850e 0x120c1dc83e9089a) (w 0x1f061dc87c0909f 0x105418cc31907f5 0x161c2924851881e 0xc16182880a8b0f)) (q (w 0x1e4a34bc43b0d2d 0x9b43c747938776 0x1e261dd87888f1f 0x1e0a004c0090f79) (w 0x121c3884783824e 0x1ef640d83408e23 0x152429584250e75 0x202e09a82188e77)))) (q (q (q (w 0xb6419b80af0691 0x8643f68388815f 0x12d625a80e0866f 0x38a3f6c2d90731) (w 0xb40aa48538172 0x14c0af817a90ab 0x33c065800a90af 0x216e16c834890b3)) (q (w 0x26624884b30131 0x12ce065809d01ed 0x207242ec3f3075d 0x6d4203485f8856) (w 0x58438f4861835a 0x1f763ee846a90c7 0x1b3622286cd0ae5 0x3922f3c1fb0bcd))) (q (q (w 0x219e05a8865824a 0x5f2402c2871009 0x55a434c05302be 0x8fa435c49b09a2) (w 0xedc1d5486d8bf2 0xbe2437c37d02c2 0xfec20848719052 0x4ac02d80fa87f7)) (q (w 0x21ce26781548823 0xf0c37c487589ae 0xb0e09782c28df3 0xf941488841045d) (w 0x34c1ab484182a2 0x740bb48778672 0x694087401d82fa 0x1c2c1c241a7834e))))) (q (q (q (q (w 0x85c00a83948e17 0x5241c84395842a 0x11a418484028293 0x157c2b4860d07be) (w 0x84c1c544698ae2 0x15ac311853d0682 0xd1243cc2cb0882 0x12d243dc36b05aa)) (q (w 0xeb225ac125016a 0x2620b1c16305ce 0x564353409980ea 0x1202353c2410a1e) (w 0x2e4118487d8cce 0x2d41a3487f83f2 0x53c1d8488186de 0x217e068885e8763))) (q (q (w 0x182a441c03d05d1 0x2216221857509e6 0x1c6a1d9c3b30755 0x34411f4887818a) (w 0x14c606285309113 0x38a445c4550bf9 0xf2c321488d812a 0x224616c82f0911f)) (q (w 0x1f52449c0170439 0x3d244ac2330842 0x1d6c3ea48978142 0x17b42ba84f30172) (w 0x494159475b8ad2 0x97c33447d5850e 0x226e101823a9133 0x65e0c98197070d)))) (q (q (q (w 0x21c244ec0d10481 0x11ac10b815307c6 0x17cc30684e3045e 0x7e415684f709f2) (w 0xf8e12f84550502 0x227e02c813f02f5 0x1782450c42b0475 0x19d41ae48a3816a)) (q (w 0x10e02182ea8ceb 0x1192175c3dd0c85 0xf243e843dd88aa 0x126c26848a58262) (w 0x17f2454c825114f 0x163c33c84050556 0x19c42a685f70ab2 0x11541ec83c90a92))) (q (q (w 0x156604a86688557 0x1b2e1c286cb05e1 0x1492455c6d90569 0xaac3ae468d8d1a) (w 0x10742a587ec8557 0xf64292868d0b1a 0xb2c1a0468d85b2 0x382456c0950fdb)) (q (w 0xb2c33448af815a 0x12bc19648b1812a 0x115c12d8464865b 0x15a42f688a2895f) (w 0xb2c3b748a3888a 0x74c156476f86f2 0x8c245ac2611167 0x225245bc28b0cde)))))) (q (q (q (q (q (w 0x22e605c802f005a 0x22ee0ab81830999 0x190a389c7130bf9 0x53c1cf48bd879a) (w 0x105c1cd439f8482 0x23061ec8525117f 0xe6a3dbc7b70ad1 0xb42461c1b3036e)) (q (w 0x25c24b401f803e 0x49405a8776918b 0x23261878628918f 0x882465c3cd08c9) (w 0xb6c34a48cd84da 0x115e22b8464919f 0x38a468c28108d5 0xccc1a0834905de))) (q (q (w 0x12f4469c0b505df 0x17b42b586230aea 0x87246ac4470ad2 0x232a46bc25d0266) (w 0x96422b48cb84c2 0xb3416a869491b3 0x2304387865491b7 0x1c3e0b383ac8cab)) (q (w 0xa6e14b829b0311 0xc3c20148c1847a 0x12c41bd48dd860e 0xdee2b182d505b2) (w 0x158e13c828309ad 0x20a246dc2db11b5 0x236c17c83490186 0xd2246fc08f0666)))) (q (q (q (w 0xfa41d948e18186 0xb6c47043b386fa 0x80605f820091c3 0x146e2d4851b0b89) (w 0x2622f5c43b0bd5 0x9f426c40998186 0x16b428d85c884fb 0x1cd443e451b8b42)) (q (w 0x88421282710d8a 0x16a410180a3044e 0x238e2ce85a10b92 0x218a472c2890c85) (w 0x121c2e248e78406 0x23ae1dd882291d3 0x20a4418c1f91061 0x9ae135829891db))) (q (q (w 0xa62401c8030b81 0x23be16082c703ca 0xf0409e83cf071d 0xb0414b863a91e3) (w 0xccc47642c1858e 0x23ce3b5882491db 0x219c24e802f0691 0x219e199808d016a)) (q (w 0xab247ac3b71019 0x23de10a8395031a 0x23e612b825d09b1 0x23ee2ce80950b41) (w 0x1c9a47ec3790711 0x22e424e47278666 0x17ec07287590126 0x24c17745fb818a))))) (q (q (q (q (w 0x80411a8035092e 0x188c2f685fb0232 0x15ac2b484f3097a 0x31439384470aea) (w 0xbe428985a90b3a 0x98426c45fb86da 0x13f429c85150f06 0x7fc393c4470aea)) (q (w 0x111c2ba84f309fe 0x19b4095827f0b2e 0xd843e248ff8242 0xd0c3c780810016) (w 0x1c9a3c7c0a3087e 0xd8407e4727824e 0x7fc393859700b6 0x111c2ba84f309fe))) (q (q (w 0x3643c785ad04fe 0xd0c05188ff105a 0x17ee2fd85a9087e 0x23d2393c3c90715) (w 0xb24359843b0282 0x233445288028f1f 0x35c2b5807b0a7a 0x1c7c2e1815f0882)) (q (w 0x16b428d874511ce 0x219a28dc203045a 0x15d42b484bd0bda 0x146c46384470126) (w 0xda41a1836d05f2 0x1cf228dc59d0bf6 0x238c09c813f0cfe 0x8b41b4851b01b6)))) (q (q (q (w 0x199c3d2451b8bf6 0x17ee10182710d8a 0xa8c33386c50c91 0x146e28d85a08c93) (w 0x83c2ce88fb11a9 0x9e432147458a36 0x137c28a81cb03a2 0x19b41b6859704be)) (q (w 0x23920e8c1210256 0x182c280828f04c6 0x11042ba84f311da 0x334328427985f2) (w 0x1a1c33e80f68a03 0x2a1b0c34306c2 0xd8404dc09b0142 0x9e42d4829d0a02))) (q (q (w 0x146c3a281d1087e 0x238441441d186da 0x238424b42798666 0x85c10e81fd002e) (w 0x144c17c82790682 0x15d4253825f0666 0x15a42f6856b0c46 0x146c0e885ad0882)) (q (w 0x77c0f4818883a3 0x7461b681d084f3 0xd8621d81410d81 0x23020e8c1d10b91) (w 0x209228dc2210272 0x199c353465186f2 0x1d16324822a8d4f 0x1c6a3e2c0b50b35))))))) (q (q (q (q (q (q (w 0x1e3c39c48038152 0x2d42ce4739868a 0x1a7c324478f8e36 0x80c115823f02be) (w 0x74438d80a90f8a 0x1f1445185988f8b 0x1f160e8888703a2 0x28c3e187450b51)) (q (w 0x11042b485ed0152 0x16a23a2c5a10e36 0x1c641a24825818a 0x1d143e247198882) (w 0x7443c7474583a2 0x4b404d882c8f1f 0x10fc1a1829d0a02 0x1c6c41288030b5a))) (q (q (w 0x4842b185148a03 0x1d404b882d092e 0x97c054843f0112 0xd040fe88da80eb) (w 0x1d23e2c333042e 0x2a42d486a70316 0xd0c12f87c5018a 0x15ac3118575094e)) (q (w 0x17b41a28033088e 0x1c6c19984470ad2 0x1d143c781d10a02 0x974099821480eb) (w 0x1d1601c81748a03 0x11023c7c20b1039 0x80c40e85d30f6e 0x1edc06285aa8f6f)))) (q (q (q (w 0xccc2d1871b0152 0x1b0a2d1c07503a2 0x15ac43c85810a7a 0x175422083c90946) (w 0x158421886250776 0x174c413881d0b9e 0x1c6419982d305b2 0x1a52251c3330b56)) (q (w 0xb5405f8831012e 0x111c2b485ed068a 0x1c6c05483330946 0x16ae03a81d10b46) (w 0xd142d588db0681 0x15ac2b486230bda 0xccc2518447017e 0x7442d1871b0152))) (q (q (w 0x80c40e407580ea 0x2074218862483a3 0x7e412f82168947 0x16ae0d981568b47) (w 0x166a2eac36f00e9 0x1c8413a80b50456 0x1f0c03a871b0152 0x175422085690bda)) (q (w 0xd1405e88da8b37 0x188c1a083330bda 0x110438d856b0ad2 0x1ca42cc47198666) (w 0x1c622ccc0750b36 0x4b42cc459b8112 0x8840b882bc8e53 0x9d405480f504da))))) (q (q (q (q (w 0x1ca403a87210e36 0x17542cd85990baa 0x166e336859882e3 0xbdc2ca832b07cd) (w 0x16c16c81b70aaa 0x21ec31484b1008a 0x1aec19f80f5068a 0x15cc05485ed0c1a)) (q (w 0x1c64220871b0ad2 0x1d42ea83330e42 0xbde0b8859b0b32 0x188c2f687390681) (w 0xccc220856b0ad2 0x17540b882f70112 0xb3434a41718b42 0x1d440f817085ef))) (q (q (w 0x234049849c82e3 0xccc22a837a811b 0xf9e0a0880c86f7 0x1556413870910dd) (w 0xab21cfc275073d 0x7f41bd45958ed2 0x10121bdc2cb11b6 0x21c41a0459987c2)) (q (w 0x18a4187837b0b37 0x17b41a280330c1a 0x15ac2b483330c46 0x5c403a84410e36) (w 0xeec25140338baa 0x740a6817680eb 0xdee0c9813682e3 0xb042a781db04cd)))) (q (q (q (w 0x1d3c1d642c1825a 0x1c241d544a3877a 0x62404082528bab 0x176c21281390016) (w 0x57c36286590442 0x1924115823b02b2 0xeb2040c2030bae 0xcbc42d42538e0a)) (q (w 0xa8c2e4432f86f2 0x89436281590476 0x9a324c0810872 0x1742013c391060a) (w 0xb3c00a853d11fa 0x2d404c858b03a2 0xccc3a183a50152 0x22422a83a10b9a))) (q (q (w 0xccc3a140158066 0x10e439880998152 0x5404482a908ce 0xcc32440158b42) (w 0x168404483058406 0x208406b4015802a 0x8ec0ac815f0312 0x1a842c885dd04ea)) (q (w 0x2304054867f0bc2 0x8842ed84250272 0x80c1a1826d0cb2 0xdbc04485b3074b) (w 0x1a842c8846c884b 0x2a411d85e104ea 0x1b14398815908aa 0x80c112846704da)))))) (q (q (q (q (q (w 0x67c46087308c93 0x10e432447198406 0x1684044836f084a 0x1c6e0448080884b) (w 0x16d613685fb0b69 0x892132c83904c9 0x80c38d84390b6a 0x5421285a10112)) (q (w 0xcc2e340158066 0x17ee05a8742884b 0x1426165804d0a11 0x1b1409f867f037d) (w 0x80c05187af0d3a 0x1d1406b471b8872 0x1b140ac823b0376 0x1a7c38c47298406))) (q (q (w 0x119c04c823f02be 0x1ce621284390406 0x87e04f821f0e51 0xeb41bb85610cc5) (w 0x173c3e585d3077a 0x151c0af87050cce 0xd84098813901ae 0xccc1a1821f0ea6)) (q (w 0x8fa06bc09f0406 0x29c06b821f8aee 0x1c6c39c8305013e 0xc162128203002a) (w 0xe922b0c3c30dad 0x1fb2040c08106de 0xdbc2f0852b0c46 0x2c0af871f0bae)))) (q (q (q (w 0xccc0548081013e 0xd842e685db0406 0x146a040c03304da 0x27c10f43a58406) (w 0x9b42ed8081074a 0x20610180330b66 0x8942da836f0c91 0x17821d2c4390406)) (q (w 0x151c13a836f0f6a 0x28c06b80a90016 0x29c10f80a7013e 0x5404083a5013e) (w 0x99200ac3050406 0x542d040818406 0x7a4441817c802b 0x71c384831f0312))) (q (q (w 0x9041de85f90c4a 0x29e11f82090862 0x113206bc56f0e91 0xfb41d5421f877a) (w 0xc1635082ee84cb 0x16a21d2c12f0579 0x146e30283ed802a 0x15be1de83f30f51)) (q (w 0xb641c287e70a75 0xf242b785c306f2 0xb2c2e488430b8a 0x884362872f0aef) (w 0x16ce21280a30872 0x57402d81dd02f9 0x14641bf8597077a 0x9b436285ad0aee))))) (q (q (q (q (w 0x172442185c50702 0x15dc0c445b58872 0x16d41128431040a 0x1714393853d0ab6) (w 0x10e405185c91086 0x16cc09881390596 0xfb61f684250a36 0x1f1c1c98689071d)) (q (w 0x9c42e085c90786 0x10e405182210e5e 0x9c40a085c084e3 0x109400a85a90c0a) (w 0x1b14110427187da 0xcbc2e143ed8146 0x167405c85c50792 0x17042d482cb0666))) (q (q (w 0xd8c22883c5077a 0x109421c80150686 0x1da42cc401584e2 0x1034423838e865f) (w 0x10e41be83e7043e 0x21121f3c1410786 0x961c9838f004a 0x10e41a185610029)) (q (w 0x62200ac271084a 0x89411082050272 0x1682206c6c504e3 0x140a64015802a) (w 0x5ec0be81990946 0x6d4235451b884e 0x16661b686948aef 0xf52168c2d10719)))) (q (q (q (w 0xe36133826f07de 0x14a429586230f79 0xde4165833310b6 0xd04108838887ab) (w 0xe26311853d0846 0xbe409888290f95 0x1143d0814f02f6 0xbcc17887410ed6)) (q (w 0xb641c485070a92 0x54199837907aa 0x4d432f45298596 0x144c17c84971052) (w 0x18c434586b48b67 0x31c2d9836b05aa 0x2fe1658333017e 0x1a52142c2850b29))) (q (q (w 0xd0446e82db011e 0x17b4290855f0692 0x4d42bd85810b06 0xf2416586c90cf2) (w 0x237446742d58666 0x14f42f6855b0692 0xe1404780970a76 0xb2c16a84170dee)) (q (w 0x234a16ac3c90666 0x139c2f684bb0cd6 0xb5216dc21709c2 0x494070434984be) (w 0x14862c284bd06d7 0x14843d5841b05b5 0xb6e00a809504be 0x29a290c1cd09ad))))))))) (q (q (q (q (q (q (q (q (w 0xb430e459582c2 0xbcc19483ff0b36 0xb643d5833f05e2 0x142c29585f70c46) (w 0x16ce199885b0a5e 0x1a8427b88e111ed 0x13b427885f309c6 0x15e427f827f011e)) (q (w 0x166a2dac1f90666 0xe042da42f785ee 0x173626481368b6b 0x17b425d866b05dd) (w 0x128a177c4e109ce 0x173e1be84a382c2 0xf1c1a086bf0f55 0x174e1c9838f0592))) (q (q (w 0x4433484b701c5 0xdbc3464649802e 0x5e00b86688cbf 0x198e19987430b91) (w 0x1712344c0a90906 0x1a241a4c5c10692 0x1a2600a84250152 0x14a622a85290b85)) (q (w 0xd0c2e085c90b2a 0x147e0a7851e8d17 0x1192345c3c50d15 0x17dc21182150706) (w 0x2fc118438389c6 0x1154140838309da 0x16a42e085c903f2 0x1234345825f0666)))) (q (q (q (w 0x1a2421282a9002a 0x165c19586ca817f 0x170c208837905b2 0x17e21c1c3bd0896) (w 0x58440e824108ea 0xca4335859a8823 0xe14365802b0a86 0x170c1bc82d90e16)) (q (w 0xccc16583830822 0x120c2e283c9002a 0x97c2e085c505aa 0xd22015c483002a) (w 0xac00a85a9018a 0x109434480bf0906 0x2fe3e687368057 0xb6a16ac5fb0b91))) (q (q (w 0x120c2e283c9016a 0x1674212833305aa 0x2a015c02b0b82 0xef420842d58e0a) (w 0xe0e05486628693 0x105c1bb85b30ba5 0x14bc0a7854d073a 0x50c16c885b02f6)) (q (w 0x3242e7800b0b86 0xccc1a180ed019a 0x10dc1e18451002a 0x14e425a44238152) (w 0x87432481370992 0x167416d82ef0796 0x1f1c2e2842311f6 0xe0410780a90706))))) (q (q (q (q (w 0x1094015801504be 0xb6419980d685b7 0xd0c2e485950b86 0xbcc016839c85df) (w 0x16cc285854d082e 0xccc47080c30a5e 0x17bc178438385b2 0xbe41b68329068a)) (q (w 0xccc19f8383093a 0xd1604b808f05b2 0x3cc34c4383802a 0xd020d3c3d1034e) (w 0xddc164823f0a3e 0x69c1c783910862 0x215c16c83830136 0x1a9c09e85c50666))) (q (q (w 0x1f1c1a485c30ac2 0x11441a182db05de 0x109401584370786 0x5412f85b4834f) (w 0xae0d3802b0b52 0x190a0b4c1b902d1 0x17e411d41a787be 0x9d41eb83bd02c2)) (q (w 0x14943a886290b86 0xdbc2f086a10b22 0x12242e485c508aa 0x6e605485ad090a) (w 0xb6e22a865f0b85 0x12242e485950b8a 0x10940dc85ad090a 0x18142e441b98686)))) (q (q (q (w 0x6e42d685a9090a 0x212a015c02b084a 0xe120dcc63b056e 0xb2c1ea82b788c2) (w 0x216c295853d06f2 0x23842cd42ef8666 0xdb431186a111be 0x182c41984ed09e2)) (q (w 0x97c199857904fe 0xf4624b85628707 0x4a402681d51155 0xf561e186bc83ab) (w 0x7e430886a309fd 0x128c392851a87bf 0xef410f842702c2 0x9fc2fa442387aa))) (q (q (w 0x14a42e4444b824a 0x14f415b8388896b 0x12d42e183790e76 0xccc1a182cb0846) (w 0x17941e28015041e 0xf542e084250056 0x1bda15bc02b084a 0xccc2e283c9068a)) (q (w 0x170c00a83790596 0x5410783430846 0x170415b84250056 0x16b4015842507aa) (w 0x541c185a8856f 0x167215bc5ad056e 0x99c47743458582 0x15bc154c2a90cda)))))) (q (q (q (q (q (w 0x16742d486050b92 0x170c10f8427068a 0xd1441282ee8707 0xadc01580150706) (w 0x99c16342b7884a 0x76c16242c7825a 0x170a154c2a9053e 0xbba162c425077a)) (q (w 0x740a642ef816a 0xbbc16287c8868b 0x36c212802b0686 0x170215bc015056e) (w 0xac21282b707aa 0xaa609682a88057 0xade338860d0ca9 0x85c10c825d026d))) (q (q (w 0x54c17086b8858b 0x9f613b827c85c3 0xb82177c0b506d5 0x107c1cc42e1818e) (w 0xe0e03d823e86d7 0x5f21c4c1c30481 0x17541d644238c76 0x18fc1bd85e8896b)) (q (w 0x13fe31986d486f7 0xbaa28dc1cd11f1 0x13fc31342eb87b6 0x147e101883689ff) (w 0xe32225c0b30895 0x9fc298438d890e 0x4a402680e68a4b 0x14a621782428253)))) (q (q (q (w 0x136a27fc4ff055d 0x1d52298c1d3039a 0x28c2064561829e 0x15560e385548af3) (w 0x235c10e813509e9 0xabc28d82b28b37 0x5841a480a68a37 0x128c0208624814f)) (q (w 0x6ec0c444a3877a 0x13fe14384fe8b67 0x21ba2dac0450db1 0x7ec10b45558aaa) (w 0x64c12288ba8b9f 0x214c3ef81b31172 0x129c2f6887f0466 0x15d42b484f3097a))) (q (q (w 0x2e40fc863d088a 0x8740c682b48327 0xc3c2a941b384ba 0x9161a5862b0a6e) (w 0x18ac1a381b70bc5 0x29c22641b7848a 0x18340db40a7877a 0x3243c741b78bda)) (q (w 0x7d635281f4848b 0x181a187c4db0aad 0x15d42b484f30bda 0x7fc2744347888e) (w 0x154e06283468a6f 0xa5e21182971095 0x22a2211c8a711e5 0x226a057c2d9015e))))) (q (q (q (q (w 0x14c005455782c2 0x17b433880ae8ba7 0x76425584dc815f 0x60c12b82148bab) (w 0x55c43584cd026a 0x80411880c70a02 0x7e427984a7045e 0x55e18f83f6818f)) (q (w 0xfb40ee81c102e9 0x16c095805f027e 0xd2432b844c80bf 0x11420e0c161077a) (w 0x1dd2100c35f0c96 0xd2616587ed0cc2 0x25408c811b01c1 0xfde30a86288237))) (q (q (w 0xba2280c3c70f55 0x8fc1f583510e0a 0x2fa1f5c3ab075a 0xc1205fc29102a2) (w 0x1dd2182c4bb0cd6 0x1740be45e18a7a 0xb2c3ba45e3803a 0x17d63ed822e8bdf)) (q (w 0x17ee1f882e50751 0x181e1e583c90729 0x3e072800f01c1 0xccc2f784190bb1) (w 0xbe017839c8833 0x18dc22287db035d 0x7fc01684e8835f 0x8c411a800f01ca)))) (q (q (q (w 0x13cc3ab84bd035e 0x11aa0d7c4450aea 0x1d1c27b44a98952 0x182e1da839289d3) (w 0x59424c81c710d9 0xcac2cb4615830a 0x14041c8462b880e 0x87410b81310836)) (q (w 0xbfc1fd450184be 0x16400542fb85f6 0x5840bd885705ff 0x1642e943fb848a) (w 0x16560e085948ba7 0x1af2250c25f0941 0xb5c178463b877e 0xc34321463d8f42))) (q (q (w 0x192602d81788c7f 0x15d2325c08f1189 0xe1232ac4430ff2 0x12429b42ed85da) (w 0x39400787570462 0xfe2007c4b909de 0x70e1d683a90386 0x46e1ec811b0c51)) (q (w 0x1fb41c582130d85 0xb2c311853d0bee 0x85c04b8136870b 0x1e621c5c1fb042a) (w 0x2ba25cc3791186 0x19ea057c04b0092 0x68c42844ef80a2 0x1aa0ccc1850332))))))) (q (q (q (q (q (q (w 0x18ea035c0730636 0x78413341a38912 0x14de20d86788637 0x15042538583042a) (w 0x15161e487d10a8a 0xc8e1d4832306a9 0x128231dc4a7102d 0xdf4305465783f2)) (q (w 0xd7c37d460b886e 0x15f62be888a8cbf 0x198630c841b0f21 0x204a331c3290805) (w 0x1c24436466b86be 0x184a30ac3510c2a 0x1604338853f05da 0x1b1a176c3790af6))) (q (q (w 0x50c1c783930606 0x4b42bf82c68a7f 0x16062448716858f 0x20520b8c18502e1) (w 0xc6c31a46798912 0xd9c22f431b8a9e 0x21a127c24f086a 0x12424b4087841a)) (q (w 0x121c3f5420d8096 0x19c4306871286cf 0x1dac3ce445f87b2 0x10cc11c835c8c6b) (w 0x10ce30088d08473 0xb0a300c03510e9 0xedc0b141f383e6 0x34c11f42c386fa)))) (q (q (q (w 0x17842ad467b8416 0x146628c83c90bc3 0xbca344c18f035d 0xd34240468b8f1a) (w 0x14f42fb86c28d1b 0xfe60e383f88d2b 0x17861ec85e10809 0x188c16583c9093d)) (q (w 0x66c2d9449f8a7a 0x20fc34e419b848e 0x16ce09f8161077a 0x17e41d787ad0485) (w 0xf42121c3bb02c2 0x125a1e8c0ab0162 0xcda34cc0ab0162 0x91c32c4337883a))) (q (q (w 0x1074042822a883b 0x8aa03fc43b00fe 0x924126865900f6 0x80c1be807f086a) (w 0x694360407f8876 0x5940c48147071e 0x21603f843b06fa 0x59604282030705)) (q (w 0x51c1c781a50451 0x1cd40c441478876 0x2141d58165028e 0x1fe101837d00fe) (w 0x10ec0a580250e65 0xdf40b38252810b 0x21403f800b0406 0x1c3a03fc20306fa))))) (q (q (q (q (w 0x143c398408585ce 0x1fa0a3c203033e 0x49c2cb407f876e 0x100418885108297) (w 0x11b423581b102cb 0x18342ba84fd055a 0x97c22a87ab0ad2 0x196a0b3c56b0bee)) (q (w 0x16ac119419f8412 0x64423241a58462 0x802119c261055a 0xb94191420181a2) (w 0x93606687b88493 0x40a129c30305f5 0x9840d741038416 0x109c20641af824a))) (q (q (w 0x1a6a17dc6250f12 0x129c13183dd032a 0xc8e2b585f70aea 0x20121c1c4890d59) (w 0x232200c7490c66 0x39607380e5016e 0x12424e808d115d 0xe1a024c0e50096)) (q (w 0x13a4426408d831a 0x63618688c881cb 0xc3618583090c51 0x62220ec3230889) (w 0x49c28a446d91e2 0x82423644e984be 0x185c42d446d8862 0x10b41d8450f8666)))) (q (q (q (w 0x188c29e86208763 0x13cc33885f08b57 0x17922f8c5750ad2 0x5841f545e58912) (w 0x104e243841287d7 0xa5a30bc3350fd9 0x65c1ee429782c2 0x65e2fb853d079a)) (q (w 0x188612c81ff0f21 0x17cc2f686e10461 0x7041a888268cb7 0x19ec29f800a8383) (w 0xb0e2aa82c31142 0x2c06a82e700e9 0x5840f8867b003a 0x10ac23640758776))) (q (q (w 0x155605a834a88db 0x1a8e0f883bb0825 0x6be40380b3035d 0x1dca0c0c1810a21) (w 0x154a35ac04d0246 0x49c2b3455384fe 0x2743f946b984fe 0x1da432146bd840e)) (q (w 0x1b0e38885a08d7f 0x1ad22fac5f5088d 0x13f40d746c78166 0x11f20d7c4450aea) (w 0xe4120447d88b6 0x12bc32146c98076 0xf740ca821c8daf 0xcc2db419584c6)))))) (q (q (q (q (q (w 0x1e1423683ea87bb 0x29a236c37d076a 0x70430a40a78946 0x58437c8827014e) (w 0x7061da837d086e 0x16a40e0846d0df1 0xd4423a84528383 0x207418f84a307f2)) (q (w 0x10ac45086250756 0xc7e0b083bd084e 0x10c43128351014d 0x104423a823b014f) (w 0xef4226845102c2 0x8ec05382408823 0x29e1de845102c2 0x5840dcc1b90919))) (q (q (w 0xef418f8411089a 0x68415c806e88db 0x91c138406f8d4a 0x1ec0378189029a) (w 0x5f401c805d0016 0x584236801d02ee 0xfe41928797089a 0x1c243128431103a)) (q (w 0xc7c20880a7038e 0x1ba20d0c3bd0382 0x5f400581f50042 0x3ac07680cd052e) (w 0x20740d083fb048a 0x1e5c19286250862 0x10440e383f90e12 0x29c1de845102c2)))) (q (q (q (w 0x1b40fa41a1863e 0xb5414b817d0042 0xfec12280eb01da 0x6e4226402182c2) (w 0x1b60b083bd063e 0x16e42dd86f30b7d 0x53411282550056 0x2c098807b00de)) (q (w 0x1b400e81770bc6 0x29c22681610042 0xd441748321062a 0x1041de831f08a2) (w 0x2c12283628043 0x1b61de831f08a2 0x1b4358813b07f5 0xd44216802110fa))) (q (q (w 0x21b42fc87ad0082 0x11440d086650756 0xef40e08161063e 0x1b60ae885c8043) (w 0x16a2037c485043d 0x141c39640218042 0x3ae13084da814f 0x167445884f91009)) (q (w 0x68442f866a8343 0x68642785c904be 0x6842ca80990b6d 0x213c2e481c10b82) (w 0xfaa04cc0210b52 0x17942c084270856 0x841dc80990b5a 0x1ec16a40998b52))))) (q (q (q (q (w 0x102c0cd86650cb2 0x6860e885570406 0xb4c2c6852d0695 0x16dc17d874906de) (w 0xe4005807b01a6 0x74405481a102fa 0x172421c81610b66 0x1ab424485ad109e)) (q (w 0x16a404c85a10772 0x97c20040218042 0x1ee09284fe8073 0x201a04cc3b90705) (w 0x6862f484e309f2 0x5da0dcc15d04c9 0x18820e0c15d03b6 0x6b406341d184ee))) (q (q (w 0x7d612886d6818f 0x1672015c02b0b6d 0x99601583bd0cbe 0x2a42378691101d) (w 0xa041aa835906d2 0x48412f861e84e3 0x724098802301fa 0x2c02c801d02f6)) (q (w 0xd541ab83a30196 0x7e42e487a908e6 0xd7c22984290042 0xef4335842702c6) (w 0x6f41d381708047 0x59446841718e12 0x164c3d582ad050a 0x17cc27985f709ee)))) (q (q (q (w 0x53c354869309da 0x97c22a81710756 0x16840fc83970386 0x119c1de84270e2a) (w 0xd5a0b2c0210502 0x4841b4868710b2 0x97c22a86810d26 0x109c0fc83ab029e)) (q (w 0xd7c1de866b0852 0x5c601080230502 0xda4237863b0b25 0x4c400580cb06b6) (w 0x9c41d38177003a 0x5940b883d70816 0x58c12480230502 0x19ac22984270852))) (q (q (w 0x16840fc859d06be 0xac1de802104ca 0x127c19e8384803b 0x1b9c2ef40238792) (w 0xa4c276858b046e 0x7600e85ac82cb 0x26c343885901ed 0x109c0b1801d025a)) (q (w 0xac2ce835f0cd6 0xb2c34a401d877a 0x9ac272402b8792 0x1bfc305417189d6) (w 0xca446e82f0837b 0x16820e1c55b0a0e 0x2cc4324237906a 0xed41be81bc8493)))))))) (q (q (q (q (q (q (q (w 0x8dc424801c837b 0x9ae1f385a084cb 0x6d40d880b30c71 0x23441888181061e) (w 0x16142c988cb0c62 0x4a20c0c28108aa 0x10c42cb82250112 0x176c005816309de)) (q (w 0xabc0e482550c8e 0x60427e84bd0566 0x17240928281072e 0x841fe83b9109e) (w 0x17042d08439003a 0x12341de86ac82c7 0x114385418188ce 0x7740be837705a6))) (q (q (w 0xef40ae856f00da 0x22424f87a680db 0x2cc092806d081a 0x8416585a10872) (w 0x171428485970792 0x58c0c085c9003a 0x9ac2d085ad0b82 0x954383406d84ca)) (q (w 0x14f4015849f0e4e 0xd0c1b141638596 0x60611b801d01b6 0x10340f784ef0d3d) (w 0x58c283872d0b2e 0x17141658439003a 0x77603685a10132 0x1e8c1d7803d0015)))) (q (q (q (w 0xc9c0e281c700e2 0x7843cd8685057a 0x144c2cb84d3025e 0x58c28381c30e5a) (w 0x191c1de81dd0792 0x10e400e839704da 0x2642e281810596 0x170201ec5a100da)) (q (w 0xf62d0803d07ce 0x1b627085f30fed 0x4d4038c3370949 0x76c1a281c08133) (w 0x144a0c0c18502ba 0x70c0998135116e 0xf24011807109da 0x121424485c90b8a))) (q (q (w 0xf404a802103f2 0x1e2a038c2cb003a 0x8c2e241c183de 0x1b4425b85c90f82) (w 0x165c026812301c6 0x87c21380b30382 0x6042e0826700e2 0x254010820f077a)) (q (w 0x862038c01d007a 0xb440de813100da 0x1bc244853f0b92 0x25401081f907aa) (w 0xdf421b801d007a 0x208a036c071076a 0x684010406f829e 0x1b42d6825f003a))))) (q (q (q (q (w 0x186c3ef401d807a 0x183c3b1402188ca 0xcfc10b403d8ff6 0x184a036c4e30d2a) (w 0x236432182eb11ba 0xbac20240718792 0x68616485008303 0xf242fb853700d9)) (q (w 0x2014319888a80db 0x164c44541bd850e 0x7063fb829309e6 0x16820a4c19d0291) (w 0x5c42d041c584da 0x22c423185ee82e3 0x13241bd41c78a7a 0x82c32741db8936))) (q (q (w 0x12c04880e283bb 0x87e39185a083c3 0x15a4279860d0865 0x6ba11bc2810aea) (w 0xf3404641af84fe 0x28e05185a0811b 0x1682115c22b0b41 0x4e42d04207840e)) (q (w 0x88e11185a08273 0x1682113c2270b41 0x8942d04145828a 0x8a611485a0844b) (w 0x1682110c2210b41 0x2742d0409f813e 0x29605285a0813b 0x10f2132c4390b41)))) (q (q (q (w 0x10ec2d0426b841e 0x4fe09f85a084db 0x1682101c2030b41 0x9a42d04205840a) (w 0x5060a085a084d3 0x9ca0a6c20f0299 0x1b042d04271841e 0x9de3a985a084e7)) (q (w 0x1682142c6c50b41 0x1cf42d042978d3a 0x6fe0df85a08567 0x168215cc72b0b41) (w 0x151c2d042d18e5e 0xbee34b85a085ab 0x168218ac7e90b41 0x20242d0431f8fb2))) (q (q (w 0xc963e785a08643 0x1682193c44f0b41 0x1ebc2d043378742 0xd1625985a0867f) (w 0x16821a5c89f0b41 0x1a7c2d043518a3e 0xd5e38c85a086ab 0x1682107c20f11f5)) (q (w 0x17ac2d040818102 0xd6e1b085a086b3 0x16821b0c3ed0b41 0x17c2d043858c8e) (w 0xe8632f85a080bf 0x16820a3c1470b41 0xe0c2d0407f80fe 0xe8e2bc85a08707)))))) (q (q (q (q (q (w 0x16821d3c6bd0b41 0x19dc405416382c6 0x108436743af859e 0x4e00980110682) (w 0x17321a0c67f01e9 0xcbc0fa43b58962 0x17dc22a83c908d2 0x157c2b4860d0ad6)) (q (w 0x5c10e41f58ae2 0x15d4253856b012e 0xb941f88664802f 0x85c30d807085cb) (w 0x15242a281330836 0x1c612f806d0ab6 0x133c06e8855005d 0x179c2cd84d70ed6))) (q (q (w 0x843d58585094e 0xf2415a81cd00e2 0x15140998379012a 0x1b42a484b709f2) (w 0x9a4114402184be 0xb441c9402f840a 0x37612c80ea80e3 0x11e2075c57d0ec1)) (q (w 0x8c2114c45b06e6 0x1dfa088c1110226 0x1462089c2cb0a7a 0x116432142b58596) (w 0x7340e983290c1a 0x17bc2f083650a76 0x74e1ec83790596 0x1a62168c3351159)))) (q (q (q (w 0x121c3ca43b98dca 0xf9e4088220877b 0x15621f5c7670455 0x17dc12f80950342) (w 0xfb614a87d28343 0x18221f8c37105f1 0x8821fcc22f0062 0xeba1fdc131038a)) (q (w 0x4c447e43af812e 0x84419e877c8803 0x11242b585691132 0xb8e17187b08423) (w 0x1ec219ec13f0441 0x23da01ac02d006a 0x161c3ae440b83f2 0x18342bb822e881b))) (q (q (w 0x17f2148c2910be6 0xf64338860d117e 0xab409381d88823 0x108612f806c83b3) (w 0x4dc16f836b0429 0x85626380970c96 0x9c216fc13902ed 0x2dc2484247848e)) (q (w 0xb40d240ad815a 0x132c05686df111a 0x12f4253837b0986 0xb6222857509e6) (w 0x682056c0330b4d 0x2de2ba856b094e 0x7e401641a1888a 0x69602d8340805b))))) (q (q (q (q (w 0x4761b880670239 0x714138c0a50679 0x8ac2ef85a8867b 0x1c842b482750c1a) (w 0xdf412743418882 0xb4c3d885c104da 0xfec47e424f86ba 0x170c1ac85c10596)) (q (w 0x15cc29e86bb049e 0xd0422083690ad6 0x1141908339040e 0x93e233809d01ea) (w 0x172447481630c59 0x89413685c1049e 0x81c1908859063e 0x16dc19e800b013a))) (q (q (w 0xd12127c12d038a 0xd7c19383a70576 0xcf4005824f0b8e 0x10c4112424f8b6e) (w 0x14c07a4225884e 0x100215dc0cf0146 0x4b415d431f8596 0x89a127c5b7049e)) (q (w 0x1be2103c09d040e 0x3440df42bb86be 0xb6e00e82da837f 0xaa2127c015049d) (w 0xb042d442a9890a 0x122416d85c48583 0xb0615482c10b92 0xb02154c2a90b91)))) (q (q (q (w 0x2a160c2a90c0a 0x34412680090e02 0x19e2126c35f003a 0xb6e16085b706be) (w 0x22193c4850b91 0x261af801d0196 0x170a065c2db0b89 0x7414980cb01d6)) (q (w 0x932065c2cb0552 0xb042db85a9025a 0xaec2e040cb8196 0x32e16085b70196) (w 0xdd42fd842d06cd 0x1a8c1dd830105fa 0x121c11481ed0a6a 0xec411a40eb87d2))) (q (q (w 0xda427982d306ce 0x111c1a385750eb6 0xfa4442824f0b3a 0x31413a801d0b8e) (w 0xa742d480eb0b6e 0x104c18b82fc8453 0x11ec22d81ed08ba 0xeec24383e90452)) (q (w 0x8a62a985b683db 0x89407b81070641 0xb9c1a683530016 0x53c475834b0756) (w 0xfa430482350146 0x4841a241078776 0x1e2415785d3069a 0x8941d182550f26))))))) (q (q (q (q (q (q (w 0x3e2154c0a3084e 0xeac1a6836102d6 0x28c15483a90372 0x6b4435416b8776) (w 0x8bc20582ad026a 0x3040b5825f0cae 0x129c08380a90176 0x16742ba84fd09e6)) (q (w 0xfa41cb81af088a 0x16b41b4822904fe 0x41e00e85c703da 0x8842e081310225) (w 0x1922089c255062a 0x4c42cb814f0392 0x1284274822f055a 0x13cc27e81f904be))) (q (q (w 0x167413f84450aea 0x28c0894135835e 0x17c42c80f48227 0x484093859700b6) (w 0x4d40518113055e 0x15ac13f81af0b3a 0x171c222857509fa 0xeec0f685ad003a)) (q (w 0x53c44a41138b52 0x2e41d483ab05a6 0x8d4169806e826b 0x4d43a682750eb6) (w 0x15d427983e90172 0xcfa037c5690bda 0x10c4213825504be 0x13cc063822e826b)))) (q (q (q (w 0xb4c062865a818f 0xe8a0b5c27511d6 0xab4063816b02ba 0xdf413a85c1026a) (w 0xfa41cb84270e9a 0x16742ba84fd0ad2 0x16b4083844500de 0xeec00e85c703da)) (q (w 0x1bc2b083aa80df 0x16dc222857509e6 0x16a41dd83e90226 0x742e381ed0b5a) (w 0x11dc3f8866680df 0xfa41b9824305fa 0x31e03783bb05ca 0x95412f813904e5))) (q (q (w 0x26c41781a4820f 0x494093859d0b2e 0x9d408385150242 0xb9c063887d0e9a) (w 0xfa41dd866502c2 0x1bc2b68427085a 0x742e381ed0b5a 0x914434800a818f)) (q (w 0x20bc15781250b3a 0x13a42ba859709fa 0x41c13a82df088a 0xfa443e874d03d2) (w 0x7b42d6842d02c2 0x15b4213801d0b8e 0xa82083c3bb00de 0x44e03782450ba6))))) (q (q (q (q (w 0x11142b485ed0aa9 0x41c1b481130b3a 0x199416980c70b6e 0x171c1f483bb00de) (w 0x344159406f803a 0x2344188830e818f 0xa12083c41b0daa 0x4e41b0411382b2)) (q (w 0x5ae092859c826b 0x324005805f0295 0x16c07a405f819a 0x17c0a580a3034b) (w 0x191202fc16b0242 0x4ac02a41b98406 0x8a614f83bc80ab 0x1c2117c12f0635))) (q (q (w 0x4943f1407184da 0x2fe1f280be8487 0x206a009c0930025 0x541bc85ef08c2) (w 0x14ac29e88fd0a1e 0x56165833310b6 0x24e31b8689055d 0x91613681410725)) (q (w 0xde43a086731075 0xa860f882c684e7 0x41a154c7690ba9 0x8c411a81ff036a) (w 0x115414088d11196 0x38c0088218820f 0x19ec00540118122 0xb5c30b423580b2)))) (q (q (q (w 0x5640dd82408567 0x5bc40c800a8377 0x12620b7c05900a6 0x189414d82e90082) (w 0xb061ed86628083 0x1c72163c15f0475 0x7dc102823103d6 0x60c12d838a83d7)) (q (w 0xa1c0b34183898a 0x57c06a824082cf 0x81612e88b281ab 0x7f604581fd0431) (w 0x165a10cc1c902fd 0x976336812b0d72 0x1702043c101010d 0xfaa16dc3c30bde))) (q (q (w 0xa3430042df853a 0xe641cd888b065e 0xf642a4855b0b16 0x82413c42e588aa) (w 0x41a13cc88902fa 0x15a427985f70c1a 0x89a083c5750ad6 0xc7402142e98282)) (q (w 0x1ecc44482010087 0x58411a4201803a 0x8fc0a78504861f 0x16400580c90416) (w 0x170c16c804500a6 0xf140bd4311803a 0x1d043b0814f0b8a 0x147429186710a82)))))) (q (q (q (q (q (w 0x2243e587ed0262 0xccc16580a901f2 0xc4400e85c3002a 0x114218ac6f90b82) (w 0x5218bc2650786 0x170c18b85c1018a 0xc5e18a85a9003a 0x3dc07d80530135)) (q (w 0x16a41ef831681ef 0xb6406585ad062a 0x5ea18ac01d0b86 0x1eaa0b4c17f02d2) (w 0x1874178841707fe 0x9c0a782c9073a 0x3640a1835102f6 0x14ac2fb82d90686))) (q (q (w 0x216c297854d0a16 0x159417440278152 0x20e06480830b52 0x16a40bd85650281) (w 0x20c00580cd007e 0x17243e385c5004e 0x10dc27985910e92 0x170429986a10786)) (q (w 0x3b4074801510b6 0x16b400e85c30152 0x9e18a83330196 0x3c417982c900e1) (w 0x14940a7817b008a 0x142c1e185650282 0x14cc29785c109e6 0x16b40628611002a)))) (q (q (q (w 0x742e182d90196 0x42201fc3150666 0x1f1c35286eb048e 0x56413a86f50b8a) (w 0x52c105823f047a 0x14c02d800b0b2e 0x10dc0a3825f01e6 0x16b4013803f0b52)) (q (w 0x194a038c3150196 0x57c158800b04ea 0x5fc0bd81210392 0x97c1e1807101ea) (w 0xfc2d48437028e 0x1c606585ad004e 0x176405e836d05ed 0x17b431188e110b6))) (q (q (w 0x51c03884f709f2 0xccc00e85c30196 0x10dc01f85a9004e 0x5ec0af809a80e3) (w 0x16a418a807101e2 0x5f2038c3c3007e 0x20e120823f033e 0x1724353813d00e1)) (q (w 0x170c16c833301ae 0x16a406585ad003a 0x23ca038c027007e 0x19c421140c5899a) (w 0x20ec3e5853b012e 0x25e1bc81310272 0xf14066c1e902fd 0x1344338865081b3))))) (q (q (q (q (w 0x1d8420c853b0a72 0x25c06c85c50792 0x5416580c3017a 0x1a9c03885c10622) (w 0xfc2d480d70b92 0x170c16c80cb0b5a 0x1c60138333003a 0xc01f86710189)) (q (w 0x9cc047853b0062 0xde400a87cb1076 0x4c409f81430b82 0xccc00e85c305b2) (w 0x2242001c071001a 0xb2419583770a1a 0x6740a48597071e 0x5ec0bf814f03ce))) (q (q (w 0x171416c83c3086e 0xc600e85c301b2 0x30c05e85990831 0xc42e080150792) (w 0x172435380d90b8a 0x742e182d901ae 0x32c2d6800d0666 0xc0388059004e)) (q (w 0xc01f85a88007 0x9e16085128007 0xf64338839f08bd 0xfe00184248063) (w 0x1c60b083bb02f9 0x50c0af867d0d4d 0xf040bf817d027a 0x1c42e187370b82)))) (q (q (q (w 0x72c2e2859700b6 0x7240d881ad039a 0x1c414182ac80e3 0x19c42ba84fd04be) (w 0x17d2038c4450ad2 0x25e2e1824f02a2 0x77205ec25b0b9d 0x81c00540c38192)) (q (w 0x316029805902e6 0x4e4005866705a9 0x20c0bd40c9827e 0x17041e1838e8107) (w 0x742e1837706f2 0x8ec0cd817681af 0x18a4461863e81b3 0xde4386846b0c26))) (q (q (w 0x4cc1c340e988aa 0x98c1e68683079a 0x99c0f1857e81db 0x5642944109825a) (w 0x51e14e82670452 0x48c02280630b2d 0x2543bb888d0242 0x1f9422d837505fa)) (q (w 0x2a413381e30452 0x111c2ba84bd028e 0x20414e81090b3a 0x1e7c09985c080c7) (w 0x1fbc22e82890782 0x1f9422d837505fa 0x78c14f822907de 0x22c04882670356)))))))))) (q (q (q (w 0x7143ef81f90d36 0x111c2ba84f3094e 0x4242ce80630b52 0x18e0f685c304aa) (w 0x9d40f986b50b2d 0x111c2ba84f30c12 0xa842ce41098166 0x51e0f882be8267)) (q (w 0x1f82084c1090265 0xa640908139043e 0x16740f882bf0d86 0x51a084c109049e) (w 0x4242d48133853a 0xa7406a406380c6 0x62409c817e8213 0x21da01dc15b0076))) (w 0x8d400586f10086 0x10e029805901e6 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,16711360599),(4,136903627317395),(7,1042364253457843256099583762454),(8,93097618525725993520513029),(9,12545173107946461143045),(10,56631627538454),(11,207261968801797),(14,2040039),(15,13691822217),(16,34155954888291758402437145),(17,229255758520373),(18,9003056068993060470933),(19,1783627770162413671),(21,229255758520380),(22,36573769629523772147179524),(23,1098981124422664244),(24,124828343059151210662387782),(25,991319),(26,180326685270023),(27,128450951049373550557331463),(28,572004985794371609),(29,8560127016500154392628),(30,4685981958111746572348),(31,1253463),(32,574474002033391397287658709164),(33,8486470648442398122121),(36,1842126182913671193),(42,84122707042437),(47,100609676443681),(49,9445881516149851037817),(53,7637744768020833730696),(54,1878063173798953013),(55,17114734823),(56,77075773197880855387086895),(58,1085494518219284663),(60,130869245464505973024653331),(61,38386863053417298377515028),(63,127008962437172),(64,106115557154868),(65,1044935730005196936),(66,8560329705974398378119),(67,945858736152543379),(70,1603336999258169389),(73,792318197547042701465830498326),(75,69520355760170897034895407),(76,3726548576804404363269),(77,10268876934),(78,84122639949876),(79,10000425012),(81,10268876852),(82,84122639835188),(83,1873559571956703249),(86,117659958976566),(87,124825391345890242318245897),(91,13909889992588995764249),(94,169328750534676),(95,4686022490508392587311),(97,1148524020133732499),(98,1099006412451815476),(99,9408807852128613900340),(100,1148518521367576628),(101,16711688345),(102,1085495065156288648),(106,118210252169351),(107,1121530463472877667),(108,8560140531148065652900),(110,224854490456110),(114,38387896201692564689485856),(116,115465624213967646526750764),(117,1148550411634532545),(118,549494686453506093),(123,118757994471574),(129,986388933775622291),(130,122608030015634),(131,933445177148479586952867667990),(132,1148536115432972423),(136,1396146124410331163),(137,103916131115060),(141,945870819507385512174356439065),(142,86442881931259165788028945),(148,1261043631469527057),(153,9445881516148374601911),(154,95669122703412),(156,11611185204),(159,11074052148),(160,15369281588),(162,11610923060),(165,9664208929),(166,1026915284114505781),(171,1080995317645107374),(177,229255758520372),(178,1030031402612741356131040247846),(179,1697926885352677429),(180,8560325178182092259462),(181,10201079841),(183,1049439328760152201),(184,9445881489757880590388),(192,111225344855151930929184812),(193,14500528005600076218412),(198,210015244378183),(201,36573769570976976991363092),(202,14020912674527034843156),(203,1878070870380658733),(204,77380624486820780614983845),(205,12819341489),(208,8560320641040715784217),(209,136905372770497),(210,720660063086346385),(211,4685981962506907009068),(215,66524816007193),(217,96725429056282854917668884),(219,1022576859977026962898790039556),(220,118209782014004),(221,100617193644182),(222,4685981958109330374681),(223,968374536943902772),(224,4685981958108659228697),(225,1873559574641500228),(226,12953559092),(227,1878057676240756761),(232,292766415063351318),(233,38387564223370526038958142),(234,4169256927621164466193),(236,6491123774564741352065623545708577),(237,762601289374665167700632846340),(240,1261037034399776773),(245,6288024878813300165131376854990870),(246,140203907670209),(250,1697926886091169845),(254,1387137824704372755),(256,616564265231618854615311073433),(257,12282388532),(258,11806425149670294986797),(259,1098968479300739124),(262,218254735982601),(263,10200981525),(264,36574027888451551339388965),(266,540427887870516190832038155912629295874069),(268,127554355789873),(272,103365100077108),(273,1098981675118133300),(274,124807187431476),(275,1098976176620339252),(277,104465886789684),(279,140750441865361),(281,14020966714974589665325),(283,13909417049207180025878),(284,8191322751510859112615),(289,1441187618577842201),(290,1044961022799544372),(292,1261043633482833928),(294,1121514516997472409),(295,12953264180),(296,1711434936193818669),(297,628946386297930151885222052014),(302,725163660767273015),(306,16712114228),(307,12953559214),(308,12685107252),(309,136355885383733),(310,16443547700),(312,103364361756724),(315,1121499673590530100),(316,72846340889406145347920008),(318,1819489987813892140),(322,12685000756),(325,572000037857845292),(328,15237582629110666403887),(331,1121496923536261172),(332,140200686117036),(333,106115691372716),(340,945824577910313283531749818384),(341,4685981958111746375745),(345,102762495151425260387090436),(346,508963389520224273),(347,124828343059151210662387806),(348,124807187562548),(349,136904567349401),(352,1657386792527913039),(353,5152326320672602235073673263767718),(354,762659319474267695125717221380),(355,104465887019143),(360,102762421260856278850256900),(365,1603418372178804839),(367,9408807857626910064692),(368,3800421137435417001991),(369,812187196989098754494911545350),(370,1030004500249659759241908895788),(373,508967787700895788),(374,14056914439506230026321),(375,1261055728781828116),(380,3342414),(381,125906363719732),(383,84122438541446),(386,1932092070575652884),(390,210015244394575),(391,8523364136589280223366),(393,128452427041132916653998094),(396,1144045712428376238),(399,195724143550565),(400,968358592548855860),(401,1697926882198462509),(402,125906027847732),(403,141303955857534),(406,61578087612432),(407,115465993148859566883962927),(410,45634967093252),(411,125906363514932),(413,13208620918393862373446),(420,486445391383511060),(424,1031424930250530868),(426,10000318516),(427,9372044968368912105524),(429,125906699345972),(432,95668518723636),(434,34156213174253781957345348),(449,1121528813937238068),(450,134153036259380),(452,1076464776828543126),(454,77077913376036608720478384),(456,1062977070777794724),(458,762601289559132622183368638470),(464,1121523864993734708),(466,869299194305052817),(471,1531393204875075589),(473,1148550411634647206),(474,450402846643625988),(476,119996218012141597053083656),(488,2398360480549699772420),(490,17181909221),(494,1753209),(497,4685936901221664596016),(499,8855504620653464682548),(502,69827109437487),(504,27381456991),(507,69827109437534),(508,1396149973036736519),(516,544997684566949905),(517,53175367061162214819954162226277007366),(518,38387896287281850947977286),(520,15237582624166085378086),(526,572023676820955181),(528,1878063173798993973),(549,35737819324441),(555,208914457526331),(568,141304090280127),(574,1153061707239350462),(575,11437553318590417354774),(584,213856219611140),(585,1396185707164516377),(586,126033542186047456325828627),(587,218254266122244),(589,222652312633348),(590,224851335888900),(591,229255758520340),(595,3547445),(596,1391682112034029630),(597,213858904293420),(599,208914457518133),(600,3317838),(602,76775645027646455489609894),(604,108210667235642776568061984),(605,3514649),(606,3547417),(607,3318043),(608,3547423),(611,3252517),(615,3252519),(618,3350833),(619,217707194990636),(620,222105241501740),(621,224854020571180),(623,544971293066657824),(625,3416373),(633,3547447),(634,762589200042650530362150666244),(638,3547457),(647,463918594938552340),(648,504464188006580270),(649,3244110),(650,544971293200973856),(651,572023677492101152),(653,122113314206227216940310560),(656,14610330248873878364204),(662,3449175),(664,1842034374364053553),(670,3416421),(672,3481957),(677,3449191),(679,1153027619761291424),(680,14462751817976295047214),(687,3481969),(689,217707664891948),(691,4464621008333893271569),(708,4685981961959567392816),(721,1387144423049437204),(725,229254952681492),(730,1445730799080120340),(745,10268852361),(750,210015244501054),(751,210015244501047),(752,38387564223370526038982704),(756,1387141674270367769),(759,195720318345317),(760,13909308940825219350550),(761,3383607),(762,544969643463712806),(763,3416445),(765,9408884439714182652111),(767,26297162157915840696205332),(768,2619698896935045136423),(769,14094708658023879335961),(771,762605220375858815798784180230),(772,1396149973036736534),(774,3383679),(780,4501491978483175751712),(785,3416405),(787,19647332235247982129446932),(789,1657403835293745200),(791,210015244632126),(792,1720444882952658999),(794,108210298300759652438523911),(798,13209345994085242626116),(800,4685981960860659859504),(801,42884846174252),(805,218256615055366),(806,1396214294936739862),(809,104465886789779),(810,572023676820955161),(811,544971292731154468),(814,18135842874288826065534996),(816,32643395485580735895830550),(819,140200551833772),(820,1878038432035807252),(822,10805780544),(823,1787959290313760772),(824,3383655),(826,8191322751510859006102),(828,136905372664001),(829,118209782268051),(831,100615582834820),(835,118757994471557),(837,99140108531157692535988232),(838,77078245444445487419154622),(839,3449161),(844,218254736023556),(850,139650863194285),(851,140200014872726),(853,186923621056532),(855,1153054008711504032),(857,125357211033664),(858,66522131382289),(859,140204578291884),(860,544997681681326097),(861,3514697),(863,115457101795673847795949612),(867,66524144672785),(868,104465886683271),(869,3984951637365066612804),(870,66525822763076),(873,3210048751038095368212),(877,19647258394216945212899348),(878,1396151622304055321),(881,19647258394216945212899336),(886,1121530463204860057),(887,1396151622304178214),(892,16711983320),(894,968374535333134468),(897,12544812896396155289620),(902,572018182484082732),(912,69827109306430),(918,1477242804748099601),(923,1612349146651205670),(927,1612345298226036774),(933,572023677492002848),(940,153933775577107),(943,1396149973036711961),(944,1603343596663906372),(945,1711437684973281340),(946,74962256122560483874439328),(947,118209782145156),(950,1612345298225864751),(951,66528037625957),(952,544953148775759880),(953,544953148775776264),(955,544953148775776276),(956,1612345298225651719),(957,1711434935388479533),(960,175926223003680),(961,175926222905361),(963,19647332235236435579551764),(969,132506654728328),(978,104465887019183),(984,180326685523976),(989,1148554810352271576),(991,1612350795918622799),(995,140204444623077),(1002,1441221704109391897),(1003,210019539738734),(1006,115457101791187840623108118),(1007,1387141674270367764),(1015,1396149973036736537),(1018,233650919079944),(1019,1396185707164639257),(1021,1720444884228038750),(1022,69827109306423),(1023,572023680713678910),(1024,572023680713678903),(1026,1441221704109490201),(1027,1441187618913443865),(1041,9408924972660920205478),(1044,224853684822022),(1045,93090166072647063198384134),(1053,195719848542244),(1054,229254953189412),(1056,4686022490505305563183),(1057,140204444647665),(1069,1540287703248683030),(1072,1657386790648406055),(1073,1148544911525994674),(1077,3763342978061292322820),(1081,1787958741967364102),(1086,9408965508355497320620),(1088,1540300897388216345),(1093,1720444884228038718),(1095,508966686511546414),(1097,11363505130768278126597),(1099,720660063086248069),(1102,968378385771577497),(1112,1878056573977665561),(1114,1441214007528112173),(1118,490947889955553326),(1120,869295345343234198),(1125,1711434935388610605),(1138,351315409242538028)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722623,get4 s2722623 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722623 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x5da02cc53d0bdd 0x126c28d403b8076 0xb120a3c3d101e7 0x1efc10a84c7083e) (w 0x526175864309ae 0x4840a580890349 0x62c0a48781017a 0x5c27e84a70ce2)) (q (w 0x1c42ba85690d4e 0x1104068825f0ede 0x170c2d685c50b52 0xfe01f85b68293) (w 0x6fc09a41498292 0x5242d480c7818e 0x158c0794135807e 0x6cc10680b10026))) (q (q (w 0x4943ac87770ee2 0x16b42e2859d041e 0x15d425384bd09fa 0x4d4224856b0c46) (w 0x3ce29882f88027 0x1dbc2e08355066d 0x4c0dc85c30b8a 0xe52009c3dd0b52)) (q (w 0x81412f84210176 0x1bbc13f81530c12 0x7e42e185ad0b8a 0x129c27984fd0ad6) (w 0x4d600984470aea 0x3d411380a90c99 0x9b40a0825d0146 0x165c02d81630b82)))) (q (q (q (w 0x15ac2e2827f0d72 0x16b4220857509e6 0x24a09ac013026a 0x16b42ce827f0166) (w 0x5ac220857509fa 0x4e00981350b5a 0x77c01d82ff02fd 0xf040518361005e)) (q (w 0xbe0a0826d040e 0x137c157808d04f9 0x13f417c84b101ba 0x11042b5853d0aea) (w 0x11c0328036811b 0x192c2e0877905ba 0x5fc2cb85630782 0x85c2e9813b00aa))) (q (q (w 0x7dc105814f0016 0x9d411e824101aa 0x34435381e90316 0x11e02d814a806f) (w 0x22404d802909e9 0x1454090804701ea 0x344353818b006e 0xcc2db857100e2)) (q (w 0x15a43388575094e 0xa6220825f002e 0x1bbc13f81530815 0x168c047825f0702) (w 0xb2c10885ee806f 0x16a432b80370b82 0x13cc27e85ad0052 0x15ac29e8575094e))))) (q (q (q (q (w 0x18f404640298882 0x170416583790972 0x19c42ba84fd005e 0x11042b986bb0ad2) (w 0x9f40d581d8806f 0xbe4258836109aa 0x18f41e6813108c6 0xb2c1bc85ef1076)) (q (w 0x16a401b802f0b82 0x16b41fe8029018e 0x15d427e80330b6e 0x15a4338856b0a7a) (w 0x170c22085730d76 0x17041e080b68053 0x11042b585ad038e 0xd6c08980d8806f))) (q (q (w 0x11e10183c10282 0x17bc25c863d1179 0x11c2e082cb06f2 0x15d427e805f0f02) (w 0x15a4338856b0a7a 0x11e22085730d76 0x167402381af0b51 0x16b4014859d006e)) (q (w 0xed2009c0130b86 0x106c20f82510f7e 0x129c00b8217043a 0x17dc2b486710aea) (w 0x118c16040178ad6 0xde355839a8053 0x5da023c4630301 0x174c44b4055829e)))) (q (q (q (w 0x30c02fc0d10016 0x1962d4812d0212 0xb7406081530be1 0x192c303802680e3) (w 0x9e0fc87df011e 0x7bc2cb84630811 0x15c42af80270392 0x2362238575094e)) (q (w 0x9d404b80290c85 0x98c12d808d057a 0x15d4253802704aa 0x111c03885710abe) (w 0x1942e2812d049e 0x165a013c0130b86 0x7240e78765025e 0xa423186430302))) (q (q (w 0x2f400b825504c6 0x10fc2e2820f0ede 0x157c2ba84a70b52 0x88200bc4410ae2) (w 0x20416f813f06aa 0x5c2e140658212 0x9c00985a900ca 0xa41478642802f)) (q (w 0x17a43f780bd04c6 0x13cc2e2859d041e 0x15c42af8575094e 0x7ac11140298882) (w 0x504136812f038a 0x2cc36385c10b2e 0x13cc2e2859d0ede 0x170c01484410aea)))))) (q (q (q (q (q (w 0x5e0098027002e 0x4c00b848700c5 0x4e4066401387ba 0x9e022817e802f) (w 0xe92014c19b02e9 0xc04198406383de 0x184039806b0352 0x13c19482e280cb)) (q (w 0x21ac28184ad10c2 0x182405d849d0922 0x1bbc13f86b9006a 0x17042e28035875e) (w 0xedc1a183970b5a 0x188c2ba84a709e6 0x157c2b986bb0ad6 0x13e2d484450ae2))) (q (q (w 0x16c173809b01e9 0x18242cb83ad0152 0x1bbc13f86b9029e 0xdf42e2825d09e6) (w 0xd42e0405b8b5a 0x16b42ce85c500b6 0x129c31186bb0abe 0x15ac2b9857109e6)) (q (w 0x13c2d484450aea 0xd61a18013072e 0x16b2008c0b30021 0xd601a85a9035e) (w 0xd4027c03f0b39 0x2540c985b680b7 0xe5c01a80ad00b6 0xc3c04140358026)))) (q (q (q (w 0xdf4042816101a2 0x10842b5405b876e 0x171402d84410b82 0xd42d680130b3a) (w 0x4c1db81a0806b 0x171421085c080d7 0x16b403584490ad6 0x4c03783dd006a)) (q (w 0x1a341a980fa806b 0x7940b686b70902 0xea40ae8267057a 0x18a035c12d0756) (w 0x129c2cb821704aa 0x11043bb85750246 0x7dc2ce820f0152 0x584431889d0482))) (q (q (w 0xd400985a9053a 0x79409e805480df 0x15613a82990bea 0xaf403181c90c55) (w 0x1ac1eb83f304ce 0x1541db837d025a 0x11142b8855f076e 0x1674008802c80ab)) (q (w 0x171401185c100aa 0x15d42b584bd094e 0xe5c03781f9088a 0x7b41ee80350026) (w 0xf9a008c0350026 0xe3c1c980250606 0xdf41db814104da 0x2c0a28666805b))))) (q (q (q (q (w 0x58433d81b90476 0x4400985a90406 0xdcc152847c806b 0xf4c17e8185030e) (w 0xe3c12285fb0606 0xdf41db814104da 0x123c11680110026 0x170202ac035087e)) (q (w 0x4402a806b82c6 0x156222856b0b8a 0x1672037c1af0b39 0xecc017814f0dba) (w 0x15d427980130022 0xa141124071888a 0xfa441183a902ba 0x40419040738776))) (q (q (w 0xd840c4813f0016 0x1ec402280170f26 0x28c03982d305ce 0x1c42e0806f0776) (w 0x1aec009801100aa 0xd42d684450ae6 0xb4035401787ba 0x3ac222856b0b8a)) (q (w 0xf740098011002e 0xa8c1c4887c8023 0x55c11c4013830a 0x4c120823d0902) (w 0xae40124013885e 0x96068822a802f 0xd602880570015 0x6cc3bb80ab028d)))) (q (q (q (w 0x11242ba84a709fa 0x1ddc07380b10096 0x1462248575097a 0x5fa009c0130479) (w 0x194c00540558286 0x1dc07f406b8ece 0x1c616e82b280df 0x58413c867b0ba5)) (q (w 0x34407a40738776 0x2161e0814c80ef 0x35411e820b00bd 0x1be037811e80bf) (w 0x1972046c2cf0131 0x144a047c62707a2 0x39c178820d05ae 0x24e25b85070eb2))) (q (q (w 0x127204bc14302f1 0xbe427186691126 0xdc427c80b10156 0xa1c03d88050f0e) (w 0x1674107825f02d6 0xc2c19d808280f7 0xcb418380450152 0x24c07380e10252)) (q (w 0x71c16584b70a92 0x16a43e385c106f2 0x1ec2e4816b0896 0x742e185c5078a) (w 0x223a03dc59d041e 0xf6432085890652 0x7dc006808e8127 0x35411e806b0316))))))) (q (q (q (q (q (q (w 0x23e1a784770d4e 0x9d40bf85b5055d 0x1a9c00981e7027a 0x15c0a182188027) (w 0x4c05487670db6 0x11440ea8597011e 0x170421b83c3089a 0x112c01085c90b52)) (q (w 0x1ec1fe816b037a 0x170c12f859d041e 0x10ac1004013803a 0x861af86ed0852) (w 0x841e282b50b89 0x170c126812b0b2e 0x8615d85c1003a 0x53c098883d02c9))) (q (q (w 0x242e9817d02fe 0x170c15d85c106f2 0x114421481f9003a 0x17241f181c906be) (w 0x16a41af83c50f76 0x15e00e85c30042 0x8c409080a901ed 0x1b427c84ed055e)) (q (w 0x7e413f80570b8a 0xaec2e080210b52 0x171c12f801306be 0x4c33c85ac8027) (w 0x1c082810c8043 0x5fc02e801b0032 0x61c137819902be 0x7c411788c1047e)))) (q (q (q (w 0x1fdc0e384ec800f 0x170400380198b52 0x68c215859d0b86 0x16b424483c5089a) (w 0x740098021069e 0x1a2c06f400788ce 0xc6200dc4b70a0e 0x5dc207841502b2)) (q (w 0x16ac2f78131078e 0x165c026801b0a7a 0x7c4357822f0242 0x12241e2844d0852) (w 0x1704165801d0b86 0x170410780190346 0x16b40d1859d0b86 0x119c00e8013000e))) (q (q (w 0x6600985ac800f 0xc4c0eb806905e9 0x190c26e832905ae 0x163c1ec80930956) (w 0x6e3fd858d0d1e 0xd4085807d021d 0xa6c09e806500c2 0x8609781ef00c6)) (q (w 0x165c19581cf0b11 0x17140d582670042 0x144c16e8872806b 0x35c3df83990736) (w 0x12bc10d83c70262 0xd400d81fb04b6 0x129c11683d9086e 0x9442c6854b0b26))))) (q (q (q (q (w 0x170c3fd858b0bee 0x6e2e28455003a 0x96c023876d0c01 0x170401e840d0e6e) (w 0x152c2af82510036 0x162c2c6858f0bee 0x742e183d90ff6 0x6e11684550b8a)) (q (w 0x188c2a58155006d 0x162c2c68001059a 0xa3410d846b026e 0x131c26781fb04b6) (w 0x622a85130c86 0x190c000828d0951 0x9c06f400188aa 0x101434c81190392))) (q (q (w 0x157c00681430c5e 0x35403584bd0c1a 0xa6c2c2857b0b06 0x11540c583cb04a2) (w 0xcac0e78406804f 0x842c785970abe 0x6ac14a826708d6 0xdc428980270002)) (q (w 0x170c1ec83810786 0x8b422a85c5003a 0x8b401182e48003 0xde422a80ed0792) (w 0x42e0801d0b86 0x170a000c5c50036 0x42d4801d0382 0x642ce820f0b8a)))) (q (q (q (w 0x4ca000c013000e 0xf541e281f1071a 0x171424f80a6800f 0xb2c1178597000e) (w 0x1e2003c3d50b82 0x125c02485270222 0xbe419a82d10cde 0x152431a863d0a26)) (q (w 0x71c27684b70a0e 0x1c2d481f9011a 0xf542e083790596 0x170c2e48327012a) (w 0x7400085ad0b3a 0xb0a000c5c70026 0x1e1db837d02c2 0x62009c3e1034d))) (q (q (w 0x600085c70196 0x6612d826309ad 0x7a00dc48507a9 0x4f40bf839104a6) (w 0x7e0c281e9079e 0xeac0c283f50081 0xdf41db8161096a 0x163429688808043)) (q (w 0x8e199836f0ff6 0x16da013c3c1012d 0x1be42e040358002 0x406d83630b8e) (w 0xccc04a8348806f 0xd401b85c30792 0x402785c7003a 0xd8c33c40378b8a)))))) (q (q (q (q (q (w 0x171c01b80db0002 0x44424a81da807b 0x14ac27884e7059a 0xc1400a850f0da6) (w 0x2e404a82d910b6 0x169419981f905c2 0x171c00e85b1006a 0x2bc3fa4041807a)) (q (w 0xde428e852305b2 0xf542d786b30e06 0xf42d88041045a 0x25419985c7003a) (w 0x12242d6403d806a 0xf601b85c7007a 0x12da01cc0350072 0x2542e582ef1162))) (q (q (w 0x2d42ff404184be 0xccc00e804105b2 0xf5401e8035012a 0xd601e81250b8e) (w 0xd424180390b91 0x402780370b8e 0x13cc3fb85c88003 0xd600084450aea)) (q (w 0x167201bc6550001 0x1c0104035806a 0x48c1dc86b4800f 0x641178597009a) (w 0x11543b183c9065e 0x10fc00385c10916 0x17dc2ba84bd0b92 0x157c2b4860d0ad6)))) (q (q (q (w 0x42e284410ae2 0x83434c8772800f 0x734048808b09ae 0x1d2c028820504ae) (w 0x15d427e82870a2e 0x16b42e480010882 0xd42d485c5000e 0x170c00385ad02d6)) (q (w 0x1ffa003c0350b52 0x18342ba84bd0236 0x171400084410ad2 0x442ce85c9000e) (w 0x45c39040078002 0x6607380e3022a 0x100c202832901e5 0xfc400983f68043))) (q (q (w 0x4e00080bd09b6 0x401ac0110b91 0xf60f081b68073 0x16b201bc0370b51) (w 0x170c2db807502ce 0x42228007006e 0x2d41b7803c806f 0x11142ba84bd0ad2)) (q (w 0x1c1fe80370002 0xf941f640078072 0x7f40748136806f 0x135c02584c7041a) (w 0x2f40ca80370032 0x17dc2ba84a7097a 0x15a430686710ad6 0x1c04a80010882))))) (q (q (q (q (w 0x2003c59d0072 0x82c4604019883a 0xdc42a8403781a6 0x1a01ec62f0306) (w 0xc343664041807e 0x14443174047831a 0xa4416580470516 0x15a43068455083a)) (q (w 0x1cc2d480350882 0x1c2e280010b86 0x19fa023c0410b82 0x12600380f70d0e) (w 0x3d40ba80a10299 0x82c15385d30376 0x90411f86a50412 0x7d4220404b800e))) (q (q (w 0x402380350b82 0xa4401e87fc808f 0x15d42b484a70c1a 0x400c84550886) (w 0x16a401a83810526 0x11c01f85c300b6 0x20a201ec0070002 0xa4c00983f107f2)) (q (w 0x115400c82910bbe 0x18342ba84a709e6 0xf400084410ad2 0xd42e1805b0b52) (w 0x1c0008047007e 0x1c09680488027 0xf61cb80128033 0x2ec415825b0c85)))) (q (q (q (w 0x1ff411883f906e2 0x15d425384f30526 0x2104221832303f2 0xd400984550002) (w 0x21201fc5a90002 0x11e0ba80830d4a 0x7240af80d50b8a 0x165c050809b0ace)) (q (w 0x4ac07c874b050e 0x12409080430cda 0x344000803d0022 0x10e0208007007e) (w 0x57c04183c10095 0x400880770136 0x104003803f01a2 0x57c02380d48093))) (q (q (w 0x3440008011000a 0x160208007007e 0x21c11e8159054d 0x11e10583390cf6) (w 0x9c0ba831f0b81 0x12e1e08054804f 0x20ec39f821300e1 0x53c02585c106f2)) (q (w 0x11c005800d004e 0x1d2c28a81c9000a 0x344024812101de 0x16b41438013007e) (w 0x15ac29e8623000e 0x10c22085690ce2 0x1600080410022 0x442e980f1008d)))))))) (q (q (q (q (q (q (w 0x1c01f80d10002 0x53c33a400d8082 0xadc20882d306d2 0x3400285c50062) (w 0x11042d68569050e 0xfc06880010086 0xe40208013000e 0x1400c803e800b)) (q (w 0x4c42d585c0801b 0x57c04181750782 0x4b403b80890136 0x10d2009c1f101a2) (w 0x7c238837f04d6 0x5bc10583390206 0x4c14d85d301e2 0x7c4096805f0a9e))) (q (q (w 0x1401f80d1087e 0x34220856b000e 0x401e80410022 0x4b43eb805e801b) (w 0x171406883d90c1a 0x15a42e18039001a 0x1401f803d0882 0x600380410002)) (q (w 0x5dc0bd819b0d91 0x77c01d400582be 0x1e000828504d2 0x714006c0170441) (w 0x41e0814104da 0x4e00083828023 0xf0c000826d0019 0x5c2006c0010282)))) (q (q (q (w 0x3a00bc001025e 0x201c33084fb0796 0x123200cc0b304fe 0x88200fc001038a) (w 0x404e40278002 0xe600080a48063 0x9b201dc00104c9 0x4101403d8002)) (q (w 0x1060008276807f 0xa5a021c0010509 0x417d40478002 0x12e00083208093) (w 0xd42026c0010649 0x41aa40518002 0x15e000835680ab 0xe8202dc0010709))) (q (q (w 0x403f405d8002 0x186000809e80bf 0x58a031c0010145 0x40a040658002) (w 0x1ae000824e80d3 0x4e2036c001027d 0x40df40718002 0x1d6000820680e7)) (q (w 0x312017c001005d 0x41ad40778002 0x1ee000833680f3 0x32203ec00104e1) (w 0x40dc407f8002 0x20600080808107 0x92016c0010059 0x1bc08e40018002))))) (q (q (q (q (w 0x190c1f884bf00ce 0x1e0c09380dd09b2 0x1672012c26104b2 0x6bc017c5c5005e) (w 0x19c00885ac80cf 0x64432140118b8a 0x186402286e306e2 0x6ac05981d101ca)) (q (w 0x1c021816b02d2 0x1154140806901b6 0x210c2e4800d04aa 0x4c2d6801d007a) (w 0x171c2e2802f077e 0x8cc38640078022 0x15ac11b84fd0bee 0x4622a82810aea))) (q (q (w 0x4942498151001d 0x190a017c2810166 0x1c2d4404582a2 0xb440085c2800f) (w 0x1132016c00707fa 0x171c00683c3003e 0x119c1fe803d005a 0xd42e3400d800e)) (q (w 0x82016c00d003f 0x3c1ed855d08c6 0x54400c8261008a 0x2cc0e8827f0dba) (w 0x834290400f824a 0x1d6412488b50486 0x13c42f984bb09ee 0x49413f81d1001e)))) (q (q (q (w 0xaec2ce400f8166 0x3c0034019809e 0x6c2d6801d0b86 0xb400685c90032) (w 0x1d400540078b52 0x1c034803d00a2 0x1ec0418054801b 0x5640214019800e)) (q (w 0x1a401f83c101b2 0x6e2e2800700f2 0xfc02680610015 0xf72010c00700f6) (w 0xa4163402d8032 0xfc006805302be 0x36003807900d2 0x17c2e880230035))) (q (q (w 0x167c00c85bd000e 0xb1a006c02d001a 0xfc02480550cce 0x342eb800700f6) (w 0x14010400d805a 0x1e4034800d0786 0x941544005800e 0x13f43a585150f02)) (q (w 0x15a430685750982 0x42003c455088a 0x45c23f810703fe 0x11543fe88cb000e) (w 0x17dc2ba84f30502 0x142e084450ad6 0x1942b540078b52 0x1c22280050b82)))))) (q (q (q (q (q (w 0x622003c5ad0b8e 0x12c013824b00e2 0x10c03e800b0062 0x167403980010106) (w 0x115412c86be8003 0x20140c785dd06e2 0x15d427e82870faa 0x422285690c1a)) (q (w 0x16dc2e385ad000e 0x1b401b800a8003 0x190a003c08300e2 0x7fc20f856b032e) (w 0x6d430183710ebe 0x15a430680b30fba 0x15d427984930526 0x1ac2ce85c1088a))) (q (q (w 0x9a006c001000a 0x20c040800700aa 0x16dc000800d0b52 0x1b437e40018b8e) (w 0x20c02a804700ae 0x118c02c40078076 0x115431880e50b16 0xc24365400d8502)) (q (w 0x984231864305ae 0x46165837904b2 0x13ec1e685f3005d 0x44157861909ee) (w 0x115405f8281001a 0x119c00385a9024a 0x16dc1e2805d0b3a 0x400e85c30b82)))) (q (q (q (w 0x3cc2f0400d800a 0x74c16582d704f6 0x342e283c90556 0x742e085ad0b86) (w 0x4a006c0050002 0x16a2008c5c5078a 0x222c176877b11ca 0xd942f08007065e)) (q (w 0xb2c2ad858b0386 0xf241ec845500ca 0x442e085c306f2 0x4006801d08ce) (w 0x13a000c5b7000a 0x2003c343016a 0x1c00a400d8066 0x342e3801d0b86))) (q (q (w 0x600285c10002 0xa8c3d24007803e 0x42e4400d807e 0xd7c03180f88003) (w 0x4e00285c08023 0xc00380110b6d 0x115c0794003800e 0x70c13f82b10b06)) (q (w 0x170c16d84f90a82 0xb2c1e4802b0b52 0x95409085c50026 0x2c01c807d01fa) (w 0x1741af8009019e 0x401d8843003a 0xe0278003000e 0xc03b805d009d))))) (q (q (w 0xe2ce80070076 0x4004c8430b89 0x3c2e1400b8076 0xc003800b003a) (w 0x16c03f40038b52 0x1c01d80430082 0x16b40008003001a 0x1c01d80088007)) (q (w 0x5c2cb40098002 0x1d842a186bb0e5a 0x17042e1859d0596 0x7400084850012) (w 0x14001806b000e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h20 h28 h36 h42 h44 h46 h52 h58 h59 h62 h64 h79 h92 h106 h112 h123
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u45 := (R u62 (R u46 (R u42 Z2335 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2341 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2346 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2348 42) 46) 62)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have u78 := (R (R (R Z3952 u14 14) u48 48) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u84 := (R (R (R Z4025 u20 20) u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u53 := (R (R Z4135 u48 48) u112 112)
  have u117 := (R (R Z4136 u48 48) u112 112)
  have good : Claims4 f s2722623 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u57 Z1251 57),Z2863,(R u1 Z3 1)⟩,⟨(R u65 Z443 65),Z1560,(R Z3263 u123 123),(R u65 Z443 65)⟩,⟨(R u78 Z650 78),(R u101 Z1934 101),Z3645,(R u78 Z650 78)⟩,⟨(R u21 Z1050 21),Z2541,Z3876,(R u21 Z1050 21)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1335 u92 92),(R u57 Z2928 57),(R u65 Z67 65)⟩,⟨(R u78 Z496 78),Z1592,Z3331,(R u78 Z496 78)⟩,⟨Z777,(R u101 Z1997 101),Z3710,Z777⟩,⟨(R u85 Z1108 85),(R Z2620 u59 59),(R (R Z4041 u48 48) u112 112),(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1392 u92 92) u123 123),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u65 Z129 65)⟩,⟨(R u15 Z529 15),(R Z1655 u92 92),Z3467,(R u15 Z529 15)⟩,⟨(R u84 Z924 84),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3780,(R u84 Z924 84)⟩,⟨(R u85 Z1167 85),(R u84 Z2686 84),(R (R Z4133 u48 48) u112 112),(R u85 Z1167 85)⟩⟩,⟨⟨(R u78 Z287 78),(R u62 Z1515 62),(R u62 (R u46 Z3166 46) 62),(R u78 Z287 78)⟩,⟨(R (R Z588 u28 28) u44 44),Z1785,Z3563,(R (R Z588 u28 28) u44 44)⟩,⟨(R u84 Z971 84),(R (R (R Z2270 u100 100) u106 106) u112 112),Z3830,(R u84 Z971 84)⟩,⟨Z1216,Z2815,Z1216,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1274 121),(R (R Z2885 u52 52) u64 64),(R u65 Z25 65)⟩,⟨Z459,(R u15 Z1565 15),Z3308,Z459⟩,⟨(R (R u78 Z720 78) u110 110),(R u37 Z1960 37),Z3654,(R (R u78 Z720 78) u110 110)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2565 u52 52) u58 58),Z3881,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z88,Z1339,(R u121 Z2933 121),Z88⟩,⟨Z512,Z1606,Z3341,Z512⟩,⟨Z794,(R u36 Z2017 36),Z3716,Z794⟩,⟨Z1128,(R Z2641 u123 123),(R (R Z4056 u48 48) u112 112),Z1128⟩⟩,⟨⟨(R u36 Z150 36),(R u85 Z1482 85),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R u36 Z150 36)⟩,⟨Z541,Z1712,Z3495,Z541⟩,⟨Z928,(R (R Z2194 u44 44) u59 59),Z3786,Z928⟩,⟨Z1182,(R u62 Z2764 62),(R (R Z4140 u48 48) u112 112),Z1182⟩⟩,⟨⟨Z359,(R u78 Z1532 78),(R (R Z3232 u59 59) u64 64),Z359⟩,⟨Z595,(R (R Z1813 u97 97) u100 100),Z3570,Z595⟩,⟨(R Z988 u81 81),Z2382,Z3858,(R Z988 u81 81)⟩,⟨(R u84 Z1221 84),Z2837,(R u84 Z1221 84),(R u84 Z1221 84)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1296,Z2908,(R u1 Z38 1)⟩,⟨Z473,Z1571,Z3317,Z473⟩,⟨(R u15 Z725 15),(R u37 Z1972 37),Z3663,(R u15 Z725 15)⟩,⟨(R u21 Z1080 21),Z2590,Z3885,(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1364 u28 28) u59 59),(R u121 Z2943 121),(R u1 Z102 1)⟩,⟨(R u15 Z517 15),(R Z1630 u64 64),Z3410,(R u15 Z517 15)⟩,⟨Z883,(R (R Z2058 u100 100) u112 112),Z3722,Z883⟩,⟨(R u21 Z1133 21),(R Z2646 u123 123),Z4072,(R u21 Z1133 21)⟩⟩,⟨⟨(R u84 Z173 84),(R u85 Z1493 85),(R (R Z3102 u92 92) u123 123),(R u84 Z173 84)⟩,⟨Z548,(R (R (R Z1760 u97 97) u100 100) u106 106),Z3505,Z548⟩,⟨Z954,Z2205,Z3820,Z954⟩,⟨Z1196,Z2798,Z4151,Z1196⟩⟩,⟨⟨Z404,(R u78 Z1543 78),Z3241,Z404⟩,⟨Z606,(R (R (R u36 Z1839 36) u44 44) u52 52),Z3578,Z606⟩,⟨(R u84 Z1027 84),(R u15 Z2402 15),Z3862,(R u84 Z1027 84)⟩,⟨(R u84 Z1226 84),Z2849,(R u84 Z1226 84),(R u84 Z1226 84)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z1312 u28 28) u58 58),(R u57 Z2924 57),(R u65 Z62 65)⟩,⟨(R Z480 u14 14),Z1583,Z3322,(R Z480 u14 14)⟩,⟨(R u15 Z734 15),(R u101 Z1987 101),Z3684,(R u15 Z734 15)⟩,⟨(R u85 Z1103 85),(R (R Z2615 u52 52) u59 59),Z3923,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1381,(R u121 Z2976 121),(R u65 Z116 65)⟩,⟨Z522,Z1642,Z3434,Z522⟩,⟨(R u84 Z920 84),(R u121 Z2106 121),Z3773,(R u84 Z920 84)⟩,⟨(R u85 Z1156 85),Z2678,Z4125,(R u85 Z1156 85)⟩⟩,⟨⟨(R u84 Z181 84),(R u62 Z1504 62),(R u57 Z3118 57),(R u84 Z181 84)⟩,⟨(R Z564 u79 79),(R u36 Z1773 36),Z3524,(R Z564 u79 79)⟩,⟨(R u84 Z967 84),(R Z2220 u123 123),Z3826,(R u84 Z967 84)⟩,⟨(R Z1205 u20 20),Z2811,(R Z1205 u20 20),(R Z1205 u20 20)⟩⟩,⟨⟨Z429,(R u15 Z1556 15),(R Z3258 u123 123),Z429⟩,⟨(R Z615 u92 92),(R (R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u45 45) u53 53),Z3615,(R Z615 u92 92)⟩,⟨(R u84 Z1038 84),(R u57 Z2490 57),Z3868,(R u84 Z1038 84)⟩,⟨(R u57 Z1239 57),(R Z2856 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u121 Z1265 121),(R (R Z2880 u52 52) u64 64),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u65 Z446 65),(R u15 Z1561 15),Z3295,(R u65 Z446 65)⟩,⟨(R u78 Z651 78),(R u101 Z1937 101),Z3651,(R u78 Z651 78)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2548,Z3877,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1336 u92 92),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u65 Z69 65)⟩,⟨(R u78 Z497 78),Z1597,Z3333,(R u78 Z497 78)⟩,⟨(R u15 Z782 15),(R u101 Z1998 101),Z3712,(R u15 Z782 15)⟩,⟨(R u85 Z1109 85),Z2630,Z4049,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1393 u123 123),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R u65 Z130 65)⟩,⟨(R u15 Z530 15),Z1656,Z3488,(R u15 Z530 15)⟩,⟨(R u84 Z925 84),Z2170,Z3782,(R u84 Z925 84)⟩,⟨(R u85 Z1168 85),(R u84 Z2688 84),(R (R Z4134 u48 48) u112 112),(R u85 Z1168 85)⟩⟩,⟨⟨(R u78 Z288 78),(R u62 Z1518 62),(R u62 (R u46 Z3178 46) 62),(R u78 Z288 78)⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1791 u33 33),Z3564,(R (R Z589 u28 28) u44 44)⟩,⟨(R u84 Z972 84),(R (R (R Z2271 u100 100) u106 106) u112 112),Z3833,(R u84 Z972 84)⟩,⟨Z1217,Z2823,Z1217,Z1217⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u121 Z1277 121),Z2894,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z462,Z1566,(R (R Z3311 u112 112) u126 126),Z462⟩,⟨(R (R u78 Z721 78) u110 110),(R u37 Z1961 37),Z3656,(R (R u78 Z721 78) u110 110)⟩,⟨Z1076,(R (R Z2567 u52 52) u58 58),Z3882,Z1076⟩⟩,⟨⟨(R u1 Z90 1),(R Z1340 u92 92),(R u121 Z2934 121),(R u1 Z90 1)⟩,⟨(R u15 Z513 15),Z1608,Z3345,(R u15 Z513 15)⟩,⟨(R u78 Z814 78),(R u36 Z2030 36),Z3718,(R u78 Z814 78)⟩,⟨Z1129,(R Z2642 u123 123),Z4064,Z1129⟩⟩,⟨⟨(R u36 Z156 36),(R u85 Z1487 85),Z3095,(R u36 Z156 36)⟩,⟨Z542,(R u42 (R u36 Z1726 36) 42),Z3498,Z542⟩,⟨Z929,(R (R Z2195 u44 44) u59 59),Z3787,Z929⟩,⟨Z1190,(R u62 Z2768 62),Z4141,Z1190⟩⟩,⟨⟨Z400,Z1537,(R (R Z3233 u59 59) u64 64),Z400⟩,⟨Z598,(R (R Z1814 u97 97) u100 100),Z3572,Z598⟩,⟨(R u84 Z1018 84),Z2399,Z3859,(R u84 Z1018 84)⟩,⟨Z1222,Z2838,Z1222,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1305,Z2910,(R u1 Z39 1)⟩,⟨(R u42 Z474 42),(R u15 Z1572 15),Z3318,(R u42 Z474 42)⟩,⟨(R u15 Z727 15),Z1983,Z3665,(R u15 Z727 15)⟩,⟨(R u21 Z1081 21),Z2591,Z3886,(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1365 u28 28) u59 59),(R u121 Z2944 121),(R u1 Z103 1)⟩,⟨(R u15 Z518 15),(R (R Z1631 u28 28) u64 64),Z3412,(R u15 Z518 15)⟩,⟨Z901,(R u57 (R u42 Z2067 42) 57),Z3724,Z901⟩,⟨(R u21 Z1140 21),Z2674,Z4076,(R u21 Z1140 21)⟩⟩,⟨⟨(R u84 Z175 84),Z1496,(R (R Z3103 u92 92) u123 123),(R u84 Z175 84)⟩,⟨Z554,Z1765,Z3517,Z554⟩,⟨Z956,Z2214,Z3821,Z956⟩,⟨Z1197,(R (R Z2803 u117 117) u126 126),Z4153,Z1197⟩⟩,⟨⟨Z405,(R Z1548 u126 126),Z3245,Z405⟩,⟨Z609,(R (R (R u36 Z1842 36) u44 44) u52 52),Z3579,Z609⟩,⟨(R u84 Z1031 84),Z2420,Z3863,(R u84 Z1031 84)⟩,⟨Z1228,Z2850,Z1228,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1313 u58 58),(R u57 Z2925 57),(R u65 Z63 65)⟩,⟨(R u78 Z486 78),Z1584,Z3325,(R u78 Z486 78)⟩,⟨(R u15 Z743 15),(R u101 Z1988 101),Z3689,(R u15 Z743 15)⟩,⟨(R u85 Z1104 85),(R (R Z2616 u52 52) u59 59),Z3924,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1389 u92 92) u123 123),(R u121 Z2981 121),(R u65 Z117 65)⟩,⟨(R u15 Z524 15),Z1648,Z3437,(R u15 Z524 15)⟩,⟨(R u84 Z921 84),(R u121 Z2109 121),Z3775,(R u84 Z921 84)⟩,⟨(R u85 Z1157 85),(R u84 Z2680 84),Z4129,(R u85 Z1157 85)⟩⟩,⟨⟨(R u84 Z184 84),(R u62 Z1507 62),(R u121 Z3143 121),(R u84 Z184 84)⟩,⟨Z565,(R u36 Z1774 36),Z3525,Z565⟩,⟨(R u84 Z968 84),(R Z2221 u123 123),Z3827,(R u84 Z968 84)⟩,⟨(R u84 Z1213 84),Z2812,(R u84 Z1213 84),(R u84 Z1213 84)⟩⟩,⟨⟨(R u65 Z434 65),Z1557,(R Z3259 u123 123),(R u65 Z434 65)⟩,⟨(R Z616 u92 92),(R u101 Z1889 101),Z3616,(R Z616 u92 92)⟩,⟨(R (R u84 Z1039 84) u92 92),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3873,(R (R u84 Z1039 84) u92 92)⟩,⟨(R u57 Z1242 57),(R Z2858 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z1268 121),(R (R Z2881 u52 52) u64 64),(R u65 Z19 65)⟩,⟨(R u65 Z447 65),Z1562,Z3297,(R u65 Z447 65)⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 Z1941 101),Z3652,(R (R Z670 u69 69) u79 79)⟩,⟨(R u85 Z1060 85),(R (R Z2562 u52 52) u58 58),Z3879,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1337 u92 92),(R u121 Z2931 121),(R u65 Z70 65)⟩,⟨Z499,(R Z1600 u79 79),Z3337,Z499⟩,⟨(R u15 Z783 15),(R u101 Z2000 101),Z3713,(R u15 Z783 15)⟩,⟨(R u85 Z1111 85),Z2636,Z4050,(R u85 Z1111 85)⟩⟩,⟨⟨Z141,(R u21 Z1449 21),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z141⟩,⟨(R u15 Z531 15),(R Z1657 u92 92),Z3489,(R u15 Z531 15)⟩,⟨Z926,(R (R Z2191 u44 44) u59 59),Z3783,Z926⟩,⟨(R u85 Z1169 85),(R u84 Z2691 84),(R (R Z4137 u48 48) u112 112),(R u85 Z1169 85)⟩⟩,⟨⟨(R u15 Z305 15),Z1527,(R (R u62 (R Z3180 u58 58) 62) u64 64),(R u15 Z305 15)⟩,⟨(R (R Z590 u28 28) u44 44),Z1808,Z3566,(R (R Z590 u28 28) u44 44)⟩,⟨Z980,(R u101 Z2317 101),Z3835,Z980⟩,⟨(R u84 Z1219 84),Z2824,(R u84 Z1219 84),(R u84 Z1219 84)⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z1280 121),Z2900,Z35⟩,⟨(R u42 Z463 42),(R u15 Z1569 15),(R (R Z3314 u112 112) u126 126),(R u42 Z463 42)⟩,⟨(R (R u78 Z722 78) u110 110),(R u37 Z1969 37),Z3658,(R (R u78 Z722 78) u110 110)⟩,⟨(R u21 Z1077 21),Z2588,Z3883,(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z91 1),Z1341,(R u121 Z2939 121),(R u1 Z91 1)⟩,⟨Z515,(R (R Z1628 u28 28) u64 64),Z3351,Z515⟩,⟨(R u78 Z815 78),(R (R Z2035 u38 38) u48 48),Z3719,(R u78 Z815 78)⟩,⟨(R u21 Z1130 21),(R Z2644 u123 123),(R (R Z4070 u48 48) u112 112),(R u21 Z1130 21)⟩⟩,⟨⟨(R u36 Z159 36),(R u85 Z1488 85),(R (R Z3100 u92 92) u123 123),(R u36 Z159 36)⟩,⟨Z546,(R u42 (R u36 Z1727 36) 42),Z3500,Z546⟩,⟨(R Z934 u81 81),Z2201,Z3789,(R Z934 u81 81)⟩,⟨Z1191,(R u62 Z2771 62),Z4145,Z1191⟩⟩,⟨⟨Z401,(R u78 Z1538 78),(R (R Z3234 u59 59) u64 64),Z401⟩,⟨Z600,(R u36 Z1819 36),Z3574,Z600⟩,⟨(R u84 Z1021 84),(R u15 Z2400 15),Z3860,(R u84 Z1021 84)⟩,⟨Z1223,Z2839,Z1223,Z1223⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1310 u28 28) u58 58),Z2911,(R u1 Z43 1)⟩,⟨(R u42 Z475 42),(R u15 Z1573 15),Z3319,(R u42 Z475 42)⟩,⟨(R u15 Z730 15),(R u101 Z1985 101),Z3668,(R u15 Z730 15)⟩,⟨(R u21 Z1083 21),Z2593,Z3903,(R u21 Z1083 21)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1366 u28 28) u59 59),(R (R u121 Z2945 121) u123 123),(R u1 Z104 1)⟩,⟨(R u15 Z519 15),(R (R Z1632 u28 28) u64 64),Z3432,(R u15 Z519 15)⟩,⟨Z903,(R u57 (R u42 Z2074 42) 57),Z3756,Z903⟩,⟨(R u21 Z1142 21),Z2675,Z4078,(R u21 Z1142 21)⟩⟩,⟨⟨Z178,Z1500,(R u62 (R u57 Z3106 57) 62),Z178⟩,⟨Z558,(R u36 Z1770 36),Z3519,Z558⟩,⟨(R (R Z957 u17 17) u20 20),(R Z2217 u123 123),Z3824,(R (R Z957 u17 17) u20 20)⟩,⟨Z1202,(R (R Z2804 u117 117) u126 126),Z4164,Z1202⟩⟩,⟨⟨(R u1 Z408 1),Z1553,Z3246,(R u1 Z408 1)⟩,⟨(R Z612 u92 92),(R (R (R u36 Z1843 36) u44 44) u52 52),Z3613,(R Z612 u92 92)⟩,⟨(R (R u84 Z1036 84) u92 92),Z2425,Z3864,(R (R u84 Z1036 84) u92 92)⟩,⟨Z1232,Z2851,Z1232,Z1232⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1314 u28 28) u58 58),(R u57 Z2926 57),(R u65 Z64 65)⟩,⟨Z488,Z1586,Z3327,Z488⟩,⟨(R u15 Z748 15),(R u101 Z1995 101),Z3707,(R u15 Z748 15)⟩,⟨(R u85 Z1106 85),(R (R Z2618 u52 52) u59 59),(R (R Z3931 u48 48) u112 112),(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1390 u92 92) u123 123),(R (R Z2998 u106 106) u126 126),(R u65 Z118 65)⟩,⟨(R u15 Z525 15),(R Z1653 u92 92),Z3439,(R u15 Z525 15)⟩,⟨(R u84 Z922 84),(R u46 (R u42 Z2124 42) 46),Z3776,(R u84 Z922 84)⟩,⟨(R u85 Z1159 85),(R u84 Z2682 84),Z4130,(R u85 Z1159 85)⟩⟩,⟨⟨(R Z189 u100 100),Z1511,(R u121 Z3144 121),(R Z189 u100 100)⟩,⟨(R Z586 u28 28),(R u36 Z1775 36),Z3545,(R Z586 u28 28)⟩,⟨(R u84 Z969 84),(R Z2222 u123 123),Z3828,(R u84 Z969 84)⟩,⟨(R u84 Z1214 84),Z2813,(R u84 Z1214 84),(R u84 Z1214 84)⟩⟩,⟨⟨(R u65 Z437 65),Z1558,(R Z3260 u123 123),(R u65 Z437 65)⟩,⟨(R Z617 u92 92),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3619,(R Z617 u92 92)⟩,⟨(R (R u84 Z1040 84) u92 92),(R u121 Z2516 121),Z3874,(R (R u84 Z1040 84) u92 92)⟩,⟨(R u57 Z1245 57),Z2859,(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z1271 121),(R (R Z2884 u52 52) u64 64),(R u65 Z21 65)⟩,⟨Z455,(R u15 Z1563 15),Z3299,Z455⟩,⟨(R u78 Z700 78),(R u37 Z1959 37),Z3653,(R u78 Z700 78)⟩,⟨(R u85 Z1062 85),(R (R Z2563 u52 52) u58 58),Z3880,(R u85 Z1062 85)⟩⟩,⟨⟨Z87,(R Z1338 u92 92),(R u121 Z2932 121),Z87⟩,⟨(R u78 Z502 78),(R Z1603 u79 79),Z3339,(R u78 Z502 78)⟩,⟨(R u15 Z785 15),Z2011,Z3715,(R u15 Z785 15)⟩,⟨(R u85 Z1112 85),Z2639,Z4055,(R u85 Z1112 85)⟩⟩,⟨⟨(R u36 Z148 36),(R u85 Z1475 85),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R u36 Z148 36)⟩,⟨Z532,(R Z1658 u92 92),Z3491,Z532⟩,⟨Z927,(R (R Z2193 u44 44) u59 59),Z3784,Z927⟩,⟨(R u85 Z1170 85),Z2753,(R (R Z4138 u48 48) u112 112),(R u85 Z1170 85)⟩⟩,⟨⟨(R u15 Z309 15),(R u78 Z1529 78),Z3211,(R u15 Z309 15)⟩,⟨(R (R Z591 u28 28) u44 44),Z1811,Z3569,(R (R Z591 u28 28) u44 44)⟩,⟨Z982,(R u101 Z2322 101),Z3854,Z982⟩,⟨(R u84 Z1220 84),(R Z2829 u53 53),(R u84 Z1220 84),(R u84 Z1220 84)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1288,Z2907,(R u1 Z37 1)⟩,⟨(R u42 Z469 42),(R u15 Z1570 15),(R (R Z3316 u112 112) u126 126),(R u42 Z469 42)⟩,⟨(R (R u78 Z723 78) u110 110),(R u37 Z1970 37),Z3661,(R (R u78 Z723 78) u110 110)⟩,⟨(R u21 Z1078 21),Z2589,Z3884,(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1363 u28 28) u59 59),(R u121 Z2941 121),(R u1 Z92 1)⟩,⟨Z516,(R (R Z1629 u28 28) u64 64),Z3403,Z516⟩,⟨(R u78 Z817 78),Z2053,Z3721,(R u78 Z817 78)⟩,⟨(R u21 Z1131 21),(R Z2645 u123 123),Z4071,(R u21 Z1131 21)⟩⟩,⟨⟨(R Z162 u20 20),(R u85 Z1490 85),(R (R Z3101 u92 92) u123 123),(R Z162 u20 20)⟩,⟨Z547,(R u42 Z1732 42),Z3501,Z547⟩,⟨Z936,Z2203,Z3791,Z936⟩,⟨Z1192,Z2792,Z4147,Z1192⟩⟩,⟨⟨Z403,(R u78 Z1540 78),(R (R Z3236 u59 59) u64 64),Z403⟩,⟨Z604,(R u36 Z1822 36),Z3575,Z604⟩,⟨(R u84 Z1025 84),(R u15 Z2401 15),Z3861,(R u84 Z1025 84)⟩,⟨(R u84 Z1225 84),Z2841,(R u84 Z1225 84),(R u84 Z1225 84)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1311 u28 28) u58 58),(R u57 Z2923 57),(R u1 Z45 1)⟩,⟨(R u42 Z479 42),Z1580,Z3321,(R u42 Z479 42)⟩,⟨(R u15 Z731 15),(R u101 Z1986 101),Z3670,(R u15 Z731 15)⟩,⟨(R u21 Z1085 21),Z2594,(R (R Z3909 u48 48) u112 112),(R u21 Z1085 21)⟩⟩,⟨⟨Z113,(R Z1367 u59 59),(R u121 Z2974 121),Z113⟩,⟨Z520,Z1641,Z3433,Z520⟩,⟨(R (R Z906 u17 17) u20 20),(R u57 Z2080 57),Z3763,(R (R Z906 u17 17) u20 20)⟩,⟨(R u21 Z1144 21),(R u84 Z2677 84),(R (R Z4124 u48 48) u112 112),(R u21 Z1144 21)⟩⟩,⟨⟨(R u84 Z179 84),Z1501,(R u62 (R u57 Z3112 57) 62),(R u84 Z179 84)⟩,⟨(R Z560 u79 79),(R u36 Z1771 36),Z3521,(R Z560 u79 79)⟩,⟨(R (R Z959 u17 17) u20 20),(R Z2219 u123 123),Z3825,(R (R Z959 u17 17) u20 20)⟩,⟨(R Z1203 u20 20),Z2806,Z4166,(R Z1203 u20 20)⟩⟩,⟨⟨(R u1 Z417 1),Z1554,Z3247,(R u1 Z417 1)⟩,⟨(R Z614 u92 92),(R (R (R u36 Z1844 36) u44 44) u52 52),Z3614,(R Z614 u92 92)⟩,⟨(R (R u84 Z1037 84) u92 92),Z2488,Z3866,(R (R u84 Z1037 84) u92 92)⟩,⟨Z1235,(R Z2855 u117 117),Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1331,(R u57 Z2927 57),(R u65 Z65 65)⟩,⟨(R u78 Z491 78),Z1588,Z3328,(R u78 Z491 78)⟩,⟨(R u15 Z749 15),(R u101 Z1996 101),Z3708,(R u15 Z749 15)⟩,⟨(R u85 Z1107 85),(R (R Z2619 u52 52) u59 59),Z3937,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1391 u92 92) u123 123),Z3052,(R u65 Z128 65)⟩,⟨Z528,(R Z1654 u92 92),Z3447,Z528⟩,⟨(R u84 Z923 84),(R u46 (R u42 Z2135 42) 46),Z3778,(R u84 Z923 84)⟩,⟨(R u85 Z1166 85),Z2684,Z4132,(R u85 Z1166 85)⟩⟩,⟨⟨(R u78 Z284 78),(R u62 Z1513 62),(R (R Z3155 u117 117) u126 126),(R u78 Z284 78)⟩,⟨(R Z587 u44 44),Z1784,Z3551,(R Z587 u44 44)⟩,⟨(R u84 Z970 84),Z2259,Z3829,(R u84 Z970 84)⟩,⟨(R u84 Z1215 84),Z2814,(R u84 Z1215 84),(R u84 Z1215 84)⟩⟩,⟨⟨(R u65 Z441 65),(R u15 Z1559 15),(R Z3262 u123 123),(R u65 Z441 65)⟩,⟨(R (R (R Z643 u5 5) u14 14) u45 45),(R u101 Z1932 101),Z3620,(R (R (R Z643 u5 5) u14 14) u45 45)⟩,⟨(R (R u84 Z1041 84) u92 92),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3875,(R (R u84 Z1041 84) u92 92)⟩,⟨(R u57 Z1248 57),Z2862,(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
