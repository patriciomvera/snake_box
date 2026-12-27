import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s2715732 : Store4 := (node (node (node (node (node (lf 57349) (lf 2031796) (lf 53332555816989) (lf 3227907)) (node (lf 7674638247921714299016) (lf 11953940561512800755716) (lf 486445941139210276) (lf 3244397)) (node (lf 119859250946194) (lf 1695949) (lf 69826572574767) (lf 138551887888456)) (node (lf 7315267629) (lf 5704933395) (lf 2039929) (lf 7315267629))) (node (node (lf 10000343173) (lf 4094124061) (lf 105181121517887267174711324) (lf 3326245)) (node (lf 1220629) (lf 47833655336967) (lf 131407143297191) (lf 109960827043856)) (node (lf 270365) (lf 1062963875027648652) (lf 131407143362735) (lf 139652339056726)) (node (lf 4228243471) (lf 50583239688212) (lf 16846119099) (lf 4228243471))) (node (node (lf 13355786375) (lf 139100905971885) (lf 140202833862863) (lf 3178821)) (node (lf 99516339626131) (lf 118211393151111) (lf 66528037642313) (lf 125354795368476)) (node (lf 12148121765) (lf 1712209) (lf 141303419363537) (lf 138554572243056)) (node (lf 7583703085) (lf 135804653068439) (lf 2089087) (lf 7583703085))) (node (node (lf 13490004101) (lf 4161241136) (lf 1153045214564843680) (lf 3342675)) (node (lf 5838659591) (lf 468418346611146760) (lf 132507057823917) (lf 2080894)) (node (lf 126455515504774) (lf 132506252353743) (lf 2023651) (lf 126455515504774)) (node (lf 12550824083) (lf 136904298930377) (lf 141304359002353) (lf 12550824083)))) (node (node (node (lf 1106053) (lf 4228341787) (lf 53332555767885) (lf 3326211)) (node (lf 1543675923) (lf 125908377215173) (lf 125909249589412) (lf 3244399)) (node (lf 88521223397525) (lf 1679437) (lf 69826438094895) (lf 125358553464916)) (node (lf 15906250925) (lf 14430150867) (lf 2056315) (lf 15906250925))) (node (node (lf 13221666949) (lf 4094074909) (lf 53332690001999) (lf 3326247)) (node (lf 46731190509587) (lf 56630151012359) (lf 1108012517094375590) (lf 125353990062096)) (node (lf 270353) (lf 7449747535) (lf 1144046262788145326) (lf 136354475212896)) (node (lf 12819243183) (lf 972894631594852500) (lf 68727664902236) (lf 12819243183))) (node (node (lf 13355901063) (lf 1564735) (lf 1144037465621479630) (lf 3227975)) (node (lf 117108525670533) (lf 1035945575462789254) (lf 62129722662989) (lf 138548935098396)) (node (lf 15369281669) (lf 53331750412305) (lf 1085498367919390896) (lf 15369281669)) (node (lf 16174686383) (lf 9076770979996205891734) (lf 69827176415294) (lf 16174686383))) (node (node (lf 112710479093893) (lf 4026925088) (lf 6913040483) (lf 3342685)) (node (lf 2214780949) (lf 119311039013063) (lf 139104127590605) (lf 123157382692916)) (node (lf 1368201) (lf 132505178579145) (lf 2056403) (lf 1368201)) (node (lf 32988906012708) (lf 1117015867454570696) (lf 141304358904033) (lf 32988906012708)))) (node (node (node (lf 1089541) (lf 12819325107) (lf 53332555702301) (lf 3227913)) (node (lf 10134659219) (lf 125908377182341) (lf 57731273252903) (lf 3252619)) (node (lf 103914654638221) (lf 6241755205) (lf 140203907735783) (lf 138552693194836)) (node (lf 8707709976289488437388) (lf 14430134419) (lf 8523833435) (lf 8707709976289488437388))) (node (node (lf 2617319431) (lf 8389107741) (lf 69825364418639) (lf 3260715)) (node (lf 5704491029) (lf 12027736550504854511622) (lf 66527500755045) (lf 138548129792016)) (node (lf 123705863938193) (lf 14027448519) (lf 62129722695729) (lf 131956697071716)) (node (lf 16040452263) (lf 52232641470535) (lf 141304224768237) (lf 16040452263))) (node (node (lf 4899020807) (lf 1040447) (lf 53332622934048) (lf 3162443)) (node (lf 954862087049461892) (lf 40136939708425) (lf 68726792429645) (lf 1736788)) (node (lf 1368103) (lf 53331750395921) (lf 1007715) (lf 1368103)) (node (lf 1466419) (lf 119311441764553) (lf 141304358887647) (lf 1466419))) (node (node (lf 96216999387271) (lf 42336097181701) (lf 1876069) (lf 3293535)) (node (lf 2147663880) (lf 936859236700815496) (lf 1080994217999302828) (lf 138550545711156)) (node (lf 385069) (lf 132506252353737) (lf 1728691) (lf 385069)) (node (lf 846776247694688404) (lf 6376087635) (lf 141303956250849) (lf 846776247694688404)))) (node (node (node (lf 2483200005) (lf 16845856923) (lf 68725718556701) (lf 3326235)) (node (lf 10403111059) (lf 1630279) (lf 495453140528414758) (lf 3342715)) (node (lf 846763051944411276) (lf 15906513101) (lf 140203907735727) (lf 126458199326806)) (node (lf 7449485359) (lf 51132995510293) (lf 16980599003) (lf 7449485359))) (node (node (lf 4765048839) (lf 103916399665309) (lf 123710025195735) (lf 3244337)) (node (lf 46731190509573) (lf 127008023060679) (lf 66527500755017) (lf 109961632350236)) (node (lf 55528357404677) (lf 16040714439) (lf 508967238012370992) (lf 131956831289446)) (node (lf 1450033) (lf 47834259308566) (lf 1153060609606910140) (lf 1450033))) (node (node (lf 9740205138888510980100) (lf 12819316910) (lf 141302345441489) (lf 3293515)) (node (lf 188423) (lf 57729259970569) (lf 13429788193594314162220) (lf 1884262)) (node (lf 11745419399) (lf 101553901283135817486237712) (lf 811059) (lf 11745419399)) (node (lf 483379) (lf 136903762043081) (lf 9445881521099197104318) (lf 483379))) (node (node (lf 44533509398537) (lf 55531042086981) (lf 57731139018789) (lf 3211625)) (node (lf 102814874558611) (lf 647245) (lf 69826572574823) (lf 123158724870216)) (node (lf 1532079) (lf 8855446076609906966672) (lf 16712130775) (lf 1532079)) (node (lf 4161159190) (lf 14698569883) (lf 1157563659344281824) (lf 4161159190))))) (node (node (node (node (lf 155653) (lf 4228358203) (lf 68725718605909) (lf 3252619)) (node (lf 7674638256168252850316) (lf 11953940565911115702276) (lf 130307497435301) (lf 3309933)) (node (lf 1286173) (lf 1794253) (lf 62129856700463) (lf 139651399532616)) (node (lf 4094009381) (lf 6107619411) (lf 16712130777) (lf 4094009381))) (node (node (lf 13221568645) (lf 8389107771) (lf 1826911) (lf 3211559)) (node (lf 1946329107) (lf 56629748359175) (lf 1108016365720846534) (lf 116557896908816)) (node (lf 6509830173) (lf 1695823) (lf 1144046262788341966) (lf 125359358771296)) (node (lf 7449600047) (lf 117112149942421) (lf 2072701) (lf 7449600047))) (node (node (lf 10134610055) (lf 139100905971869) (lf 140202699612375) (lf 3227973)) (node (lf 117108525670547) (lf 127008023044231) (lf 13282160193960349040712) (lf 126454307012636)) (node (lf 15369347237) (lf 53331750412361) (lf 141303419347153) (lf 139654083887216)) (node (lf 7583703057) (lf 9076798002144061571270) (lf 69826438225983) (lf 7583703057))) (node (node (lf 13490069641) (lf 4161241120) (lf 9445746397715736690848) (lf 3178845)) (node (lf 10134634630) (lf 114912455614661) (lf 139104396091597) (lf 109963242962996)) (node (lf 11879637157) (lf 123709085573265) (lf 2023635) (lf 11879637157)) (node (lf 102266662445202) (lf 1008925627905638600) (lf 141304359002337) (lf 102266662445202)))) (node (node (node (lf 1204357) (lf 4501284810151336230938) (lf 68725987057749) (lf 3350935)) (node (lf 3422724115) (lf 117111478853765) (lf 129757741613220) (lf 3260783)) (node (lf 103914654638235) (lf 5436448837) (lf 13503521126143398363182) (lf 126458065109076)) (node (lf 15906218149) (lf 14698586323) (lf 8523849851) (lf 15906218149))) (node (node (lf 13221798021) (lf 8389107765) (lf 69825498701911) (lf 3162411)) (node (lf 46732801122323) (lf 56630687883271) (lf 1108016365720617126) (lf 126453501706256)) (node (lf 6509830161) (lf 6375989319) (lf 1974385) (lf 138553498501216)) (node (lf 16040468655) (lf 117112082825364) (lf 68727664902204) (lf 16040468655))) (node (node (lf 13356032135) (lf 516155) (lf 1843297) (lf 3260743)) (node (lf 117110136348821) (lf 1646665) (lf 62129722662957) (lf 139648446742556)) (node (lf 125906229502117) (lf 53331750395977) (lf 9445818464107209818288) (lf 125906229502117)) (node (lf 11879686289) (lf 9076798002144061472918) (lf 69826371108926) (lf 11879686289))) (node (node (lf 112711552966797) (lf 1613893) (lf 194620404039779) (lf 3211615)) (node (lf 2214780937) (lf 119311039013061) (lf 139104127590573) (lf 125356405981236)) (node (lf 1450149) (lf 114912724066449) (lf 2056371) (lf 1450149)) (node (lf 32988906012692) (lf 1117015867454554312) (lf 141304224751857) (lf 32988906012692)))) (node (node (node (lf 1409359877) (lf 12819325083) (lf 68725987057693) (lf 3326217)) (node (lf 10403094675) (lf 954875284611965060) (lf 56631493189671) (lf 3187075)) (node (lf 103914386137229) (lf 7315497029) (lf 132507192058063) (lf 139652204838996)) (node (lf 1433647) (lf 14698569875) (lf 8523833403) (lf 1433647))) (node (node (lf 4764803079) (lf 33538661785629) (lf 12913153249393756520526) (lf 3309867)) (node (lf 3556941829) (lf 118211393167559) (lf 57731273498697) (lf 139647641436176)) (node (lf 10805805200) (lf 14966989007) (lf 62129722499121) (lf 136354743648356)) (node (lf 12819226767) (lf 52232641372183) (lf 139105067180221) (lf 12819226767))) (node (node (lf 1140924421) (lf 8523341871) (lf 53332622835744) (lf 3195211)) (node (lf 1237015) (lf 44535120453641) (lf 68726792429613) (lf 1753174)) (node (lf 6912598055) (lf 62128917192777) (lf 1007699) (lf 6912598055)) (node (lf 434227) (lf 136903762043093) (lf 9445881521099734106334) (lf 434227))) (node (node (lf 113809185431687) (lf 55531042054213) (lf 59930162520133) (lf 3318163)) (node (lf 2147647496) (lf 972888033719779464) (lf 1135039063399170220) (lf 139650057355316)) (node (lf 163831125229612) (lf 123709085524113) (lf 1126035161941164210) (lf 163831125229612)) (node (lf 3422871575) (lf 8255168603) (lf 1157564759124410608) (lf 3422871575)))) (node (node (node (lf 4630683653) (lf 9224227824150620029082) (lf 68725718491165) (lf 3178789)) (node (lf 12013756563) (lf 47834058006599) (lf 468430992672604198) (lf 85771570872336)) (node (lf 846764701413179532) (lf 15906480325) (lf 132507191861423) (lf 131955757547606)) (node (lf 4228243495) (lf 50583239802948) (lf 16980598971) (lf 4228243495))) (node (node (lf 9597689991) (lf 139100906021045) (lf 140202833862875) (lf 3309873)) (node (lf 46732801187861) (lf 118210990497927) (lf 66528037642341) (lf 116558702215196)) (node (lf 55528894275589) (lf 16040845519) (lf 508966138500743216) (lf 138553901154406)) (node (lf 3288719377) (lf 51682885550102) (lf 140754468946108) (lf 3288719377))) (node (node (lf 9731907719) (lf 4228358193) (lf 1153045214564909264) (lf 3342667)) (node (lf 5838659591) (lf 468418346611163204) (lf 13429788191944442740780) (lf 1966192)) (node (lf 15503581351) (lf 123709085573321) (lf 679987) (lf 15503581351)) (node (lf 417811) (lf 123709622493385) (lf 9445881518900173848766) (lf 417811))) (node (node (lf 114910844559503) (lf 46734412128261) (lf 486445941139456068) (lf 3228009)) (node (lf 120407060603027) (lf 745549) (lf 62129856897103) (lf 125357748158536)) (node (lf 12483674284) (lf 1728595) (lf 17114783975) (lf 12483674284)) (node (lf 3355754518) (lf 1126021967331868826) (lf 3162371) (lf 3355754518))))) (node (node (node (node (lf 155655) (lf 4094124083) (lf 51133398294557) (lf 3260675)) (node (lf 7674638256168252850312) (lf 117111747322053) (lf 129757741859012) (lf 3342701)) (node (lf 51131384569883) (lf 1794255) (lf 69826438291535) (lf 117661971955796)) (node (lf 7315234853) (lf 5839151123) (lf 17249018073) (lf 7315234853))) (node (node (lf 13221601413) (lf 33539064504349) (lf 53332690034775) (lf 3227943)) (node (lf 3556941843) (lf 56630687948871) (lf 1108016365720846502) (lf 117657408552976)) (node (lf 2214830097) (lf 5436465223) (lf 1144046262788341934) (lf 126458870415456)) (node (lf 4058562945784431820814) (lf 118761551708356) (lf 68727731888189) (lf 4058562945784431820814))) (node (node (lf 11208351879) (lf 139100905906333) (lf 140202699579599) (lf 3293509)) (node (lf 117110136283283) (lf 963883583378350214) (lf 1941613) (lf 131951865233436)) (node (lf 12148056197) (lf 62127843434569) (lf 1153054011731837136) (lf 138555109113976)) (node (lf 11216124826914795126800) (lf 8191327264458147414166) (lf 69827176546398) (lf 11216124826914795126800))) (node (node (lf 95118293082253) (lf 34088887386144) (lf 1153045214162190496) (lf 3244381)) (node (lf 14362534034) (lf 119310502125765) (lf 139104396091565) (lf 116560312827956)) (node (lf 1368229) (lf 132505178595473) (lf 2023603) (lf 1368229)) (node (lf 1482805) (lf 1117015867454570708) (lf 141304358969585) (lf 1482805)))) (node (node (node (lf 1204359) (lf 12819341499) (lf 53332555767837) (lf 3178761)) (node (lf 1812127763) (lf 125907571875973) (lf 1892455) (lf 3285391)) (node (lf 86322065875085) (lf 6241787981) (lf 13503584177088541343790) (lf 131955623329876)) (node (lf 15906349229) (lf 14295916691) (lf 8389615707) (lf 15906349229))) (node (node (lf 1105927) (lf 4094009373) (lf 69825498701903) (lf 3195179)) (node (lf 1946329093) (lf 12027664488512367419398) (lf 9076870067985174806694) (lf 131951059927056)) (node (lf 794657) (lf 7449731143) (lf 62129856946225) (lf 139653010145376)) (node (lf 12819226791) (lf 118761551593620) (lf 68727664771132) (lf 12819226791))) (node (node (lf 7305658333200028598407) (lf 8523341883) (lf 53332690051105) (lf 3293511)) (node (lf 117110136283269) (lf 44535120453701) (lf 68727060930637) (lf 1474612)) (node (lf 125906229436549) (lf 62127843418185) (lf 1153054011731607728) (lf 125906229436549)) (node (lf 16174686381) (lf 9076798001593970114710) (lf 141304358985967) (lf 16174686381))) (node (node (lf 918828891648401540) (lf 46734412161093) (lf 15504023779) (lf 3244383)) (node (lf 2147663892) (lf 972891882211819716) (lf 130307497500845) (lf 126455917625396)) (node (lf 1351817) (lf 132506252353741) (lf 1859795) (lf 1351817)) (node (lf 29140413874196) (lf 1794139) (lf 141304224751841) (lf 29140413874196)))) (node (node (node (lf 2483101701) (lf 16845889723) (lf 68725718556749) (lf 3277077)) (node (lf 12013707411) (lf 1026932878649892996) (lf 61029808136231) (lf 3219847)) (node (lf 720662262378037388) (lf 7315628109) (lf 132507192058031) (lf 123159664394326)) (node (lf 3288719399) (lf 981902380739747986) (lf 13946306041455445753914) (lf 3288719399))) (node (node (lf 2617434119) (lf 68723570810909) (lf 12913288357932669026382) (lf 3326251)) (node (lf 5704425477) (lf 127007486189767) (lf 66528037642343) (lf 1277980)) (node (lf 1351717) (lf 16040730831) (lf 508967238281003088) (lf 138553766936676)) (node (lf 16040583343) (lf 51682885648454) (lf 141304224653501) (lf 16040583343))) (node (node (lf 4899020805) (lf 8523341883) (lf 53332488618016) (lf 3244363)) (node (lf 188435) (lf 57729259986953) (lf 68726792233005) (lf 1835104)) (node (lf 6912532487) (lf 53331750363153) (lf 1007667) (lf 6912532487)) (node (lf 3959857203) (lf 123709622509769) (lf 9445881521099734106302) (lf 3959857203))) (node (node (lf 95667176464518) (lf 46734143692805) (lf 55531981545509) (lf 3342687)) (node (lf 1270064574820999186) (lf 972891882211819656) (lf 1135037413527748780) (lf 116561655005256)) (node (lf 1433773) (lf 132506252353681) (lf 17114800375) (lf 1433773)) (node (lf 4228177943) (lf 14967070931) (lf 1157564759124345056) (lf 4228177943)))) (node (node (node (lf 4630814725) (lf 1548349) (lf 105180088500219139439820828) (lf 3227941)) (node (lf 14161240211) (lf 56630151028807) (lf 495453140528185382) (lf 1179664)) (node (lf 1318945) (lf 13758931085) (lf 140203773452495) (lf 136353804124246)) (node (lf 3154436111) (lf 50583239802900) (lf 17114816731) (lf 3154436111))) (node (node (lf 10134560903) (lf 139100906021021) (lf 123710025162959) (lf 3277117)) (node (lf 46732801122309) (lf 127007083520135) (lf 62129454227529) (lf 117658213859356)) (node (lf 1315079681447600132) (lf 16040714383) (lf 132507192107217) (lf 139653412798566)) (node (lf 7583703087) (lf 119311441748167) (lf 139105000063164) (lf 7583703087))) (node (node (lf 13490004103) (lf 4228358177) (lf 1013431976446263456) (lf 3293521)) (node (lf 712727) (lf 468414498119122952) (lf 139104396091621) (lf 2031736)) (node (lf 15503515783) (lf 132505178595529) (lf 67076786634802) (lf 15503515783)) (node (lf 12550840499) (lf 136904298930389) (lf 9408965512754617893054) (lf 12550840499))) (node (node (lf 6493974569610265067656) (lf 55531042021381) (lf 486445941139456036) (lf 3342697)) (node (lf 120409073885339) (lf 745551) (lf 62129856897071) (lf 126457259802696)) (node (lf 3288703013) (lf 5839167571) (lf 17114783959) (lf 3288703013)) (node (lf 4161060886) (lf 53332555817045) (lf 3187075) (lf 4161060886))))) (node (node (node (node (lf 141838207991812) (lf 8254890043) (lf 68725718605853) (lf 3293443)) (node (lf 7674638256168252833928) (lf 125907840344261) (lf 129757741858980) (lf 3211631)) (node (lf 51131384569877) (lf 14631420108) (lf 69826438291503) (lf 123159530176596)) (node (lf 7315365933) (lf 12470404365078758055954) (lf 140754200477912) (lf 7315365933))) (node (node (lf 11074183301) (lf 4094074925) (lf 69825498701915) (lf 3309863)) (node (lf 5704425491) (lf 47834057990151) (lf 1071983720075411622) (lf 123154966773776)) (node (lf 6509830173) (lf 6376005711) (lf 1080995317645164718) (lf 131956428636256)) (node (lf 11879702695) (lf 118761551708308) (lf 68726792364093) (lf 11879702695))) (node (node (lf 11208417415) (lf 851282596235411612) (lf 1008928926708973774) (lf 3211591)) (node (lf 99516339626117) (lf 1035941177416278150) (lf 68727060930661) (lf 136349911810076)) (node (lf 15369412773) (lf 62128917192783) (lf 1153054011731837104) (lf 139654889193596)) (node (lf 11879702673) (lf 9076798002144061571222) (lf 69827176546366) (lf 11879702673))) (node (node (lf 112710479126669) (lf 4161142816) (lf 1859683) (lf 3277149)) (node (lf 14362534022) (lf 110514274869385) (lf 132507057627309) (lf 117659824472116)) (node (lf 1450151) (lf 123709085556937) (lf 2056419) (lf 1450151)) (node (lf 33538661720085) (lf 1117012018962530504) (lf 141304358969569) (lf 33538661720085)))) (node (node (node (lf 9798992004) (lf 12685107355) (lf 68725987057741) (lf 3211529)) (node (lf 3025491222364862709779) (lf 125908377247941) (lf 61029942616135) (lf 3342703)) (node (lf 103914654638229) (lf 7315529805) (lf 13503584176538181550126) (lf 136353669906516)) (node (lf 15906218125) (lf 14698602707) (lf 8389615675) (lf 15906218125))) (node (node (lf 1543577607) (lf 8389107757) (lf 69825364451415) (lf 3244331)) (node (lf 3557007381) (lf 12027736546106405347334) (lf 62129454243941) (lf 136349106503696)) (node (lf 6509830161) (lf 7449862223) (lf 62129856716849) (lf 126459138850916)) (node (lf 11745419407) (lf 1761367) (lf 68726725247036) (lf 11745419407))) (node (node (lf 1122313) (lf 516143) (lf 53332622934096) (lf 3342663)) (node (lf 810733704834072708) (lf 57729259987013) (lf 68727060930605) (lf 1638472)) (node (lf 1026919682631049348) (lf 62128917192781) (lf 1153054011597390000) (lf 1026919682631049348)) (node (lf 16174686353) (lf 123709622509781) (lf 141304358953199) (lf 16174686353))) (node (node (lf 918828892453707908) (lf 55530505183301) (lf 15436906723) (lf 3277151)) (node (lf 1476558856) (lf 7969930299079227113608) (lf 139104127393965) (lf 131953475846196)) (node (lf 96768164659336) (lf 123709085556881) (lf 1859763) (lf 96768164659336)) (node (lf 32988905898004) (lf 6376104027) (lf 141304224686305) (lf 32988905898004)))) (node (node (node (lf 4630585349) (lf 12550824091) (lf 51132995575837) (lf 3277083)) (node (lf 14161191059) (lf 1026937276964839556) (lf 495453140528414790) (lf 3309947)) (node (lf 846764701413228684) (lf 14027432133) (lf 140203907735759) (lf 125358687682646)) (node (lf 4228259887) (lf 1744981) (lf 17114833147) (lf 4228259887))) (node (node (lf 4764917767) (lf 95509714816837451367415836) (lf 12913288357382577635406) (lf 3178801)) (node (lf 5704687637) (lf 113812943986823) (lf 62129454243913) (lf 98966515908636)) (node (lf 55528894341157) (lf 14966972615) (lf 508967238281003056) (lf 139653278580836)) (node (lf 16040452239) (lf 51682885648406) (lf 140754468946156) (lf 16040452239))) (node (node (lf 4899086345) (lf 8523341871) (lf 141302345490649) (lf 3260747)) (node (lf 5838659603) (lf 57729796874309) (lf 13429734148748914294828) (lf 1867876)) (node (lf 1324114368627269638) (lf 62128917192721) (lf 811091) (lf 1324114368627269638)) (node (lf 3557187603) (lf 136904298930391) (lf 9445881521099733975230) (lf 3557187603))) (node (node (lf 113261375774854) (lf 55530236715013) (lf 59930430971973) (lf 3342691)) (node (lf 1270064576834273307) (lf 972891882211803272) (lf 1957999) (lf 117661166649416)) (node (lf 1532077) (lf 8855378520966094717072) (lf 16712130791) (lf 1532077)) (node (lf 4161159206) (lf 16846151899) (lf 1157564758855909600) (lf 4161159206)))) (node (node (node (lf 9463472261) (lf 4094124085) (lf 105181121531399715726917660) (lf 3309861)) (node (lf 7748434236364146507923) (lf 56630687899719) (lf 127008828350631) (lf 98965710602256)) (node (lf 2214830097) (lf 15906480269) (lf 140203773452463) (lf 138552827412566)) (node (lf 7449468967) (lf 46734747664404) (lf 17114816699) (lf 7449468967))) (node (node (lf 11208302727) (lf 103915996946589) (lf 140202833862871) (lf 3350935)) (node (lf 83418980840616371454885892) (lf 127008023109831) (lf 66527500738633) (lf 123155772080156)) (node (lf 1315106069726666756) (lf 8781650092566125265038) (lf 132507192107185) (lf 136355548954736)) (node (lf 3288702993) (lf 122610110881991) (lf 140754468831420) (lf 3288702993))) (node (node (lf 9731907717) (lf 4094042145) (lf 1153045214564909216) (lf 3277139)) (node (lf 5838659603) (lf 468418346611163144) (lf 132507057823949) (lf 2064508)) (node (lf 127005338427527) (lf 114912858284177) (lf 2056439) (lf 127005338427527)) (node (lf 12148170899) (lf 136903762026697) (lf 141304359002361) (lf 12148170899))) (node (node (lf 7674566190327676371080) (lf 11953868503918762827780) (lf 468429893160960036) (lf 3178861)) (node (lf 102265051635858) (lf 181425459019852) (lf 69826572574799) (lf 131954818023496)) (node (lf 4094042157) (lf 6107603027) (lf 16577781975) (lf 4094042157)) (node (lf 2039989) (lf 68725987057755) (lf 3195139) (lf 2039989))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d2615284290769 0x17223a5c0b701d9 0xdf41db474d8b16 0x16a42a9839a8e9f) (w 0x1d4e2a985c88ea3 0x74c3aac0b703d5 0x15f422283c28eaf 0x1d6e30d813e8eb3)) (q (w 0x171a3aec0dd01d9 0x504278475f89f2 0xe8c18d81f1028e 0x1cc04043a38ae2) (w 0x174a3b0c30700de 0xa523b1c5630ad2 0xe941d384dd0052 0x1d961c585990b6e))) (q (q (w 0x426084809301fd 0x45408d820f0201 0x1d9e2aa81f88203 0x156c1db47698b92) (w 0x1db6061800e8ed7 0x1dbe1d283a70052 0x1dc62db8569074d 0x16da3b9c1d303f1)) (q (w 0xdf41ce47758b2e 0x1de62c585ac8eef 0xf2a3bdc16d03e1 0xacc1e2c3c50ac6) (w 0xa2c1d443cb887a 0x7aa3bfc0cd0efb 0x6b40b04781815e 0x1e162ef87748f07)))) (q (q (q (w 0x125a3c3c55f0b6d 0x13743ba478988d2 0x1e3634a86528f17 0x161a3c7c5970b75) (w 0x155c23f47918bbe 0x1e5615c84a88f27 0x17123cbc2b90791 0x154c2e247998b16)) (q (w 0x1e7614283a48f37 0x171a3cfc37d073d 0x9442e447a18b16 0x1e3a3d2c58b0f47) (w 0x12c439147a78bc6 0x1eae0e981ec8f53 0x6760d0819d03ed 0x99a0d0c2850759))) (q (q (w 0x13142de47ad8492 0x15d42bc87208f5f 0x1c042ef87028f63 0x1ed626e85be8f67) (w 0xbfc31986730cb1 0x14640bd47b782e6 0x1eee15d800e8f73 0x18d23dec21d0b75)) (q (w 0xe9a31ac1730c16 0x156423f47bf8712 0x1f0e12185ba8f83 0x172a3e2c59b02f5) (w 0xc5c17a47c789f2 0x138c2df47c985e6 0xa1406183ac8f97 0x7c42b883aa8f9b))))) (q (q (q (q (w 0x1f462c885c88f9f 0xe7a3e9c59907f5 0x18cc0b947d58ab6 0xe4c07d83fa8c67) (w 0x1f5e3a983b681f7 0x1f6615f82b50ded 0x7aa3edc25103f9 0x7aa3eec1d30452)) (q (w 0x131c2d747df83a6 0x1f8e05787dc8fc3 0x3c14280c90759 0x1dbc1c5838d060e) (w 0x1f9e02782f68fcb 0x1de23f4c25103ed 0x70c13447eb8456 0x1fbe14484888fdb))) (q (q (w 0x114a2d0c5a10ae5 0x8ac2d647f186a6 0xbfc3c686868fe7 0x1dba3fbc50b0feb) (w 0x1fe602582c50712 0x1fee3f485550f45 0x74c0fb47fd8856 0x20062cb85d28fff)) (q (w 0x18bc401c6910c01 0x62c2794805800e 0x5ea403c4850912 0x1952404c23b0482) (w 0x200e17f80071006 0x1952405c4c50b55 0x10ac1da480d8d22 0x2046139839a901f)))) (q (q (q (w 0x99a409c4e90909 0x13a4243481584a2 0x206612887fe902f 0x206e0f0859b0ae5) (w 0x5ea40ec55903ed 0x1da122c23d048a 0x182c304481f835e 0x78c2ce85728c13)) (q (w 0x2c27981770bea 0xc1c403838f0526 0x594244460b83fe 0x208e2ab847a9043) (w 0x13142d448258736 0x20a62c585a8904f 0x5ea415c5990ae5 0x16642cd830709de))) (q (q (w 0x20b612285bf0b76 0x74c417c1510fd1 0x102c09684509063 0x9cc1d048338846) (w 0x102c3f986ee906b 0x74c11581ea906f 0x1bac41dc0b71073 0x20fe1a98454907b)) (q (w 0x131426384871079 0xc1a41ec40b0b52 0x15342a3833109ce 0x210441e88369083) (w 0x5ec0ff816502ce 0x16242ce859f035a 0x15dc41985d30bb6 0x1512419c49f0942)))))) (q (q (q (q (q (w 0x96241bc54d0312 0x174c2ed859f035a 0x161c1ef82c5066e 0x161a41ec04b0e0a) (w 0x21162ed8843877e 0x854421c8430ba5 0x20f442281ad04b2 0x211e1e98586907b)) (q (w 0x7f2424c22b04c5 0x1674223484b81ba 0x21362ed85d5066e 0x15cc19b83f5088d) (w 0x96410a82110ba6 0x20f41d7884d035a 0x127c250844b0aee 0x151441b84f4842b))) (q (q (w 0x856419821487eb 0x9a2419c59f02f5 0x2064373483d8456 0x2136390815103fe) (w 0x10ac427c0dd0775 0x214e26785aa90a3 0x1b8242ac52d0b55 0xa64426885790a2)) (q (w 0x7fc40c86e4909b 0x2134423871302a2 0x3c2426c2150aee 0x151c377485981a6) (w 0x1ada42dc4c5098e 0xd0422a485d8162 0x1bcc42d882890bf 0x102c25081ff02ce)))) (q (q (q (w 0x594413848690b7 0x127c37986eb0b16 0x7fc41d885b0816 0x180c3008006904f) (w 0x854413884c8c03 0x153418c84f4842b 0x9ac3a846038a8e 0x209e2438489098a)) (q (w 0x213637d84c70dfd 0xdf442dc0dd0771 0x218e21586d290c3 0x1baa432c38f0b41) (w 0x3b2433c6e304e6 0x1224433486981a6 0x7dc2ad839b04d6 0x1fcc0ff816504a2))) (q (q (w 0xae42c5849f02a2 0xc4c2d448678816 0x21b605083a090d7 0x1eaa437c15b02f5) (w 0x20140b94871816e 0x21ce2aa81ea900b 0x1fce3f9822b016e 0x20fc37748758816)) (q (w 0x1b8c379812d0bca 0x18be317817290ef 0x11ea43cc5550b51 0x195417f487b8aa2) (w 0x8fc11c817a8cab 0x21fe2a985ac90fb 0x4b441f48818736 0x219c0ff88769107))))) (q (q (q (q (w 0xae410a840b10ea 0x9cc05b83a090cf 0x221639a86f110ef 0x221e13984bd05b5) (w 0x222639a85df0e6d 0x222e2ef85e50e81 0x222c3a385eb0e85 0x222c41f87b29117)) (q (w 0x165c421488d825a 0x223e38187011087 0x22160ff88431109 0x2dc448c1ff0de5) (w 0x1cdc13983a11127 0x2216446888f110a 0x1d1c365815b1059 0x5dc12c488d881a))) (q (q (w 0x221a301c603112b 0x180c3a0888786a6 0x210c0d6873502ce 0xa64447888d108a) (w 0xafc15c84a10aee 0x222c14c88868c07 0x221430188890f66 0x180e15c84a10aee)) (q (w 0xc1c0bd84ed090d 0x174c2ce859f02ca 0x161c42283bf035a 0x122418d860a89db) (w 0x13b42f28165090e 0x128422585770e8e 0x182e15f82b9093e 0x3c0bd83911035)))) (q (q (q (w 0xe823d9c1490286 0x4643658845881a 0xa40128573042e 0x5ec1838293071e) (w 0x13ac274826b1126 0x121c24485b50b62 0x15dc2ef815b0f66 0xafc15c849f0096)) (q (w 0x16c61cb86030c16 0x1b2c05b826b1089 0x59441686f30912 0x16c4421815b03fe) (w 0x12842bb86030c16 0x16c615f8397093e 0x11522dac0b703d9 0x2dc42e4603825a))) (q (q (w 0x26e04d81e28c17 0x1b323d9c1c31029 0x16c40ff81511032 0x7440f845b190ce) (w 0x21762758486908b 0xe6a433c5550b91 0x17ec00348858812 0x10341ce45fb8bfa)) (q (w 0x221e096875c8bfb 0x7fc3788889816e 0x1142446c5b10e3e 0xa64430488f881a) (w 0x21d40ff86e69127 0x22362d8888d1126 0x1c82449c0d901e1 0x177c0a888891032))))))) (q (q (q (q (q (q (w 0x1b9c3fe86f29113 0x284076489782a2 0x22240ff88969133 0x22262d8888d0bbe) (w 0x1d5a44bc5970ba9 0x20b435e889b8452 0x3740ff86e702b6 0x22242c383e3056a)) (q (w 0xe5c2d88577111a 0x5443ed482d8896 0x225c12481fc913b 0x227e0a885770e42) (w 0x227c450c37d0771 0x128414c882d113a 0x16c62d8888d1112 0x3ca416c3df0589))) (q (q (w 0x200442b488980aa 0xebc14c82c5066e 0x108c400871290af 0x215c1ef884f0ffa) (w 0x128402581510532 0x1ff62bb85870b62 0x215e15c83df0e09 0x210c0e987e90e25)) (q (w 0x54422583e30dca 0x161c3fe88570942 0x215e2bb81ff0b62 0x1ff442b83d30da5) (w 0x1b423fec5770b0e 0x2841d345b18b62 0x3c01483a490af 0xe241e383a70122)))) (q (q (q (w 0x218c025857707a6 0x16c40a887fb0846 0x218c2ef86e090c7 0xf4c3df47fd8ffa) (w 0xee42ad81fa90c7 0x122244ec0dd111b 0x2cc079489f8522 0x54414c889c9147)) (q (w 0x229e2118452914b 0x12c16283df0fc9 0x7ac2aa85ac8fcb 0xae41e987f89153) (w 0x16143b747e58fca 0x1ffc12485dd0ad2 0x128402581510aee 0x1c823b7c3370b62))) (q (q (w 0x1f9415f876f113a 0x20c42d881510532 0x74c11587810d6a 0x7aa2d8c7fd0dbe) (w 0xeb23b7c0af046a 0x16c436647818522 0x85436f45b183fe 0x20b210ac7fd0b62)) (q (w 0x15322d8c587108e 0xe241e347f98bd6 0x86410b85728ffb 0xbfc3c6866a905b) (w 0x1b5a455c4370f1b 0x10ac37048ad898e 0x22c644e8714915f 0x92442587ff0dcd))))) (q (q (q (q (w 0xf8416283370bb6 0x5442c382991162 0x70c41e484b8096 0x22d61f085869167) (w 0x15dc10a81ff1095 0x10fc36a484b8942 0x22e611585aa916f 0x1ba43958723098e)) (q (w 0x161c42083d70e4e 0x16242ce883309da 0xafc42188b70ba6 0x59c0ff815b1096) (w 0x854250849f0aee 0x13b62bb8586893f 0xf7439088610e25 0xa64276884387ae))) (q (q (w 0x127e10a849f0e5a 0xafc1bd885b0e41 0x1c4c36587e5074e 0x7ac3ab80a1015e) (w 0x17b43a3822b0532 0x74c24f82150e5a 0x22de3ab87129097 0x1cb414c88431095)) (q (w 0xc6c2434843842a 0x210e42188909097 0x2dc35f87e50e0d 0x9a23f2c215015e) (w 0x22c2448c2310242 0x210c2f3829902a2 0x7aa458c215093e 0x1ba411581d30fca)))) (q (q (q (w 0xafc2ef872b03fe 0x127c42185e71162 0x474131449f842a 0x153418c85468fcb) (w 0xafc15a83e29087 0x22c62ab849687c7 0x10641ce48bb8772 0x15dc23684a8917b)) (q (w 0x230621e83c2917f 0x230e1c784390785 0x14a2462c4690931 0x141c3db48c78672) (w 0x155c24d48c98a0a 0x23362a884969197 0x118e1b0843d08c5 0x16aa467c43908bd))) (q (q (w 0xa6425448d1898e 0x232c1dc48d382a2 0x235614f83ba9197 0x1ff246bc2990935) (w 0x13742dc47fd879e 0x1c6c14f86fe91b3 0x237602084a891b7 0x153246fc57b0951)) (q (w 0xc7c03748e186e2 0x1826304800680df 0xf12471c4390789 0x15fc25448e5887e) (w 0x10642d748e788da 0x23ae15e82f491d3 0xa7c476c4690935 0x39c00680e491df)))))) (q (q (q (q (q (w 0x39e05d88bc81cb 0x20ca478c46d0945 0x23ce2ed85d70a32 0x23d639d82310d85) (w 0x23de38082310d71 0x16240fc82490bad 0x203432148f98aaa 0x1334406c28105fe)) (q (w 0x157c2ed48fb898e 0x9cc39a45d98bb2 0x11440f45db8e02 0xf2e1ea83ca808b) (w 0x26a40fc579108d 0x12cc477409b842e 0x181e3038006842f 0x1a2ffc5ff000d))) (q (q (w 0x18ac0b940078c0a 0x18ae31681728c0b 0xbfa0b9c63102e5 0x194c17f462d8ca2) (w 0x194632b82fe8c63 0xbfa329c65905fd 0x197c1c342ff8cb6 0xe1e33083868caf)) (q (w 0x1652235c67708d5 0x1a5c2ca46598d32 0x181634986048b2b 0x17fa316c6930c59) (w 0x1a5431545ff8d2a 0x18c634a86308c57 0x1872308c6910c21 0x1a44312461d8d22)))) (q (q (q (w 0x190e34886428c4b 0x19ea324c6910c91 0x1a34345465b8d22 0x192e346864a8cbf) (w 0x5ca003c68d000d 0x1a3432841738d1a 0x191633986448ca3 0x1972326c6730c99)) (q (w 0x19cc338465d8ce6 0x181e33986068cc3 0x1882329c6730ca5 0x18fc30c46218c7e) (w 0x18a631f86288c33 0x1d92309c63f0c25 0x243b0463f8606 0x8a411586c88ce3))) (q (q (w 0x75c0ea88048ce7 0x137c1b685448cef 0x10ec22083068cf7 0x1a360c685ba8d17) (w 0xc6c2b4869189e2 0x1a4e3b883a7075a 0x1bb234ac37105e9 0x96234bc6e3053e)) (q (w 0x165c40085d7036a 0xe1415086008d33 0x99a3b0c3b70776 0x12fc39b47658386) (w 0x12fc36747718e06 0x130437d48478dae 0x12ec39c48ef8976 0x1a442db48fd8962))))) (q (q (q (q (w 0x23fe1b0845a8d23 0x12fc37549018882 0x13dc2e349038dc6 0x24162b38589095a) (w 0x241e23e85510b51 0x24261c0837f1005 0xb82485c0b10741 0x1034485490d86a6)) (q (w 0x1f563ea81ea9217 0x16fc2dd81890f89 0x243e2cb85d68f8b 0x1f42488c0d50c01) (w 0xd3c17f47d1884e 0x23407a4913868e 0x1ebe3d7853a811b 0x245627b84230ba5))) (q (q (w 0x7e248bc1d91009 0x76c0fc491981d2 0xe6a48ec0d51237 0x109c228491f87fa) (w 0x15f4487492187fa 0x249622183069247 0x16ea493c55b03f1 0x5cc31e49298b36)) (q (w 0x1c30a4237846e 0x18f606583a68c2b 0x181a495c2b30eb1 0x13e424b492d8146) (w 0x15540fb492f88d2 0x24ce26285349263 0x244249ac34f08a9 0x13e429a491181b2)))) (q (q (q (w 0x24e6263847a926f 0x234249dc40b08a9 0x24f638887090b16 0x241e263840b120d) (w 0x157249fc3d1074d 0x163c2d6494183b2 0x25162be85dc9287 0x32c49fc389127d)) (q (w 0x65c0cc85c6928f 0x18b433f84d89293 0x654498894889b3 0xae41e14931832e) (w 0x18f4365494b8afe 0x253e2f08800929b 0x7f24a8c1b11011 0x16ba4a9c197032a))) (q (q (w 0x88c4a1495582fe 0xc2c43d85a89287 0x185405f495789a2 0x185601b849a817f) (w 0x23160cc81951189 0x24224acc46908f9 0x256e1ce83a104f2 0xcac4aec32f092d)) (q (w 0xd601a861492bf 0x153230ac6010c71 0x11a423d46398a22 0xc4418a848092c3) (w 0x29c051842092c7 0x195432886010cce 0x7c42b585ba92cb 0x9342c985c892cf)))))))) (q (q (q (q (q (q (q (w 0x25ae18a847a92d3 0xd24b6c2b90945 0x874131496f88d2 0x114c19485c492e3) (w 0x9341314973885a 0x25de43d85aa92eb 0x2552044c089017d 0x14442fc49558302)) (q (w 0x1e5a4bcc5d70bba 0xeaa4bdc38907a2 0xf124bec3890196 0xc3c412497f8846) (w 0xa644bf49818616 0x260e21685c892ff 0x20024c2c5930b8d 0xc3c3a849878a2e))) (q (q (w 0x1a3c28549898616 0x263611788049317 0x99a4bac22312e9 0x92c131498f84a6) (w 0x159c2ee49918446 0x26561c483cc9327 0x16f24cbc37f0735 0x9dc16e49998b36)) (q (w 0xf441c4894a9337 0x128c0d8817a9297 0x13942b3859b0952 0xbd24cec5bf0b76) (w 0x3141d3499f8572 0x268e19384509343 0x16b24d2c5150955 0x194a4d3c4130462)))) (q (q (q (w 0x19524d4c42d084e 0x10da4d5c42d084e 0xdfc48f443787de 0x26b62f2881e923f) (w 0x11524d7c40b08a1 0x104c22849b186a2 0x34c14c83cc9367 0x102c2638824936b)) (q (w 0x26e606586b4936f 0x3a4ddc2b3060d 0x16342d449bd818a 0x27061178268937f) (w 0x270e3e4829705e5 0xde23b4c2510ed1 0xbb21bcc2f50f92 0xbb24e2c2f50046))) (q (q (w 0x3141d449c7852e 0x272610e85ae8753 0x20044e5c1b50a4d 0xf417749239246) (w 0x273e2c5875e939b 0x1dd21fac51707e9 0x17942c349d189c6 0xcd429449d38aea)) (q (w 0x275e32782b093ab 0xd0c16d832b08a5 0x276e4a9826693b3 0x99a4eec2d301e1) (w 0x25724efc24f118a 0x134423d495d853a 0xc6c14a49e184de 0x2576234895c93c7))))) (q (q (q (q (w 0x279616d80510561 0xb824f3c29d05b5 0x257c22949e593ca 0xab601c82ac92bf) (w 0x135c14086450d05 0xe740c3801b13d3 0x134413c875093d7 0x27be2c685ac93db)) (q (w 0x5ba4d1c9a308a9 0x54c0fb49f182c2 0x5540fd49f3849e 0x18bc303891113eb) (w 0xc9424b49f78c66 0x257e4af89f98652 0x7e042801f0105 0x9a24fdc5110a91))) (q (q (w 0x110c1e141bf837e 0x27fe0c2813c93fb 0x280613e80b50741 0x1704251849f0949) (w 0xd54229449f8aea 0x280e093888e86ab 0x1e62502c25104c5 0x17bc2db4a0789f2)) (q (w 0x282e26e85b69413 0xb72506c4c712ed 0xfc46e4a0f84e6 0x237626f854e807f) (w 0x1f82506c22b1419 0x131423d47e18456 0xf1c19b82c69423 0x13ec14e84969427)))) (q (q (q (w 0x17ec3208280942b 0x13840a58486942f 0x128c10a84a49433 0x286e2368486842b) (w 0xf2250ec46d0909 0x11b410a4a1f8712 0x3741db4a218aee 0x289627f85c49447)) (q (w 0xe9226cc18509b1 0x15d44874a278712 0x217e42f82f09453 0xe92515c27308fd) (w 0x28be1ed8a2d8512 0x11f23dfc3cf0f7d 0x1142518c469095e 0x9a2519c3ff084a))) (q (q (w 0x245a4aac22f12aa 0x7f40fc891d02a6 0xfbc1f8839c922f 0x28de2368572946b) (w 0x28e61d28029074d 0x220a51dc12308a9 0x2bc0764a3d8816 0x3b2520c123147f)) (q (w 0x21542e34a43825a 0xdc41ea845a90ab 0x32414583ac948b 0x29261ba8460948f) (w 0xad42514a4b8bde 0x293e2bd851d149b 0x29462bd85110ba5 0x402529c2071281)))))) (q (q (q (q (q (w 0xd6c22e406980d2 0x15fc4b64101887a 0x145c22085d894ab 0x29662bf83c894af) (w 0xeaa3cbc57f0f2d 0xae41794a5b8906 0x271e4e289c694bb 0x1fba52fc5970f85)) (q (w 0xa242454a6188da 0x7c42b7848894c7 0x299e1c48a3894cb 0xcdc1e44a6987a6) (w 0xf4c1e34337878e 0x177c5144a6b8af2 0x29b61ee83a69453 0x1f22537c22b03d1))) (q (q (w 0x13dc24b4a718572 0x86410985d694e7 0x179c2ba85868433 0xf0c02483c694eb) (w 0x29de18d84f08093 0x15e41c483d30091 0x29ee128875e94f3 0x128c0af833b0a51)) (q (w 0x17c42c3415f8952 0x57c53ec57907ae 0x11c1eb88e5078a 0x57e2bc82c30952) (w 0x122253fc4dd090d 0x11c1e44a818526 0x2a162c58a7a9507 0xa52543c5630b0d)))) (q (q (q (w 0x175a544c4dd09c6 0x15d44e5c5d31396 0x2a3605081ea9517 0x2a3e1c483d10f39) (w 0x237a548c35d05ed 0x237e15e846d02ba 0x98a549c10b0b75 0x5744734a958242)) (q (w 0xa241d648e78586 0x2a661c683a6952f 0x122254dc18f09e5 0x10e43e94a9d88da) (w 0x2a861288260953f 0x2a8e21d859d07f5 0xc641d285690b6d 0x8bc4294aa5862e))) (q (q (w 0x2a9e12881f890a7 0x2aae06e8aa983a6 0x122556c18d09e5 0x34c3b44aaf871e) (w 0x108c2e54ab18846 0x1ed2559c2510786 0x90c46c47b58486 0xd742a64ab58b2e)) (q (w 0x289e1448a26956f 0x151a55cc1350915 0xad417a4abb8a36 0x2afe0938262957b) (w 0xf0a560c5170a99 0xe3c1e34ac3858e 0x13742f085b6958b 0x67c2864ac78b2e))))) (q (q (q (q (w 0x2b2e2f187749593 0x261a566c3030891 0xd841fa49878882 0x7ea1fac5e90602) (w 0x19c08a4acf8ed6 0x2b460d58528822b 0x91428a81c90a8d 0x15ec25145478b7e)) (q (w 0x25ee2bf897a95a7 0x2b56288857b0955 0x2b5e12a82570f6d 0x285256cc3dd0b0d) (w 0x9144cc4a15896e 0x2f4304499982f6 0x102c44040ab8156 0x2a7e1c78a9e9103))) (q (q (w 0xd9e1ad8367060d 0x2b6e25c84c10e71 0x1dae06e876b03f1 0x16dc0c6820d02f5) (w 0x19dc0f54add8b76 0x15f41c789fc8cef 0x6dc19e852693fb 0x7ec01c83b895bf)) (q (w 0x10ac3eb4ae181c2 0x8c413147d784a2 0x108c1db4ae38242 0x2b9e324868895cb) (w 0x21723cdc79b076d 0x15ec44b4ae98296 0x8742de4aeb8a22 0x14ec13484c515db)))) (q (q (q (w 0xd5e0e18357025e 0xb6a4b6c46d12d9 0x2414a4aef8626 0x2bce18d829295e3) (w 0x2bd62c5842b0b89 0x269257bc40b0eed 0xce416249a582b6 0xa241d54af9894a)) (q (w 0x2ade28b8ab695f7 0xbda57ec0a103d9 0x63c2784aff8632 0x102449a4b01863e) (w 0x2c1619984649607 0x1192583c30d0841 0xa4a584c37107b6 0xdb42a74b0b8056))) (q (q (w 0xc7c54d4b0d89c6 0x29ae1c48a6a9537 0x289a575c5e115d5 0x17a44804a2787a2) (w 0x23b625888ec9203 0x8524b7c4b112dd 0xf6453842158aee 0x4061ea810094e3)) (q (w 0x2ad2587c577146d 0x4c408a4ab58bc2 0x24be257892e822b 0x27b24acc4b112b1) (w 0x15f449149ed882a 0x24e625d89389247 0x2702482c55f1209 0x15ec4bc49c18382))))))) (q (q (q (q (q (q (w 0x129c2b084aa92f3 0x12ae1c689a0894f 0x26024d0c5df0f1d 0xc344ab4981861a) (w 0x262620a898892af 0xbfa588c05d001d 0x24b2589c3fd0812 0x15a452d492d815a)) (q (w 0x90c2dd85bf12ce 0x146c1834a5b8196 0xa540b582eb0a9a 0x5ec015831b09e2) (w 0x16640c583a70756 0x259c2df85690b36 0xae06582430f86 0x20020b5c13b03d9))) (q (q (w 0x17a4524418b8bc6 0x292606e874e85d7 0x16fa32ec65d0d05 0x35c1dc46838636) (w 0x2c5e14f8b15870a 0x7da58cc6150389 0x1262102c203040a 0x20760cc8197103a)) (q (w 0x3ba58dc29f092d 0x9042df4b1d81ba 0xf6c22d424189ca 0x155c1ce4b1f86e2) (w 0x2c8e06b83b69643 0x2c96318866b0869 0x11ea593c29f0771 0x2ca62ab826f0992)))) (q (q (q (w 0xe9a066c0cd1379 0xb9606683ab05ca 0x26f62be838f0799 0x285c17f84030735) (w 0x76c0fd4b2b8c12 0x21ac1cd4b2d81be 0x6c4c64b2f882a 0x26361ce839b0b5a)) (q (w 0x1bfa598c2950755 0x23be4778731097e 0x173e2e785cd0ae5 0x2422582cb0508bd) (w 0x13341ce83a104ea 0xdb42304b338b4e 0x28962a98a24966b 0x195a59bc3cf0749))) (q (q (w 0x8bc2d6465787e2 0x2cee09481be9673 0x2cf601e80410789 0x2cfe2bf82b91185) (w 0xaba5a0c7670b8d 0x9ec1cf4b438c9e 0x10bc21887b6968b 0x2d2625f82da968f)) (q (w 0xc1a5a5c1d50ea9 0xeaa1b1c36f06c6 0xc342284b4d8ada 0x17ac2c34b4f88a6) (w 0xd0c3db4b518af2 0x2d5614582f296a7 0x2d5e303862702ad 0x1c625acc6510ccd))))) (q (q (q (q (w 0x2d6e37b871714c2 0x183602c85fb0c19 0x172a5aec6070c3d 0xd4c29c4b5f8862) (w 0x26ce09389b296c3 0x2d8e0fd85590931 0x129a5b2c4dd0a9d 0x198c20e4b6790de)) (q (w 0xc9c29a441d8c5a 0x91a5b4c4ff0b8a 0x7a25b5c17502f2 0xb0c2544b6d826e) (w 0x109432a4b6f82ba 0x6642854b718852 0x2dd6136880296e7 0xa2c1d6802105dd))) (q (q (w 0x74c06e81f88043 0xbbe58584868517 0x192632a8649055d 0x7f25bbc4cf0f6d) (w 0x2dc3cf4b798b86 0x2df62bd85d496f7 0x2b3a5bfc299094d 0x18245a14b8181ba)) (q (w 0x129445284a29687 0xa4049800e914b 0x10ac06e87688127 0x2e0e19388028ed3) (w 0x7da5c2c24916f9 0x249c42d4b8790ce 0x2cda5c5c0dd1713 0x27cc3db4b378712)))) (q (q (q (w 0x2e3e05b87d4971b 0x4f20f3c1e70741 0x61c23e4b918032 0x4b41334b938306) (w 0x87c1138634972b 0xaac07088ca972f 0x2e6630e862e9197 0x2e6e2c684030b51)) (q (w 0x1a3a541c04b1505 0x12c1634b9d8c6a 0x2e8627e87b6973f 0x1e7a5d1c58b0b55) (w 0x2e9e05b8ba584e6 0x13e421582510b95 0x132c26487b69753 0x2eb6139839e9757))) (q (q (w 0x9241454baf816e 0x2ece02a89109763 0x18ba5dac0a513ed 0x3540764bb79222) (w 0x11fc4ff847a9773 0x10b428285c493ff 0x2dc13987d49777 0x2efe2018996977b)) (q (w 0x14430a4bc184e6 0x261230ac1c500aa 0x67c31a4bc3849a 0x11761b9845c978b) (w 0x2f1e2c683ef0b51 0x114422983ff1225 0x35c06d86089793 0x2f360bf87b69797)))))) (q (q (q (q (q (w 0x2f3e11781c104c1 0x14e45e8c1810a69 0x2f56135879e97a7 0x11525ebc12d1091) (w 0xc44464bd98812 0xf9a446c0dd0066 0x2f6e230845f06e6 0x23c07bc20901ed)) (q (w 0x2f7631586228413 0x14d25efc30d0a75 0x2f8626685a9061a 0xb6a5f1c1e50401) (w 0x9ac5f2c3270656 0x2f765ee815697cf 0x936129824d0c65 0x2cba466c8cd0ebd))) (q (q (w 0x164c3af4be986fa 0x1e06064878097d7 0x7f25f6c57f0ff9 0x154424c4bef82a2) (w 0x2fce21287b697e3 0x18024d8c40f1361 0x5544654bf581c2 0x66c0d184989197)) (q (w 0x1e4e139879297ef 0x1eaa0a7c14f02dd 0xc9c29c4bf9826a 0x4a43b24bfb865e) (w 0x2ff62f1890e8ecb 0x2f2c30482ab0771 0x30061f7899697ff 0x1cf2601c5ef0f85)))) (q (q (q (w 0x297e361873b14be 0x10c41da832d0f31 0x1944333841e980b 0x107e17e841e8ccf) (w 0xaba603c40313dd 0x182432782ff1782 0x134e26985aa8c9f 0x2c4a604c24f122d)) (q (w 0x113421480ed1796 0x822605c37d073a 0x16448e81db023e 0xbfc30c86130c12) (w 0xc44139827d111a 0xe7c3ae8b1d146a 0xdf442d832b073a 0x1ed208fc0dd0e9e))) (q (q (w 0x1cdc39687430bde 0x1ed62c785aa8413 0x171a606c4930ab9 0x90c3d34c0f84a2) (w 0x1d1c10486ca9823 0x5c1688a168413 0x5c168880c9827 0x30561dc80ef0656)) (q (w 0x113460bc01701e5 0xdf41cf839d1816 0x1d3c51a8c149817 0xdf41ce839f0622) (w 0x2d0424a81fc982b 0x19ac21a82511833 0x306e19585ff1686 0xbfa3edc7db0869))))) (q (q (q (q (w 0x10bc218858b17d2 0x89c09b81ee983b 0x134e11784d2983f 0x1bac37785e30f15) (w 0x1e2e37486f10de6 0x200a3dac2230f69 0x200a610c2750536 0x2e605c8405082e)) (q (w 0x200e288846d15a5 0x1952611c31509b5 0x122a612c4150806 0xbe420f4c2789ba) (w 0xe7c1888a16883f 0x2b1c3774c29873a 0x30ae37986eb0de2 0x30b62f185e10e4d))) (q (q (w 0x308613682a11841 0xfbc333831517bd 0x37c0474bdf97f6 0x2df62888b7c811f) (w 0x15ec23685110949 0x30c62b38484985f 0x62a054c0a90171 0x246a05cc57b0a3e)) (q (w 0x4c170491b81be 0x25062c789409867 0x18ca61ac32b1649 0x2a41cf4c37849e) (w 0x30e605b86cc8153 0x2ac61dc1d315c1 0x50c2708486987b 0x50c270848a987f)))) (q (q (q (w 0x13144e481f09883 0x2726244848b0ade 0x310e2b281dd0d31 0x15ac0ee87b90bb9) (w 0x30f61be8c3c8f73 0x99c30080e112a5 0x18ca4a9c24f1236 0x254e4a9894312aa)) (q (w 0x1d9a622c22b0b5d 0x1d9e5f485af04ba 0x3c430480330771 0xdf409680a71796) (w 0x6c212842905fe 0x1d9a623c37d0736 0x1d9e1be839b0626 0x180a624c55503d1))) (q (q (w 0xdf41cd8c470616 0x30245a14c478eee 0xe6c44682d1131a 0xdf41dc8b391286) (w 0x1c041b382f09813 0x9ac078804f05a2 0x312e42d829901ba 0x31361b3806305e1)) (q (w 0xa6413584710bb6 0x312c09486b110b6 0x313e1be839b0e56 0x11cc249863508d5) (w 0x246c596855d049e 0x19844a9408b8116 0x37421a87670cda 0xe6c17d82f90036))))))))) (q (q (q (q (q (q (q (q (w 0xcac42d447386fa 0x14e23b3c37d0cc3 0x2d0c32784d7059a 0x263448b8681033e) (w 0x97c0fe80390c02 0x22c60480f104ba 0x301c59c80dd0772 0x1d9c59283f3178e)) (q (w 0xdf41cd801b188e 0x311c23989430eee 0x2a7439d408b8eee 0x51c6268701053e) (w 0x313c09487350d62 0x9ac59283ed1896 0xa64623872b0736 0xdf4045885b0656))) (q (q (w 0x11ce1558c1a859b 0x51c244846d0e76 0xbec13c826d0e6a 0x29c42d80dd059a) (w 0xe6c135801b0116 0xb36623837d0eee 0x193e10f82270c65 0xe7404580b70de1)) (q (w 0x1ba2045c37d059a 0x31242d642cd816e 0x7443bd82f28d03 0xdf4234855d0d63) (w 0x2d0c3588ae08eef 0x90c3bb86f90532 0xe5c1f286f90d7e 0xa642c0837d075e)))) (q (q (q (w 0x1ac63e186b487cb 0xfcc1f287778bc6 0x165c42d832b164a 0x28450088110116) (w 0x9ac1ce80a70162 0x311c1be839b04f2 0x4a434d43e58dc2 0x51c1218a648ef7)) (q (w 0x1ddc39186bf122f 0x284623808b0b2e 0xe6c135839d0162 0x245c365477786fa) (w 0x2c413587770e6e 0xf941ce839b0142 0x11fa045c08b06fa 0x2dc37743e588d2))) (q (q (w 0x22c61c839c8eef 0x13dc2ec408b86fa 0x3c44468964922f 0x102c1f780dd016a) (w 0x22c2148409089a 0x1d9c59249539816 0x22c20a83ef0ecf 0x105c3b3498d8dbe)) (q (w 0x29c5ff850e8ecf 0xe7c32f8199016a 0x19bc33a853517be 0x199c21a830d0622) (w 0x30b443084c50656 0x40c12187c30b7a 0x254c04583ef06fa 0x1ad20ccc5970b46))))) (q (q (q (q (w 0x22c1f781990ece 0x98a0ccc953131a 0x51c54e465f8446 0x102c20a8b248ecf) (w 0x2184195808b07de 0x6660cc86cc92a7 0x1e3e2f182450f1d 0x26360e481cd02f5)) (q (w 0x180448d80f7011d 0x30f40f6839f003a 0x18641be8c3b03a6 0x302c0f28c3881ef) (w 0x37460a4a658332 0x299436a411f823e 0x19d4055839e94cb 0xfbc59284350622))) (q (q (w 0x19a407b86648157 0x30ec1f780ab083e 0x112c045895306fa 0x4fa055c19914ca) (w 0x196430d855d08ea 0x8cc04786090bf6 0xe7c00e8225020a 0x2ec20c87ab03d6)) (q (w 0x66461d81d30156 0x1b8404583ef06fa 0x23e46282648117 0x2a2055c1b90f59) (w 0x10141be829b1842 0x2ee00e8c288153 0x292207bc22716d9 0x30941cd408b8116)))) (q (q (q (w 0x12a40ad8244820b 0x6662bd846d0f4e 0x99a112c40d0d95 0x55a119c24f037a) (w 0x2cb448d84058336 0x2f2c19282fe883f 0x2d42298921169e 0x292232cc42b01d2)) (q (w 0x7045ef46698856 0xabc285839b0152 0x19343478c1d04f6 0x18a431885ff0c56) (w 0xe40ab86230c4e 0x7f424a819f03b2 0xdf41dc8b4103f2 0x1eb613a8b748153))) (q (q (w 0x142c1cf834d1865 0x1934347827b055e 0x189c31486310bfe 0x12540cf81570c46) (w 0x172c5c38591065a 0xdc12887a301be 0x22c3a7837d076a 0x29c05a8608806f)) (q (w 0x23160be826884f7 0x10c4217842b0151 0x37404582511236 0x2a628085c68117) (w 0x98201bc08b006d 0x1182045c5c716e6 0x14da4a9c5ef06c2 0x269456e4a658a02)))))) (q (q (q (q (q (w 0x282c26e8c309673 0x2dd60c1813e96db 0x12a2604c30d05b5 0x231c2524af995f2) (w 0x302e05886ca918f 0x1afa60ec0b10d69 0x19641da4c218162 0x217232cc37d0e9e)) (q (w 0x1454252485d8286 0x19863308b249867 0x4b442d89dd08a9 0x17bc50549dd81ba) (w 0x311e275817a987b 0x127a132c1c304c9 0xe45a14c4b8a3e 0x121c0148af2989b))) (q (q (w 0x2ffc58940298912 0x2ffe14c885a95e7 0x313e27e81530931 0x128a5bbc4cd16ed) (w 0x1b72628c15b0a52 0x1b72629c03703fe 0x165c6014c55806e 0x19863308a489807)) (q (w 0xca629d83290a6d 0x272262bc37d0735 0x1b324e4c39b04d6 0xa4c4034c5398a6) (w 0x15c09480f098b3 0x374211874e98b7 0x317e2368a7e98bb 0xd0434f805705bd)))) (q (q (q (w 0x30ca630c46105d6 0x166c631c17b10de 0x21ec4684c658ace 0x7aa633c4c704e6) (w 0x8ac5068c450732 0x22e2506c1d3098e 0x2992439c22b10e6 0x1440774a65837a)) (q (w 0x31ae41d8c5298d3 0x129a636c2990769 0x18043364c6f89ee 0x743ea4c71886a) (w 0x31d62b0848898e7 0x1d3c0fd832b1899 0x7aa63bc37d0772 0x31e60f281d3059a))) (q (q (w 0x46a63dc15103f5 0x100c3db411b9536 0x11d41cf4a9b882a 0x31f600e839e88eb) (w 0x119263fc1290fd9 0x31ac36f4c8186da 0x8ac43a8c7898d7 0x320e3128b7098f3)) (q (w 0x31ba57cc57715f1 0x31f46144c858532 0x71c0bd4c2983da 0x2d7a643c1cb18fb) (w 0x92c61b4b5f89fe 0x30f42b38a7e986f 0xd841b683069913 0x1f5405d81ee9917))))) (q (q (q (q (w 0x32362f686d48177 0x22ba647cc6b18aa 0x31ac62a8c8f0bbe 0x323e12887c6915f) (w 0x2672457c8af1491 0x199a4cec9a5048a 0x2aac62949a5869a 0x324e12285ba9923)) (q (w 0x243a3dec7bd03d5 0x108c37085751762 0x31ac6298c911492 0x243a457c8af18aa) (w 0x314e2cb85d50676 0x122262ac513094d 0x1c8a635c28d029a 0x1292648c7270976))) (q (q (w 0x51c62f4c958a3e 0xa340a48a9c98bf 0x231e46384a8851b 0x285a5b2c37116c9) (w 0xe7260bc79f182e 0x105e1be8c17082e 0x2dd64388b750ead 0xdc3d584790f3d)) (q (w 0x36c06b8416982f 0x1d5c375441781da 0x1cc425a872e992f 0x305e05b8c169933) (w 0x294262ac2b518a9 0x21bc64a4c5d98ba 0x204a64ac57b02f6 0x13940bd4813850e)))) (q (q (q (w 0x29362898a4c9937 0x321264ec1210d7d 0x1a0c5854c8582a2 0x23642b38485090e) (w 0x225a46cc4dd0bd6 0x35c05d48978a4e 0x2c2e303864e81af 0x16da623c59b188d)) (q (w 0xc643484c9f89d2 0x16ec62385be9943 0x314c44b4c47848a 0x314e1068246912f) (w 0x14e2650cca10b6d 0x6f43274ca38b86 0x2e8627d8ba0994b 0xa1c1b580670641))) (q (q (w 0xfe41ca432189d2 0xf5459f4395813a 0x26f622189bc87f3 0x299a4b6c57f12d9) (w 0x178c4c34a67879e 0x2ca625e8b28930f 0x2d92586c5ef1619 0x17844e84b3f8bde)) (q (w 0x15962b287b896cb 0x107a3dcc1531039 0x2424595441f800a 0xae52d802a903b) (w 0x1daa52dc0331825 0x2bac52882490846 0x304e3d6839e9657 0x1b525aecb5d0279))))))) (q (q (q (q (q (q (w 0xf843674ca7910e 0x32a665386e114ea 0x16ec2df859b1935 0x2aac3664c9b848a) (w 0x32a60ff8ca91957 0x2e9e3748ba70e45 0x1cdc64b821d0f4d 0x74c3de4ba7974e)) (q (w 0x1adc090875c8f7b 0x1bb42368c4b0f1e 0x22bc3de878b096e 0x17b437085970b46) (w 0x2e944438ba7194e 0x15c079478b9952 0x32ac3c5478f8252 0x16f23c5c6dd03fe))) (q (q (w 0x30c42de47bd8ace 0x2b9c28548af84d6 0x2b9e09080ec8a17 0x2e96236851d093d) (w 0x37442d8c4d03f9 0x2e9e48d837d016a 0x1e42618c5eb09d9 0x30e43c547918aea)) (q (w 0x30e621d83068f17 0x1e2a625c0b10d85 0x13c44cc478b83fe 0x7040de86349333) (w 0x1e2e3c586dc989b 0x1962457c8af0f3d 0x32142e546598856 0x325e215880f170e)))) (q (q (q (w 0x2b4a654c4dd0b79 0x325a636c42318da 0x10c45d34c9784a2 0x292406e8c15174f) (w 0x26344208c94982b 0x14446368a509083 0xdf437085970bc2 0xed414c8b3898db)) (q (w 0x2bac52884231673 0x15842b386e10bc2 0x1cf2636c37d18da 0x1bb2656c7370962) (w 0x1c92657c6eb0962 0x305c3c547a98f52 0xdc6368caf0dae 0x1b8260bccab0f16))) (q (q (w 0x2dec3664c6d958e 0x1374236848504d6 0xb6406b4b7b982e 0x3cc076821d005e) (w 0x2dc096879f115e 0x1e2c238803706fa 0x1adc305841681af 0x7bc09a8c2685b3)) (q (w 0x22bc1cf821d04d6 0x1b5220bc4dd06fa 0x1b3460b84dd01ae 0x305c05b841681af) (w 0x1adc09282d8882f 0x73c0e4869f188e 0x1bb425c86e3167e 0x2dec06b85ef082e))))) (q (q (q (q (w 0x1e2c01b8c1708e2 0x2bac1be8b3881af 0x178452884230af6 0x22345a141258b2e) (w 0x37442d80f10852 0x29c05a812d1492 0x1cb425f82d986fa 0x12343c580370e6e)) (q (w 0x1ac2092c125023e 0x105e2f08597081a 0xb6418584b1142d 0x277407884550066) (w 0x29c09680dd10b6 0xe741cd801b006e 0x1ea420b869f86fa 0x1e2c01b8125195a))) (q (q (w 0x2e9c524412581ae 0x1c8c25f8251082f 0xdc246811f0cb2 0x1b0232cc78b024a) (w 0x124436c46b18962 0x10ac1288b87101e 0xdf409286590f52 0x31b4092c78b006e)) (q (w 0x1e7c3348c208cb3 0x9ac65482430cb2 0x51c53f8c270ace 0x5ea092c0d7024a) (w 0x1bf232cc8091252 0x1cba35bc4bf0962 0x22be35b86fb0972 0x5e428a8bff16cd)))) (q (q (q (w 0x35c1be82410cb2 0x297a494c1250bde 0x168c6568c030d62 0x10bc23946b18bde) (w 0x9443a788a1082e 0x2c405380b50d62 0x22bc16580dd023e 0x35c3c580371252)) (q (w 0x322220bc1250896 0x35c0928417028e 0x49625d86da81af 0xda20bc8fd1931) (w 0x1e2c06b86d7024a 0x11ce2b385ba824b 0x1ac637784b50dd9 0x1e7c1358bf91539))) (q (q (w 0x23f636680b7024a 0x246c1408645186d 0x30a400e82270622 0x1e7c3d587df073a) (w 0x24a61be81d31876 0x24a24eec4b50db5 0x23f456d86b1016e 0x49423880d7006e)) (q (w 0x2f543b348fd8f16 0x302a494c12511fa 0x259c1218c21192e 0xdf40a385810bee) (w 0x35c47e81250142 0x30824b3c11f0f16 0x108c183800f01f6 0x237c5278a4905b2)))))) (q (q (q (q (q (w 0x51c40b848d051a 0x1b6c26089670b2e 0x35c47e812508da 0x259e3c5811f006e) (w 0x12344b382d90df1 0xdc06b86db0982 0x2bca4b3c11f0f16 0x1d2434f80a7016a)) (q (w 0x1d261be87270e72 0x1d2425a82d90e49 0x259c16cc03715b6 0x1d2606b878b023e) (w 0x7c410481d1154d 0x1b1414c82430332 0x168c06e80b110b6 0x112c0a3847106fa))) (q (q (w 0x35c09288fd0142 0x7c41218c1c8333 0x37405a8c7703a2 0x13040a3848d014e) (w 0x49447e80a10332 0x1e2c01b87491252 0x90c42281fa8333 0x2c442d86c50922)) (q (w 0x51c1be873901ba 0x49447e811f0142 0x1e2c06b8199006e 0x90c4228c768413) (w 0x312c05380dd016a 0x2b6c0a38209096a 0x49447e811f0142 0x1e2c06b8199006e)))) (q (q (q (w 0x1bfc25a86fc81af 0x6661ef8586824b 0x2a62104c5ed15b1 0x9c1d647498186) (w 0x1dd2013c291113e 0x99a148c5970d1a 0x934346c263194a 0x1e2e1958b428eeb)) (q (w 0x21160c2817d0a75 0x53a0d4c1a902f5 0x23f6568814f82ea 0x227a494c1c10499) (w 0x18ca4b3c46d0292 0x9a250bc221045a 0x1f02494c2631252 0x1f0609d816b04ee))) (q (q (w 0x1d841c18b290ca9 0x15a45044761876e 0x193a52fc4e30f3a 0x5c63ba892902e2) (w 0x7540f547758c0e 0x13dc5bf8b8a83ab 0x3745f780dd1682 0x2a662c082009253)) (q (w 0x22340c1820317b9 0x7ec58e87df0336 0x3740e987ab0516 0x2b3c642879a95a3) (w 0x15dc1044aeb90a2 0x35c36e86d115e7 0x89c46281ee963b 0x2a6458e8ca6918b))))) (q (q (q (q (w 0x10ac06e8aea9533 0x2c7611387de95d7 0xeda54bc3db152d 0x4c45254b3986f6) (w 0x2cfe14783069497 0xb725b3c12d04c5 0x242d84b7b8616 0x1fe45a68331052a)) (q (w 0x72461984e309ba 0x15dc2a3899d02b6 0x326c28a8c3107be 0x2bac37445158bd6) (w 0x80406b86e515e6 0x3ec18345479556 0x3c44468b568b63 0x165c2f08b2a8dcb))) (q (q (w 0x151e2a386e08ff3 0x111e1808303088d 0x177c510851f1925 0x1454348499d8b2e) (w 0x1a6436a8447133a 0x177c35a85bb047a 0xebc57985470b2e 0x15dc54c80af0142)) (q (w 0x35c36842018402 0x1b34100c201047b 0x14561c183b6888f 0xe145914547885e) (w 0xc5c19a83068d33 0x2a661148262933b 0xe924c5c6351315 0xe2c1d24af3852a)))) (q (q (q (w 0x290606e8a409647 0x2252595c85701d9 0x278c1d2489582ea 0x158c2c185b71472) (w 0x166459f45838abe 0xe925b6ca0b16da 0x10ec5284b7f8ad2 0xe9c08e8898970f)) (q (w 0x5ea44cc3db1612 0x166c42e898d1576 0x176255dc4dd0ace 0x83c0bd85191762) (w 0xc1c1c5843b1546 0x91c0858c60974f 0x2a8c528820f0d2e 0x1b8c183838b0876))) (q (q (w 0x1e9c1488ba71206 0x181a123c59713a2 0x10ee05280b3111a 0x3fc00580c51661) (w 0x2744183838b1546 0x90432c81790056 0x11a45ab81fa9207 0xeac135847b0ab2)) (q (w 0x28405680a3111a 0x2b606e80ed01e2 0x16641c58a09098a 0x1dc401586cb0326) (w 0x2c3418347718e6e 0x240c36581210ee2 0x90432c81c90056 0x238428c86e08ee3)))))))) (q (q (q (q (q (q (q (w 0x90432c81c90ee2 0xb2457883aa8ee3 0x6cc629833f021e 0x15ec2ec895315ba) (w 0x145c14884410ac6 0xc042cb87a7130e 0x10ec319490386c2 0x3b4078824f0496)) (q (w 0x74c06e828b01ee 0xebc48186e08877 0x72428d854c9207 0x240c12083610cb2) (w 0x1f1412281328483 0xcec47081c9039e 0x9061208b09163e 0x2db2122ca3915e5))) (q (q (w 0x2b6c092451b9576 0xdec572890e824b 0x92405083ab0ac6 0xeae06e828b0fbe) (w 0x236c21180b90e71 0x1a4c42d83b707b6 0x3b405680a106f6 0xebc39886c50242)) (q (w 0x64c06e8acb098a 0x92448b40ad9012 0x2e606e8b8b1176 0x28fa349c091019d) (w 0x15a412247c58242 0x236e6508aa5048b 0x29b2104c55f0411 0x16ea470c3dd150e)))) (q (q (q (w 0x2cc3e042098412 0x240e21183ba8f83 0x115205cc0dd0172 0x243e1a584118822) (w 0x67c196850b055d 0x219c0fb880f092a 0x94407087530b96 0x1ad2070c42b0fae)) (q (w 0x2dfc2dd450b824e 0x98c0e08c36901f 0xd3c208491784d2 0x254e5ac8420869f) (w 0x282627d82a50f11 0x18aa51fc3850771 0xe0c5114a6d844e 0x2a1e1a582fe9447))) (q (q (w 0x194c48b8233142d 0x1d8614d8760954b 0x245a55dc0df17e9 0x5c1414ae5942e) (w 0x2dc2141c2df05b6 0xb6c18882830c86 0x2aec51f4af188aa 0x9dc1378b710c02)) (q (w 0x9de14f88cb05b6 0x2a9251fc35f1579 0xa7c05c434f869e 0x2cc05286089577) (w 0x114c16983ba957b 0x243e4878b7115e7 0xeec192840112c9 0x10062298451169e))))) (q (q (q (q (w 0x10045b883510821 0x17fc307890f00b2 0x100600980a30c02 0x32c31e83a30759) (w 0xa7c13b8af08823 0xedc1c18b0684ef 0x9da31ec45308a2 0xa7c45d850d06a6)) (q (w 0xec460642778852 0x18341ab850d1176 0x10a4212859504ee 0x181c34386630c7a) (w 0x22345ab85ff0bf6 0x2cc052824f0496 0x290c14580f103f6 0x170406b85a301ba))) (q (q (w 0x4b452081d30b2e 0x41c03c826884ef 0x114457980bf0c1a 0x41e009869908a6) (w 0xec607885a30801 0x1b6c35a85e10055 0x3c444683b10d9a 0xec613b80dd1486)) (q (w 0x18ac48981c10f5d 0xb2c02c860f0c26 0x90c2de841107d2 0x112c1d786cd0d6a) (w 0x24740cd824b0a56 0xd5c20080bf165a 0x4c08384250762 0x37452180f1111a)))) (q (q (q (w 0x165c2c080d70b46 0x189a083c12d04ee 0x9de157819b8c9a 0x41e08387690dc1) (w 0x3a1d8c28905e1 0x2fa208c05d00c2 0x4c0198401070a 0x3c407683b70776)) (q (w 0x4d413587ce8b2b 0x16f4262895908f6 0x12c436b460f88d2 0x198e0838ac70c7b) (w 0x32b23d7c4c10d9d 0x12e425a848d01c2 0x2845a6848481c3 0x3743818a430512))) (q (q (w 0x12e407084dd0ed2 0x7ea3e7c663020e 0x2cc052824f0dca 0x3740e98ad10ee6) (w 0xdec42d46e58dda 0x290c24880a115f6 0x1bfc06e81d303f6 0x12e43e786ef0e62)) (q (w 0x111c37284b50962 0x1f5c38146e5820e 0x3840a38c270512 0x198c08384b901ba) (w 0x9dc42d40e18dca 0x100405f8385083e 0x1654009888d0852 0x37425f80ed01e2)))))) (q (q (q (q (q (w 0x9dc62f873684ef 0x168c36c87f915d6 0x1b940f2810701ae 0x9dc39840e181c2) (w 0x1b5a13bc417091a 0x168c13b84018976 0x9de0f2810701ae 0x165636c89dd020d)) (q (w 0x8ec0ee83a30ae5 0x8ee2cb857b192a 0x8ec38143a38e86 0x121c57583a30982) (w 0x1d9c2368a6115d2 0x41c13b81470b2a 0x38609686e501c2 0x1b8a083c7af0db5))) (q (q (w 0x226211dc6ed0972 0x37458f84231672 0xf6c52f42778bde 0x2c6c2a88a7a8747) (w 0x24b450b459589f2 0xbdc02082ec8cc7 0x1a5e34b80b88dcb 0x2c92376c927164d)) (q (w 0x235459383831652 0x1c0c504821703ea 0x125a10bc2510e86 0x1dc21d9c5510766) (w 0x2d723b8c5ef0482 0x2584130817d003a 0x1e9c262821d1462 0x30645c547739596)))) (q (q (q (w 0x2a623d7c0dd04a2 0x38436a47cf8242 0x17bc12387028faf 0x2c5c3e089f6848f) (w 0x7940e980f7048e 0x1f5c13b85ef0482 0x1dc434b86f2848f 0x9dc12582470d2f)) (q (w 0x11a45fb87d70bde 0x9dc1458696848f 0x91e12387d70bde 0x1e9c1488ba70dd5) (w 0x91c39b877113a2 0x9063eb85ef0482 0xb72123c0551335 0x1ebc12042778036))) (q (q (w 0x2cc30342418c7a 0x3dc0f58c37014a 0x232c21d81d304ba 0x2b9c4968ae48523) (w 0x32c307443b8242 0x232c21d460f8486 0x183c35f869781ba 0x2fdc14886e98dd2)) (q (w 0x384396859708d2 0x313c14586e88ee3 0x165c3b880e108d2 0x1ba607087270e5a) (w 0xa4612084170521 0x30b43d3860f0159 0x2b607087430dde 0x76c59283f30ab9))))) (q (q (q (q (w 0x19042fd83850d32 0xa7c184801d04fe 0x2e43488a3112c2 0x35c56585e3098a) (w 0x2824465846901c2 0x1a5c30786ca8173 0x2e605680b90de6 0x1bcc34b83db1299)) (q (w 0x15a42cb8743042e 0x1ba407082910172 0x90420b846917ee 0x2b210bc28b0173) (w 0x247446585970ee6 0x9fe098845c815b 0x10ec1ed86b30d96 0x2b43a187030eca))) (q (q (w 0x7f4376842302a6 0x85c06e88cb0ed6 0x90420b86e90172 0x8742f183aa815b) (w 0x38439187370f4e 0x1b040c986968173 0x2e4375802b0cb2 0x1e9c0c684f10636)) (q (w 0x1cc439b8acb0bc6 0x105c07080ad0e46 0x30f2056c7af0482 0x7d424e40b98a36) (w 0x17bc05c41f59176 0x1d7c1d987c68173 0x15b43f7421789f2 0x9743ae4241945e)))) (q (q (q (w 0xeea148c28b0fbe 0x3745c588bb0b86 0xece0a382408757 0x2cc1c1832f18e1) (w 0x232c42d88d51176 0x2c5c14f80dd0522 0x2a5c36743f381c2 0x1f5c1f982910142)) (q (w 0x15416e4291815a 0x2c44179427184e2 0xf6c14487810e92 0xa4216ec6cf0d6a) (w 0x9c42ff42919556 0xcbc21a8b250cd6 0x216c45d83bb0706 0x2c5c14f80dd1196))) (q (q (w 0x30aa070c0e104e3 0xe0e23886ff0766 0x1b8c3818c110d71 0x54c34b82dc8767) (w 0xe0c45d8b630532 0x38406e85a30172 0x51c36642dd8fae 0x1a5c1d9824107e7)) (q (w 0x3841c182dd09fa 0x1ebc2d187d70172 0xbda070c0ad0522 0x2c8c1c6841106ce) (w 0x9061ed8289145e 0x1f5c05c80e1024a 0x6e455040ad815a 0x2b605686d88173))))))) (q (q (q (q (q (q (w 0x2b2070c7610775 0x9444944291888e 0x24b4444860685bb 0xece18d85bc8707) (w 0x98a22ec21d0fc9 0x2024090851f170a 0x1b8435a85970bc6 0x1b8227ec243043a)) (q (w 0x1f5c05684fd0f4e 0x2b605682dd0522 0x18da148c1ab02dd 0x161a27ec1c50c0a) (w 0xf541e1451f8b06 0xf5c53a4583887e 0xe241e783c28b87 0x144e28988f08bf7))) (q (q (w 0x3fa307c5e31245 0x190604c820f0216 0x18fc1bb46598b76 0x258231fc303060a) (w 0x1c5c259c2730966 0x30f45a886f70e32 0xc0c18283771862 0x1a5e2cc85b7098a)) (q (w 0x1ec438d87b30d49 0x1b8e1b888b50af2 0x1a5c5a8863f0e09 0xc0c18286e306ee) (w 0x2a7c3f6871a8c7f 0x16642dd821d0216 0x4cc1b880d7023a 0x1a5e22f845b06e6)))) (q (q (q (w 0x116c1b9813308bd 0x42c49985be8dd3 0x12d41a0845f0dd2 0x1ab435586b309f2) (w 0x248c22d837106e6 0x1a5c3528a9f07f2 0x116c182837106e6 0x34163469781ae)) (q (w 0x83c32080ff078a 0x2dc07946418b76 0x1a9437b86e700ae 0x117c5498a9e8d67) (w 0x35c35946e78b32 0x47409987c30dce 0xdd42cc869708be 0x35c36946b388b6))) (q (q (w 0x15fc32c8ac48dd7 0x1bac54f86418c82 0x1a5c35983770262 0x116c2cc8303060a) (w 0xc14320465988be 0x1b9c54f845f0b32 0x4741ba863e8c83 0x1c8425b89368c7f)) (q (w 0x1c6c2768a8b0e32 0x1bdc2db84c50c7e 0x166418286410e3a 0x35c22d834108be) (w 0x474371463f8cb2 0x42c099464186e6 0x190438e8a9f0b76 0x117c2cc863f06e6))))) (q (q (q (q (w 0x42e32c80d708b6 0xe9c1fd820f0211 0x16ec36885990716 0x426085845f0b32) (w 0x42e07889b505bd 0x2ee2ad81d70175 0xf0a0ebc1290d39 0x18fe21e83d50566)) (q (w 0x422320c57d0315 0x15f42c141098872 0x10b427f85ca8b07 0x147415f8ad28cb3) (w 0x3c400980ec8d2f 0x554155889c8d67 0x4e609c847c8dc7 0x1b9e4aa89430c5d))) (q (q (w 0x1bb62be843f17f9 0x3b4079802f12b5 0x165c2fb46ef9402 0x5ba38ec5bf0b7a) (w 0x1d860a484890046 0x30ba3b8c57711e1 0xe92025c8030096 0xffc17f4773967e)) (q (w 0xbc00b89088f5f 0x3b407983a1073a 0xc4019849a805f 0x1efa24dc96f01e2) (w 0xc440247b18196 0x7f435980f103b2 0x1f0648e89db03f2 0x136e31a868509b5)))) (q (q (q (w 0x1f5e45d89150775 0x1f9606b80ad0e0d 0x13b23f6c4451249 0xc4460447f98be2) (w 0x131c2998282900b 0x1e363c684329113 0x2d02320c43f0c81 0x27e44f3489984a2)) (q (w 0x22d6282878c913b 0xa8e0aa82a30939 0x12760768bb301e5 0x1d4245dc0e30799) (w 0x125a3a8c26d099a 0x26fa156c499055a 0x16940f5449987fe 0x21fc45e45a58aaa))) (q (q (w 0x15fc3ca487f8832 0x94442a8aa0917b 0x2dc56848558b16 0x1d4620a875091ab) (w 0x23c605380b50c0d 0x31fa487cc510951 0x313c30249158456 0x745c9813d0c36)) (q (w 0x24961ef83a49247 0x122493c43d0091 0x210456949338872 0x14442b3859d0b3e) (w 0xeca420c5e914a2 0x2fdc04743b38ace 0xa2c05f408f88d2 0xad44e349379236)))))) (q (q (q (q (q (w 0x107c6418698929b 0x2596205874692b7 0x2b923c9c7930735 0x11524b7c0d50706) (w 0x26d61a5899b881e 0x1212289c2bf0a25 0x74c53749bf89be 0x27e621483ba93cf)) (q (w 0xf0a520c7f10e05 0x297e2bf84a30676 0x23062bf82bf1181 0x29ee0c3818104d1) (w 0xea2449c0511125 0xd144d243a9871a 0x2a2e21c8ac4934b 0x2a4e1b085f108b5))) (q (q (w 0x2d422a1c54305ed 0x8c45024a9787b2 0x18e62f486389533 0x2a86205898908a9) (w 0x243c18083351299 0x234c1dd494d8946 0x1a2469c0dd1702 0x6dc03b40698606)) (q (w 0x6de2f6858680ef 0x33a565cb570409 0x10e41b14ad18012 0x2b4e098845f08ca) (w 0x2ba626384af12c1 0x2372575c3d913a5 0x78404f48dd86d2 0xf1c1fb8572813f)))) (q (q (q (w 0xe9c1fbc091012a 0x2bc6236857f0712 0x2872289c57f0a25 0xafc52f4af389be) (w 0x27f455782c694bf 0x1de19e8076960f 0xcf602a80510c01 0xb12588c1490fdd)) (q (w 0xe8258dc8030096 0x1d8c3ac4b2784da 0xf0a198c3350662 0x1d662bc83d30712) (w 0x27d2466c4f91199 0x10b43774035806a 0x2ca600d880c93eb 0x12a2598c09b0ae5))) (q (q (w 0x15fc15c846d0362 0x183a291c5230a52 0xc04566460f887e 0x11142be894e959b) (w 0x9b4442494f8a2e 0x2ce60968268910b 0xe6a5acc343089d 0x29625aec0b51212)) (q (w 0x4b45024a598586 0x17415b83b096c7 0x2db6064876c8763 0x29e45358091001d) (w 0x60e0c1848094d7 0xfea240c00d15a1 0x99a049c3a50126 0x1f045b18a7982fe))))) (q (q (q (q (w 0x272a568c12d04a2 0x5fc3e049cb8b3a 0x2b740da880096ff 0x218a400c5970bae) (w 0xe241e98a3914d6 0x2b762f0880094d7 0x21720d4c2130351 0xc741494b8588da)) (q (w 0x208c5d64025804a 0x2a7218ec273098e 0x5a40b684a905ce 0x2632173c57708da) (w 0x208e2a685d30b3e 0xf0c472839101c5 0x1eaa5d3c57d087e 0x228c5d6c0b3002a))) (q (q (w 0x16861c985a09763 0x52c243818d03e1 0x227e44f800e8297 0x53644f814d001d) (w 0x3a415c38f1055 0x7a2060c0c1018e 0x2cfc24246738ce6 0x65c18787b6913f)) (q (w 0x250c13482630b5e 0x66c2024bb392aa 0xc543fa419b855e 0x162c3bc85ab0116) (w 0xcbc2c585ad07de 0x1e22045c7a10e9a 0xbaa3fac8ed1592 0xe449b42eb8262)))) (q (q (q (w 0x2e2c3ae81fd0d66 0x12440fe493781ba 0x2d4a564c0dd1716 0x2d3c228845307fe) (w 0x7e420281fa969f 0x2d4e2f18800880b 0x17725aecb5d0741 0x29ce2c4855114e6)) (q (w 0x2e765b989311739 0x8bc13081810b55 0x20a41878aee8b57 0x68c3cc4aef900a) (w 0x179427641a38e9a 0x23862f688e097ab 0x1e72104c5ed0411 0x15dc2514bef87b6))) (q (q (w 0x24ce1c7893297eb 0xcc25fbc3dd0749 0x12fc5074331888a 0x2fe62af8c64941f) (w 0x66a034c00b00d1 0xa6c4fc419b8072 0x1e4e139879293f3 0x22224edc24f13b5)) (q (w 0x15dc4a645318a62 0x126e258849a9113 0x1cea4a6c127069d 0x3a5fec7010972) (w 0x237e46f8bff851a 0x1cd231ec63d0db1 0x2282601c73b0962 0xe7418880ef14b6)))))))))) (q (q (q (q (q (q (w 0x1b6252dc79f06fa 0xcac40649dd93ba 0x228452d874f0006 0x1a042628ab88007) (w 0x8ac1358399188a 0x2ae606b86de8d03 0x11e405d80db0005 0x7bc0f5879f0622)) (q (w 0x8ac05b87f3180e 0x11e655c82cb006e 0x100c07780330c91 0xdf43cf839d0622) (w 0x105c2468ab90596 0x374450874f0656 0x17042f940ef806e 0x2f6e2018bdb164a))) (q (q (w 0xdcc178826b0736 0x12ec4f686ad00c6 0x108c2c083970896 0xe6c20a8bda8d5b) (w 0x18c1b982f104d6 0x47409486ad0d52 0x29c5a1803301e2 0x108c19580ef016a)) (q (w 0x374450874f0532 0xebc2258417091a 0xb2c1be8037072e 0x3be55c858101ae) (w 0x194433782dd0869 0x112c1cd84150806 0x22843a7832b06fa 0x3c412e85ac882f)))) (q (q (q (w 0xe4019855503fa 0x29c1cc8b4318ee 0xcac20b811f016a 0xb2c450848d0e9e) (w 0x19bc3ed44179572 0x100c40e86510072 0x29c4e4832b082a 0x11c41be80a1016a)) (q (w 0x19460a3874f1142 0xe7451a83110005 0x105c35886510f3e 0xdf401b844b0e9e) (w 0x11c423c8ab90596 0x1d1a001c0dd01de 0x200c1cd8c2505ba 0x35c4508299054e))) (q (q (w 0x2d413d8bcb06fa 0x14ac261865b0cfa 0xc24682cb08e2 0x1e7c3b3826b006e) (w 0x18c2077c76704d6 0x235437942a78862 0x2fa421782a6882f 0x35c378858b1492)) (q (w 0xa64211884e854f 0x123420b88031082 0xa9a20bc00301de 0x14ac261867911aa) (w 0xb2c01b84710006 0x3be20b80ef091a 0xa9e1cd8b290739 0x265a20bc28715e5))))) (q (q (q (q (w 0x100c6038b9b13d6 0x2e1a217c37d05f6 0x9ea218c5e90b3a 0x19d41ce855515c2) (w 0x2c9421a8415165e 0x112c52488a10656 0x37406b874706fa 0x9445648c1488f3)) (q (w 0x2d452d4651806e 0x12441558b2d1836 0x3744508a49006e 0xb2c22586d90cf3) (w 0x19f61f680ef08e2 0x11e2082c6010209 0x14ac16585e9085e 0x11e655c84710006))) (q (q (w 0x3bc22586790e79 0xc2958471085e 0xc1a354cab90596 0x237433e86a9156e) (w 0x1b9a23cc4790006 0x4a432d89db184a 0x19e419586ab0986 0xdc06e8a4910b6)) (q (w 0x3bc225842f06fa 0xc29584711572 0xc23c81cf0596 0x11e61178b3a81df) (w 0x3bc16584710ca1 0x130e01b863d01df 0x2e6c2178477132d 0x130a328c0370806)))) (q (q (q (w 0x69c252465b85ba 0x69e2bd85671066 0x18e441b867998ba 0xdc439b85110bd2) (w 0x130c32d80ef0006 0x17a433c863881df 0x130c00183710a22 0xdf422586608cf3)) (q (w 0xb2c001852b0ca2 0x35c32d874713da 0x196e33c80ef81de 0x3bc28885e9106d) (w 0xc1b884c30cb6 0x10c464588368007 0x27c2077c5e90a22 0xdb414980090046))) (q (q (w 0x138462081430a9e 0x5d407788af039a 0x12e436740ef8bd2 0x1b64001803706e3) (w 0x130c58d88468987 0xdc00183af0882 0x137c0b18a808987 0x20820b1c5450a9a)) (q (w 0x15840b1836d0526 0x58441980090ba6 0x17a42ec8397035a 0x51c438823a82c7) (w 0x174c63a84e1826a 0xdb418382930b3a 0x17a442088af06c2 0xe5c01b80030986)))))) (q (w 0x1384244465b8012 0x208c26f85610526 0x22bc004865b0a8a 0xc26185e91082) (w 0x270c397006e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1013420425197838421),(3,220453289377796),(15,7674638256168252850309),(16,7969952820925856006277),(18,116561655931021),(19,1031448573979041925),(20,8449626715836416032917),(21,1153060607123431581),(23,3394583758416938008596),(26,468430992672440327),(27,66527433515093),(31,1108012517093875847),(34,13825794191),(36,9076798002144061571207),(37,1148550411634647175),(52,923325895078477957),(55,1067447680156934276),(59,16040190086),(68,25389360799404313821626372),(69,4686036006255144190012),(70,1270064574820999191),(71,3837386693622570016800),(73,619037123106325548285136380038),(77,12081062043),(79,7748474768760792842387),(84,572024230469156911),(85,12819243040),(86,139102516093015),(92,11879309372),(93,247613700187344257582085865478),(95,25389360799403214108672004),(96,99516339626118),(102,117110136283270),(107,16979255381),(112,34155881069802362142638084),(114,1753239),(115,562996688168853533),(119,631422266118165427859403776105),(123,55528894382125),(125,1126021967331434643),(128,1013428127551529120),(130,309510702520629225838648279044),(131,131954818097257),(132,9445872500154771898583),(133,4990022472863264538348701790502920),(138,8301958157414907936913),(141,76171182140333495109787796),(143,5839167508),(146,1080990367828877417),(156,3984965149814423920645),(165,8449626698792509481108),(166,8449626716384896630918),(167,68915413338630151222657156),(175,9187519004481194483847),(177,347128062080513260629787370273763457556565),(181,454892702778163205),(184,1819524076029780000),(185,220455974060076),(193,3984965149812410785837),(197,9408979023553500029150),(204,1153058410315030729),(205,3763487111394867273767),(206,3355828239),(208,972894631259349140),(209,69827377741871),(211,9408970011955728621740),(212,105015240130715),(219,1139547611433017560),(223,32988368994321),(234,32989308690452),(235,1179681),(243,3394583752918373408805),(250,4058752127208035762239),(256,1139537711398051893),(258,4094124070),(260,1139547610023633084),(266,1121527164602957921),(267,38387564205356126589927447),(268,9445881518899099820187),(274,9371648620262064889941),(281,7583686688),(283,37478951172067865758367772),(285,8486403092796035375156),(286,16980279383),(288,125909182619849),(290,9261292464478787043528),(291,468429891483254789),(294,222109872152620),(306,508940846780121105),(312,4649047937567345533001),(315,3837251568588701106181),(317,224855832305670),(319,8302034751047320445073),(321,802216581217963559589350285382),(325,5838979125),(326,127008962584709),(328,1076456529350393992),(337,495453140528209927),(339,247615816471723975772100722760),(342,807170154911494033511581073480),(358,1008905279020638229),(364,72544035688024499699752981),(366,15503188055),(370,7859258841836291530886),(371,1121523316177838217),(373,9408924968812025192593),(375,71335072983978957992427717),(383,224306412503116),(398,37783101295547712356818964),(400,9335083938325132976273),(404,508966138500735024),(408,9445881502405955821775),(411,9076770979996205965462),(414,218257957208073),(423,4169401059305471606813),(426,436900845800652817),(427,9335178463333262827537),(433,123709689569425),(435,123709689569481),(440,109959283810407),(444,594278926672802243065335120008),(449,14942191480071667204102),(451,15052948535398095282194),(458,117661972979867),(465,9335137992516583399625),(468,972894630655205523),(469,572014334193623110),(472,8449568166842707026055),(473,1139535514053419196),(482,999917878962077846),(485,1013428127551529110),(497,8523404687681584226503),(498,468430992873914404),(505,15369281588),(506,9408974517204422500559),(507,609134811717862121814629720211),(508,1040455223679312073),(512,125352446664809),(514,1324114368895565830),(520,13490077833),(523,1085494519158907081),(526,29017651170518961356374044),(527,161635055099923),(535,37783064384039669004410952),(536,1148550411634614491),(539,12913288357382778961998),(541,508932048606642182),(547,139103724535895),(558,12684894270),(561,77380144799408473029337248),(565,224307217989731),(569,140754468757692),(570,3726688205987186515988),(572,8388976657),(576,98966516703367),(588,68726725288027),(589,4464575992131244785671),(590,218257957322772),(591,1148554810150936802),(595,130857387475110),(597,118761551470739),(601,486445391383535689),(609,77077913344508657717141589),(617,68727664844845),(620,37480832969667857997201445),(621,37480722248663321169739820),(624,631422266597839284833390092373),(630,140754200355032),(638,4132331908230449299472),(645,10469777441),(649,1085494519158989007),(650,51683154124822),(653,9445872514449899561173),(655,77380587629359230252392648),(657,76775645059170552631640265),(664,6571810230749138735093132105924657),(673,77682376308355324911845512),(675,69825095983126),(690,77077913330979720920457388),(705,9408852905719624179910),(714,4685981958661636546633),(720,9076816018189959184531),(722,563017579627978772),(725,68727664525357),(728,9224371949235441213587),(730,46732801359908),(737,140204444491991),(743,9482775003198496850098),(748,1153061708313116862),(749,9298185943824139460677),(765,9076811516241478590662),(766,436895898602283028),(767,216055242866692),(768,218254266122244),(769,6510313552),(770,213858904293420),(771,222652312633348),(772,224851335888900),(773,98966516178965),(774,2656412220204165152772),(775,77078356133924276428005582),(776,3252489),(777,3350793),(778,277320633504121257556701216777),(780,3350811),(782,3252517),(784,3350821),(786,3252519),(788,3350823),(789,216057927548972),(790,213861052039244),(791,217707194990636),(792,216060075294796),(793,222105241501740),(794,224854020571180),(796,9408924972110761820336),(798,126459139006569),(799,9076811512392852299977),(800,1148557009174143191),(801,3252549),(802,3318085),(804,30830929165428868883472390),(805,3285319),(806,3318087),(807,222105442885678),(808,37783396479476191304785992),(809,222657145061452),(810,217709342736460),(811,14757823148216879308818),(812,572019281593229374),(814,2990417),(815,68723637968928),(817,274744867983368198),(819,37480242601799905253621788),(820,69825498636373),(824,4422080338314117699579800034803847),(825,1134992871561510948),(827,18135842856281024290144260),(829,9445818464106740195533),(832,8449171782446271078421),(833,1153060606586691772),(837,140202833862860),(838,1819516376025833504),(840,9445872513900076630220),(841,810733704968315012),(842,8892344072204908544136),(843,1148544913740849359),(844,6308945939),(847,544988887400505429),(857,2147663877),(859,1035937873579024485),(881,6912925703),(882,972891882211803271),(883,1783494178089844768),(884,9445746397715736633500),(885,16980295765),(886,1148557008301646014),(887,3726656680789526446100),(910,9335169525961855860924),(932,118761551274131),(933,46732801212438),(934,69827377741886),(935,51682885672982),(936,563012081533165641),(937,69825297276990),(938,46733271146546),(939,5704745013),(940,1121518367436087494),(941,1747451633954234372),(942,5838733332),(943,572024230469492798),(944,1031448571294302341),(945,1153061708313116883),(946,7583809553),(948,8523620439),(949,6308945982),(950,959353042293014660),(951,68723033915421),(952,1121527164602982598),(953,8449590689239293116622),(954,38387563975633508300275716),(955,1080962874132307989),(956,69827377725500),(957,85771570913308),(958,7969952822025367224453),(959,7969952822025367494789),(960,1031443076219117701),(961,126456656355462),(962,140204713124076),(963,140754468921580),(964,495453140528439366),(965,30831113605845255811284996),(966,3542202753600629358668),(967,4899110929),(968,140204713124056),(969,3837377681477190885412),(970,9076838540038265970854),(971,8523368657784919367830),(972,69827377872990),(973,572017632124526614),(974,972894631594926281),(976,69827377872958),(977,8523825246),(978,8523849822),(979,140204712927420),(980,8486529217774857560160),(981,3557064724),(982,27203967239142594794635270),(983,15053106167432971141196),(984,1013428127954018461),(985,69826571927569),(986,8389492795),(987,3320765255823988736044),(988,57181517258799),(989,968384434159108228),(990,139104060465340),(991,123709488275604),(992,34087813513238),(993,1153060609606459549),(994,3557007382),(995,572019281996005438),(996,972890232944377992),(997,1153060609002676412),(998,7969952819276588228755),(999,4161183773),(1000,69825498669118),(1001,1139532766213980314),(1002,382843355748802580),(1003,5192928283521803164900275335512086),(1004,1040445326731427912),(1006,3557007380),(1007,4026966036),(1008,563012082607030325),(1009,434205),(1010,1139533859148005463),(1011,972891882211803145),(1012,8523235366),(1013,69827377725493),(1014,140202699579596),(1015,1031448573777617060),(1016,508960090515644448),(1017,68725651447861),(1018,7423673912400549873440004898406470),(1019,33854018585810625662386222),(1020,1121528813870391512),(1021,8523595814),(1022,9076811516241478590614),(1023,4161183782),(1024,1153061709319946462),(1026,468425493705203782),(1027,9298240002969432588484),(1028,139100905971886),(1029,130300517498940),(1030,30226466255621554296102916),(1031,9445872495206566756540),(1032,454914145604223049),(1033,1139536614974398665),(1034,8523218976),(1035,1139536614974398628),(1036,8523259942),(1037,9335160511064274591891),(1039,140754200223957),(1042,3984965149814021595204),(1043,8449626689443103211605),(1044,69827377856604),(1045,9335160511064878801074),(1046,1108009767241474203),(1047,11208220722),(1048,11208220725),(1049,140204578291884),(1050,454914145604149268),(1051,1153054011731607725),(1052,8389042196),(1053,8389304373),(1054,68723033899040),(1055,508960090381426720),(1056,1148550411634614494),(1057,1153054011731583152),(1058,508963937866588197),(1059,125357748330601),(1060,68723637919776),(1061,1031448573240713380),(1062,8855464086055177527368),(1063,6308945990),(1064,69825498636358),(1065,68727664943149),(1066,69827377897532),(1067,118761551708181),(1068,10133700616),(1069,5839142982),(1070,139103590695085),(1071,60755828229068605277044768),(1072,5839167558),(1073,136903627808916),(1074,9076816018191838306482),(1075,69825297104947),(1076,10133700628),(1077,563017029805252677),(1078,81919790981188),(1079,127006076666023),(1080,5704687652),(1081,68726724927508),(1082,68725986992181),(1083,454914145604149301),(1084,68726725247027),(1085,554002134774620228),(1086,103915996954781),(1087,562996686692261908),(1088,563003285440069692),(1089,62128917282889),(1090,436895898602676297),(1091,6510272532),(1092,42208039780443430966429943704715862214),(1093,1157562001888608368),(1094,5838544903),(1095,436900846605959197),(1096,8389001245),(1097,4899209223),(1098,1564845),(1099,633902378470275652120437309614),(1100,8523726870),(1101,5704687645),(1102,3837386691974577856580),(1103,8707894651365021622478),(1104,47834460635158),(1105,29139205685253),(1106,1108016365720846423),(1107,122602056712224),(1108,563000534983155732),(1109,4649007398023202455628),(1110,125352715100269),(1111,1035953272043544681),(1112,495453140528291910),(1113,563012079385313297),(1114,314470321470442572765213671500),(1115,1144030862040858677),(1116,68727664902197),(1117,74357129229057803179671686),(1118,1040455773166575782),(1119,1121523316177813670),(1120,8523409190731657134287),(1121,9076811514592278274246),(1122,29140078297108),(1123,76775866424604137023193254),(1124,38387490413869084560539692),(1125,57181517570055),(1126,4685981958661636407358),(1127,9445746396066469306528),(1128,563017031214735420),(1129,1108012517093523543),(1131,896273507364388902),(1132,76473745654667421163258044),(1133,633901773527669420900828717256),(1135,1148544913942061202),(1136,1139547610023633044),(1137,8302021240249378193558),(1138,9408852906269715513494),(1139,127008962699399),(1140,563009332753956893),(1141,8523368653936024158343),(1142,544992186539229222),(1143,1080989268317249641),(1144,222656809050118),(1145,77380661402831873436532908),(1146,1135033560404377661),(1147,1135017067729715261),(1148,9445881518899099295766),(1149,309519165997544756919897989124),(1150,42207857236280210516596729288619786372),(1151,9445818456959444779215),(1152,1148550411231887567),(1153,122601385541654),(1154,9261305965378909757502),(1155,37783101295547713162223652),(1156,3136320334185749331972),(1157,53332018757661),(1158,4169432588350818648072),(1159,76775866424604137023455430),(1160,26642407428),(1161,1837530776884428881),(1162,68727060471825),(1163,222108932603936),(1164,34088216174613),(1165,5838979091),(1166,507923),(1167,53332421550148),(1168,572010485097603104),(1169,18777455066106893564096591616832602149),(1170,1121513419298119876),(1171,74357239914028594649227399),(1172,127002116546622),(1173,9408812373322977894601),(1174,222653050953734),(1175,572019281996062790),(1176,8523227183),(1177,9076811514592278274183),(1178,508960090381459488),(1179,391859351230611484),(1180,4612231016111485501508),(1181,563003285440167968),(1182,76170739305852197136924732),(1183,118211795820692),(1184,68726054076475),(1185,8389361723),(1186,9408965508355497582782),(1187,968391031363379357),(1188,69827176046639),(1189,1040453574143418569),(1190,508960090247249949),(1191,1148557009375387855),(1192,1139542110049312935),(1193,37480131907821365579317276),(1194,68725651120160),(1195,563007134804615245),(1196,544994935452770340),(1197,459420494144831507),(1198,3837386693624919089225),(1199,3837386691975785865248),(1200,486445941273698372),(1201,468429892825489444),(1202,9372080965826292457557),(1203,127008962683013),(1204,8523595835),(1205,3837377684776262672452),(1206,1071983720276877513),(1207,34154847835931212771418118),(1208,12684083232),(1209,572024229395554336),(1210,69827377455136),(1211,4612172464368527114300),(1212,631425591586668718407550746814),(1213,1040449725718405270),(1214,968391031027835037),(1215,972895727079120967),(1216,468429892288651341),(1217,572024229395554366),(1218,69826370846779),(1219,9408979023553701355727),(1220,68725181653069),(1221,33854018585804027250196524),(1222,16174760113),(1223,69822209974304),(1224,8389091360),(1225,9408947493957323702462),(1226,9076798001594171441302),(1227,50583642480708),(1228,76473413554713552789799069),(1229,563003285104599072),(1230,131406270963909),(1231,8523368657784785150088),(1232,140204713124028),(1233,53332488609824),(1234,307043285439372167850207289372),(1235,68727664812061),(1236,1824027674583752780),(1237,1783495277937418316),(1238,1148554810352132309),(1239,563003286044188704),(1240,563003284902903825),(1241,68725987065885),(1242,563003284903239712),(1243,37783101295547713162223684),(1244,117110136283164),(1245,981902929958609095),(1246,1148538315932745878),(1247,1085493419445952708),(1248,68727060406304),(1249,68916741666347340694356100),(1250,972891882211819653),(1251,68916741666351189388239046),(1253,633902378211994207992644591822),(1254,65289669010057028514799751),(1255,572025879736934462),(1256,1153061709319905485),(1257,140204444623064),(1258,1144046262788169902),(1259,15053002578593220976646),(1260,3837359659931050475552),(1261,3154378774),(1262,131956831363177),(1263,468430992873742368),(1264,4612154448320548937801),(1265,1067478469435760772),(1266,807168341448901064183173947460),(1267,8389042212),(1268,277331515718200808123054522372),(1270,68726255427661),(1271,68725651497020),(1272,8486295003109329535110),(1273,6912622639),(1274,314467298934528102058531487764),(1275,31131979902594524645572612),(1276,436896997912944662),(1277,9408924974859943542960),(1278,1148538315999994054),(1279,88255422209552704338296836),(1280,55531511914501),(1281,53332622876701),(1282,8523317280),(1283,572025879736934494),(1284,4169432591651232735311),(1285,1153060609606951141),(1286,4612194982366664106037),(1287,4464566976134219612168),(1288,1067410293070250052),(1289,4990042280206309504225034221305990),(1290,508963389319012425),(1291,222105442828317),(1292,1085493419445756077),(1293,129757876101284),(1294,129757876101316),(1295,9076770979996407218326),(1296,1121527164602982497),(1297,6308978775),(1298,572019281391935567),(1299,125908511531209),(1300,1148557009912316094),(1301,3837377684775725768740),(1302,1031443076219551945),(1303,1031448024021876937),(1304,508966138433806372),(1305,563003285842878496),(1306,52232909922324),(1307,9224480049372071608498),(1308,118761551708293),(1309,53332488618013),(1310,563012082338537545),(1311,8523368653386268418184),(1312,76774168810674118380470304),(1313,6509740052),(1314,9445818456959444771017),(1315,972894630990553221),(1316,6308946005),(1317,9335137992517186986129),(1318,9076883578784056991945),(1319,1148544913740783817),(1320,9445881521099398504670),(1321,53881573187643),(1322,1071983720075550921),(1323,9445881516150522241214),(1324,8523368657784918950023),(1326,8523368657784315347080),(1327,8523413694331284504783),(1328,1040457422299799716),(1329,1062975420436652196),(1330,572019282331631663),(1331,123709488275589),(1332,136903627808901),(1333,136904097587413),(1334,1769948192554000430),(1335,68723033915428),(1336,9187518998432538239112),(1337,631423777164660360175984369734),(1338,140204444491992),(1339,1080994217999245484),(1340,34088954470432),(1341,7315234848),(1342,136905372737751),(1343,1139543212245663908),(1345,9076770979996205637767),(1346,69827377897575),(1347,15052980062794308763721),(1348,9335137999112780685444),(1349,9076811514592278274198),(1350,81917643235378),(1351,118211795853513),(1352,8892303534860459868296),(1353,9187564039927511056591),(1354,4161241117),(1355,1139547611097391305),(1356,69827377233949),(1357,37782363340203724858834988),(1358,127008962543780),(1359,1139534415481462938),(1360,563003285440143392),(1361,1148541614736162970),(1362,4169369527510876028957),(1363,8523235350),(1364,8523259926),(1365,8523538485),(1366,1135039063399170237),(1367,9076798003793396162695),(1368,14966513791),(1369,74356907868128918664896622),(1370,9408979020804116619421),(1372,8322211925),(1373,9445881440825787473993),(1374,224853684822022),(1375,53330475188253),(1376,9445881516149381390512),(1377,4990042282019735149658621567631494),(1378,9076798003793396162710),(1379,140204713058533),(1381,30829859168687704510611460),(1382,139653010940109),(1383,51682885287958),(1384,8523620374),(1385,9445746394417134280849),(1386,1148550411634393254),(1387,4685878361574743728172),(1388,1153058410315129045),(1389,1080990362527146057),(1390,1148557009711145182),(1391,131957436235919),(1393,8389115933),(1394,1819516374951919645),(1395,1946337300),(1396,563012082741321796),(1397,1148554810352132297),(1398,139105000063037),(1399,4686036001855420047430),(1400,69823915677937673894011027),(1402,572025879535558743),(1403,563003285574426644),(1404,75264155684703896891342982),(1405,1031441426750709908),(1406,81917173448740),(1407,8744729581171271827592),(1408,131957302001805),(1409,508960089911697440),(1410,1153045214162182304),(1411,5172623584951930333818784113606856),(1412,9445818456958840676512),(1413,2250741493062791380996),(1414,1139543211977056432),(1415,9224493560170953719986),(1416,1031448573777617029),(1417,1837521980522930254),(1418,5839044627),(1419,56630687899667),(1420,277313379838514083846355468292),(1422,3557138452),(1423,9445818456959444754633),(1424,54432000286740),(1425,120411020501188),(1426,4649011904371877331020),(1427,414377900130246676),(1429,972894631593508886),(1430,5838782483),(1431,563017029335531597),(1432,9224480046622017224859),(1433,2535581007851702181247616450461702),(1434,9445818456959444689056),(1435,123709488275652),(1436,6510051376),(1438,999917878961578119),(1439,1031444175731146949),(1440,69826370846742),(1442,382851053470777349),(1443,38386900045993434027507756),(1444,4464566973385440542788),(1445,46733271195701),(1446,124808865546388),(1447,309514329740787404001386004512),(1448,1139547611097399511),(1449,1148557009711014110),(1450,7969952817077363474565),(1451,3763342978061292322820),(1452,436900847076106313),(1453,64685390401004481809137736),(1454,3394583758416938303494),(1455,572019280922140734),(1456,4169459613798484222000),(1457,8523620412),(1458,140204713058509),(1459,6510067772),(1460,4686022496006420889679),(1461,103915929854108),(1462,117108525670534),(1463,1108012517094514823),(1464,1783478785128718412),(1465,13503521126143398363185),(1466,1315106072478261252),(1467,37783101318059662709833774),(1468,572018181947047958),(1469,3837287601237500936200),(1470,9445881521099398504638),(1471,279256715290214422),(1472,6308945958),(1473,28715308994614063085436932),(1474,139103724937389),(1476,47833453936662),(1477,5839044670),(1478,31133160620332525237452844),(1479,46733808074805),(1480,1315079681447600149),(1481,468429893160902701),(1482,6510067760),(1483,224854221955118),(1484,161082346160172),(1485,68726725238869),(1486,314470623997072393851627773996),(1487,1035941177416278183),(1488,34156250045217882449068076),(1489,69827377856572),(1490,1148554809681158351),(1491,9408852906269715513478),(1492,572019281996030039),(1493,34156176249234388490338350),(1494,3556843525),(1495,454910297112125493),(1496,3557031941),(1497,37782326469235226186317856),(1498,255033179472752825838554226692),(1499,261234070107906052),(1500,2147647507),(1501,572024229798355023),(1502,454910296508039221),(1503,68725584339012),(1504,563005484866117705),(1505,8523726907),(1506,1842033274382549031),(1507,68726725271643),(1508,15053106176229332729888),(1510,27203708975711765798461486),(1511,68727060545581),(1512,4169459613797343174701),(1513,508967238012370989),(1514,1148554810352263384),(1515,68725986803765),(1516,436895898468458528),(1518,3763397025106856566790),(1519,307043285734533586578026397724),(1520,4612235519711716900941),(1521,2031669),(1522,468426593351049284),(1523,887266307572621385),(1524,563017029469773901),(1525,572019281995743291),(1526,8523409194030192042134),(1527,1013427028241260745),(1528,554003234286264358),(1529,240189082819664412155060797484),(1530,1121527164602958022),(1531,1121520016569286852),(1532,1139548710609150124),(1533,508963938873499696),(1534,9298194951023394496617),(1535,1040457421494042758),(1536,52232909922372),(1537,9298194966416557285481),(1538,572025877991931983),(1539,68725584339004),(1543,8523825262),(1545,222854899770652609344622968838),(1551,55528894341140),(1552,1008892084881104917),(1553,13429788191944442880044),(1559,1148550411634647206),(1560,1139547611097522392),(1561,9076883578784056729766),(1562,4649011904371877314631),(1563,27112497196),(1564,1148541615004565708),(1567,132506520928429),(1569,9445881522747390468275),(1570,68726725247029),(1571,1153060608197116061),(1572,67623992074276),(1574,224857711657009),(1575,508963939410526255),(1577,860291444757594268),(1578,1085494517682479270),(1579,50583374045252),(1580,623994323798635252136325742724),(1581,4899127313),(1585,9076883578784056819884),(1587,37783101295547712356819004),(1588,40133650972679),(1589,1031448572972146821),(1591,127006881923183),(1593,3136216737647807332357),(1594,135805055565988),(1595,252566065287064973457032888324),(1596,123153691615285),(1597,11207589910),(1598,102266461061265),(1599,7583793169),(1600,9445818456959042035872),(1603,12483698833),(1604,1139543212245655716),(1606,141304224751712),(1607,69826572509278),(1608,8855464099249048592480),(1613,1153060609002422429),(1614,123155772080161),(1615,1153060609606852813),(1617,38387564205351728073662512),(1619,15033098260)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715732,get4 s2715732 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715732 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15340d981cf00e9 0x19ca03ac361067e 0x3c2d881d301ae 0x4d40a381490476) (w 0x6ce01b8003115e 0xa4c3b081a91545 0x174c2b081b30912 0x19ec03a83070b3a)) (q (w 0x1d8c0b184e10592 0x22bc2f483af0bb2 0xe5c07784c31082 0x1b0a03ac0370006) (w 0x1b7a0b1c6b90972 0x58c1be80d701ce 0x9408c40e7806e 0x2a8c2b680290912))) (q (q (w 0x2a8a012c20d0426 0x8ec0f880290ada 0xc1c457802501ce 0x84c26188410a2e) (w 0x14640bd8211041a 0xc1cb80ef00ea 0x34408c4025806e 0x3407382eb00da)) (q (w 0x51c0a481b30476 0x22bc109820d004a 0x145c28c883302f6 0x3bc261884100ea) (w 0x9601b8003072e 0xebc2c083e708b5 0x14f4001839700db 0x22bc0a48293090a)))) (q (q (q (w 0x23cc2b0884100ea 0x130c1cb80ef004a 0x3462f480370006 0x8c29f800913e1) (w 0x34463a84870526 0x17a401288f30ac2 0x3bc2618841115e 0x14640018037072e)) (q (w 0xdb4036402580ea 0xe5c26180250bd2 0x13043a040258006 0x94083406d8e02) (w 0xda012c0370006 0x211c01b4075820e 0x36c45040d18006 0x36e00186cf0542))) (q (q (w 0x30145f4864910b5 0xdf4381842f0b16 0x123401280750a56 0xc06d80d108e2) (w 0x2d40538104804b 0x216c08f829b059e 0x36c01b837d004a 0x12e436c80d70dbe)) (q (w 0xe00186cf006e 0x962c683ef0b59 0x1c2203ac43f16a5 0x36413d40d181ae) (w 0x2f6206dc0f301e2 0x9ec5dc40e78696 0x36c02a80510c12 0x4160be847c81df))))) (q (q (q (q (w 0x94440a81c10f81 0x15fc23687948233 0x15f421f8048828f 0x6ce2f785be8353) (w 0x1c2a11dc49118ed 0x1e3214dc0d7015a 0xcf431742c9946a 0x2dc3c742cf81e6)) (q (w 0x11f60b482f4885f 0x28ba094c1290f65 0x89c5cc44858716 0x66c442895a8987) (w 0x2cb448d88a10922 0x37e01b837d01be 0x1eb20ffc1ff0d99 0xe841ce837f0702))) (q (q (w 0x12464968bb8873b 0x14c0e286591299 0x181c496863701e6 0x1f444988a170c0a) (w 0x8b406c80d5102a 0x4b45b18ad10442 0x2ec4585422d84a2 0x1ae44bd86ba89c3)) (q (w 0x24143ec83068a7b 0x115440285bb0b32 0x2dcc29589130bee 0x193434783090562) (w 0x188c31386290c62 0x2f0c4c1815102ae 0x1b7c11b8207040a 0x8742e085810896)))) (q (q (q (w 0x13840bf87d10ed2 0x20544988ad101b2 0x4b45b18251123a 0x16a2270c48d045a) (w 0x2e743db8b77081e 0x162c3d082231306 0x1f44498848d09c2 0x4b440a817f04a2)) (q (w 0xbd2270c6d916c6 0x12c44b042b7856e 0x189e13d89d68a7f 0x278420a85571021) (w 0xbfc489899a8c53 0x19265e48429084a 0xc7e0c7831f09e9 0x1a3a0d1c42b0345))) (q (q (w 0x2dec16f464d978a 0x1a1c3448631067a 0xb1c461450d8a1a 0x19862f48b1e8cb7) (w 0x244a339c12d1275 0x18ca33cc4c70932 0xc64245467d91e2 0xa1c3e482ed02da)) (q (w 0xbb600580e282db 0xc1a18cc7ed0be9 0xe54598468793fa 0x1a3e1a18452872b) (w 0x135c5cd46a98852 0x2e8a356c68505fe 0x104c51d46b194f6 0xf3425085dc8de3)))))) (q (q (q (q (q (w 0x1bce5d984548943 0x16a2384c4130462 0x1d86207844f061e 0xa023b1c24f0c09) (w 0x2dda3b3ca350036 0x49c384478f884e 0x1be0c7806e8e13 0xb820c7cbc10d59)) (q (w 0x364634479580aa 0x1eb618289ca8f3f 0x2e02202c1db0809 0x125a3d9c0dd16f2) (w 0xc4443547c98656 0x1f6606a89f68623 0x1f6e4998927060d 0x233a401c46d1431))) (q (q (w 0x954105481d879e 0x116a2c9c59303b2 0x2b406848218bde 0x1d4c5128ad681a3) (w 0x208e24a88508ea7 0x1df23d6c4430f59 0x1dbc35e477d8192 0x54c49881a490d7)) (q (w 0x67612b819d0a0e 0x167422180fb0f75 0xc4e18989e8834b 0x22162be84431589) (w 0x5c18580d91705 0x1154079838106fe 0x17f4485888f01da 0xe06091840d0162)))) (q (q (q (w 0x1bba2fec32708a9 0x10f419f46ef9346 0xc389433f8566 0xc35d488f8e42) (w 0x10e452248cf8d7a 0x23761ed81a091ab 0xc3c1ac865d09ad 0xd664dd83cc861f)) (q (w 0x1c6232ec0b70e15 0x1f9438a429b8536 0x34606887168fcb 0x24165c28bf91415) (w 0xc1a485c21f1695 0xf6452e45a18b42 0x111c2f68714924f 0x24ee06b8714888f))) (q (q (w 0x3a453c8a714d5 0x256e523894d8e92 0x18d24cdc36f08c9 0xae444449a3845e) (w 0x15b43cb49c987b2 0x275e2058c569397 0x57417a8541094d 0x20ec36f49e180ba)) (q (w 0x1eda4f8c0d713d7 0x2bdc36f49899312 0x17b427649f781ae 0x28960ad8c329433) (w 0x3160ef80c503e1 0xe92212c4250a29 0x129a28ac38907a6 0xc40784a2f98f6))))) (q (q (q (q (w 0xa2c12781fb16ae 0x2940e9812d01ba 0x374521848d0166 0xbd2145c1ff0063) (w 0x267617984a7133a 0x256c15e805d02ba 0x1d24064800e9477 0x13dc55940c990c6)) (q (w 0x20c641888be94b7 0x110c41582111451 0x166c0f08b0e8423 0xf6452d84a69453) (w 0x1c1a52dc5770572 0x236c232493b9276 0x29761c583a691b7 0x23aa425c84b1539))) (q (q (w 0x177c40048eb807e 0x2a761b582f69503 0x1b4a55bc3671389 0xfc1794ac981ba) (w 0x11c4ce403f857a 0x174456642f3807a 0x14542568295133b 0x15dc1c487591506)) (q (w 0x48454c44ad8012 0x2b4611886bc9533 0x212a4cdc1311335 0x39c17f484b88da) (w 0x162c4d34ad781de 0x26824d3c71f0d7a 0x2b860e98755043a 0x2f743f44af383fe)))) (q (q (q (w 0x2c2e1ec86ce95ef 0x2c2c58dc2010da5 0x2052585c1ff03ca 0x247406c8b57032a) (w 0x4b41288aa90fd2 0x2dc0e9848d02d6 0x7fc0f282010e2e 0x6540cf8b6082d7)) (q (w 0x2ca610f8bdd163f 0x2c6e0ff81e51635 0xbbe23682ef1439 0x59619c8165117d) (w 0x2cc61c58599146d 0x2cc444f84e9060d 0xe34514489f83c6 0x13ac43788be9663))) (q (q (w 0xc0c3e982ef077e 0x2c6c1e98b0b0596 0x7fc0f2809b0ae2 0x13a42c285b68137) (w 0x26e2b5809b060e 0xef45878589181d 0x13a43c286e1121e 0x15dc04d882b060e)) (q (w 0x2c6c2368a2109ee 0xbbe2f589048137 0xf5c177809b0da9 0xefc1fd409b9636) (w 0xe3c108882d121e 0x26c2cd846d0aee 0x28a2108cb1b05de 0x212c0a4800f0722))))))) (q (q (q (q (q (q (w 0x26c4738211060e 0x20c4370409b9636 0x2c6c1e983d707c6 0x26e04d8ba503fe) (w 0x98c311821f14d9 0x2c7c55480d902ae 0xf4c36842119032 0x13945fc42ef9636)) (q (w 0x7ac10e85bb0b7e 0x17ac17780b703a6 0xcf445143bd83fe 0x228a1dfc0d90c02) (w 0x14242e543e380aa 0xefc4d586550c5e 0xefe06a8251025a 0x89c1df8409164d))) (q (q (w 0x7ac3a587d1043e 0x2dc0e9812d04a2 0x7fc58582ef077f 0x35406c877489d3) (w 0x2f7c1d045098e96 0x1f8c05b84bd04e6 0x166e4888aa88b0b 0x18bc28085850b95)) (q (w 0x1424128821f04be 0x2dc0f6813b026e 0x4ec2cd8bbd03a6 0x13a4391872703da) (w 0x74c17780b7077a 0xf5c58585a303fe 0x1b8204dc09b1636 0xf4c368809b15e6)))) (q (q (q (w 0xb0c637409b9636 0x108c00785cb1506 0x15dc1c48a6b1472 0x1b8209bc6e10136) (w 0x7fc0e985df0fd2 0xef604d84ec85df 0x2ca40f542ef85de 0x1c6c37b8b1d097a)) (q (w 0xeb428a80a109d3 0x79410081d3091a 0x14260ff809b1862 0x28427482c30959) (w 0xecc2de8569074e 0xb4284829513c6 0x8040e9848d001e 0x112c0ff8c3103ca))) (q (q (w 0xbbc1de809b0e92 0xe2457c402d88e2 0x26c0048a390ada 0xa5610e8a048013) (w 0x177c3708009005a 0x261778151077a 0x129c4ea81ab029d 0x3c02e82bd05ea)) (q (w 0xbbc0a88009148e 0x1d2461881ff03ca 0x11c41de85df0136 0x1af2004c6d1025a) (w 0x12f4108402d8fc6 0x2ac44a5414f84a2 0x1b140a786b90a7a 0xb4096848d0fc6))))) (q (q (q (q (w 0x241de85df0dc2 0x794100809b1862 0x1f8c35d402d83fe 0x7fc004802d029f) (w 0x26c50c87068013 0x1d2409b402d8012 0x1b8412887e30d7e 0xef42f685df088e)) (q (w 0x7fc0f28009005a 0x2bc459f40098136 0x259c016c515001e 0xe242368a5f11ce) (w 0xef42f684470e46 0x4de04d81ff03ca 0x2962108c7e303fd 0x218c06480a110d2))) (q (q (w 0xe2404d82110d82 0x7fc0f282010e2e 0xc1a100c137025a 0xa2440981651646) (w 0x59604d846d14c2 0xb140bc800d113d 0xb16236890f0a52 0x5ec0ae8b31001d)) (q (w 0x15dc1628521118e 0x26c61881ff03ca 0x5944b38b8508da 0x297c473802c82cb) (w 0x28844b381650712 0xef42ef820108da 0x24368809b026e 0x2f740c988c68013)))) (q (q (q (w 0x3643ff848d02a2 0x2c743aa874b043e 0x1e44370812d04a2 0x30c40e9857708da) (w 0x240ff80b70136 0xb40b58008805b 0x4de0048af30dc2 0x26c61889cb1391)) (q (w 0x34c09b802d072e 0x4b41de85df0e96 0xefc367800903fe 0x7fc1de85df0dc2) (w 0x32341de40098012 0x1a1c4ea40098012 0x56c17a8541066a 0x25b40a3816d05ce))) (q (q (w 0xfea016c4ed0572 0xc1c1448393072a 0xb40048577100e 0x127c2e885cd149e) (w 0x79427688df08da 0x2bfc50e409b83fe 0x17d4173809b050e 0x287204dc4ed0012)) (q (w 0x4de17384ed0a86 0x59617185410ee1 0x3c63181e10b41 0x30fc09b816511d6) (w 0x26c20b8a4d051a 0x26e2bb846d09da 0x1afa09bc887134d 0x30c09b86df1532)))))) (q (q (q (q (q (w 0x2415c83a70142 0x5965ea86e10726 0x12a40b4854105e9 0x15dc276816517ea) (w 0x173c04a8a5c82cb 0x5b6435871e82d7 0x1b7c0f0c76f0d7d 0x127a100c16d0516)) (q (w 0xe4c00485f502d6 0xa360618a5c82d7 0x26c14b816502d5 0x2e183800b09da) (w 0x1c520b2c3931249 0x1c120b5c70713e2 0x1b7c01882c590ea 0x249a171c00903fe))) (q (q (w 0x5aa173c8bd02d2 0x7fc17382e385c6 0x2e183800b02ca 0x27f20b2c2e303fd) (w 0x271a173c1650572 0xb8a177cbf50a82 0xb9c2fa82ef0572 0x13b404d8009060e)) (q (w 0x74c10042e383fe 0xe2c3be800903fe 0xae415e800f060e 0x3a100c2e30016) (w 0x12a40ae816916aa 0x15dc00582e30402 0x293452785f48017 0x242bb84ed0016)))) (q (q (q (w 0x80616287148017 0x1b44227840b0dbd 0x271c21183410daa 0x15dc0b282b90786) (w 0x2c2b6809b0012 0x74c19d8a2e8137 0xf0c3cb80d303fe 0x296a162c5770572)) (q (w 0x28e4048800f1506 0xc1c4fe86e110c6 0x15dc15c8797058a 0x2bf41d342e38ada) (w 0xde403d816f026a 0x57402e82f5009a 0xaf42b681d317aa 0x13600581ff0136))) (q (q (w 0x13415e89e10be9 0x782026c4ed0012 0x13203dc16d0516 0x2c04d82e301ca) (w 0x7fc0e9807a809b 0x28e4007828d0012 0xb8c2b68307009a 0x992026c00b0136)) (q (w 0xc4352812d0456 0x2454353407b83fe 0xccc2ee824900f6 0x129c0b482f5147e) (w 0x240ff85f50a3a 0xb8c27685770ace 0x2c04d804d056a 0xd7423e407b8a56))))) (q (q (q (q (w 0x1c6a072c2b518aa 0xb8c07287270516 0x1ec026800b0136 0x1b7a005c0090dbe) (w 0x5a4538404d8012 0xa1428a407b917a 0x4dc2e786e08137 0xe9c05080c3012a)) (q (w 0x24030800f071a 0xa1401f821509da 0x15dc005807b02ca 0x1c6c09688b2807f) (w 0xda41b580310d4a 0x594142803f05ee 0x13400581ff00f6 0xfe14289248063))) (q (q (w 0x174422440618016 0x29c41e18169094e 0x15b403081650572 0x2c18183010aee) (w 0x2a72018c03109da 0x31fc393406180c6 0x8ac55486e117aa 0xa1403086a703fe)) (q (w 0x13400581ff02d6 0x1ec018871501ba 0x267425340318016 0xae453883c302d2) (w 0x15dc276856d0016 0xfc0b240618062 0x2c018856d00c2 0x7fc4f886d08017)))) (q (q (q (w 0xc43ab87048063 0x2436f81ff0456 0x129c47e85288063 0x57402e8305090a) (w 0x291c4ad8a3b057a 0xfc55586bc807f 0x1b843f187f903ca 0xc40ff800b14ea)) (q (w 0xe2416283068063 0xfe00583f90136 0x1b840b4856d14b5 0x270c3fc8a751112) (w 0xfe455b802d007e 0x2e01882b90016 0x7e2016c78b076d 0xee41db832b0336))) (q (q (w 0x7fc16581d3091a 0xf84100403181ba 0x2c36f83d907be 0x7ea01fc1ff0012) (w 0x74c01f80dd0062 0xa2c383403183fe 0xf84018803f06fa 0x7fa005c00b07be)) (q (w 0x1b6a018c04d10ea 0x229a01fc3d317aa 0xfc3678353025a 0x2f5c00582510dc2) (w 0x7fc02680310da2 0x212408e845e8063 0x108c3d1403f84a2 0x7fc2f8858b007e)))))))) (q (q (q (q (q (q (q (w 0x24f4386403f87ae 0x1b7c01f822b1076 0x1b8201fc1ff0012 0xf5c01f804d94ea) (w 0x218c0508838807f 0x1b7c0ff803f00c3 0x54456a403f8012 0x2c5de86f880f7)) (q (w 0x1b7c0ff822b0e46 0x2a341d340958012 0x25438383d30712 0x1b7c0e9803f0456) (w 0x3a01fc1ff0012 0xf4c534874911ce 0x1b7c35f883b0e0e 0x25601f81ff0012))) (q (q (w 0x57c35a89671299 0x29ba04dc3d708da 0x74c62c884b026a 0x1fe4005800903fe) (w 0x121a005c3d708da 0x26c00581491016 0x162c23681ff0456 0xfc04a85c30dc2)) (q (w 0x84400480310dbe 0x8ac502400b8da6 0xfe145800a8063 0x15dc2f38ad90da1) (w 0x2aac3ab86e10daa 0x2c0ff803f0456 0x117c5828c388017 0x2c36f403f9336)))) (q (q (q (w 0xc345d040098012 0x1b7a005c5370a76 0x4843bd40958fd6 0xc1c1b382b68137) (w 0x4de00486d881cb 0x230a0a4c24b0ec5 0x24c1d3415f8af2 0x28b434841658b32)) (q (w 0x16a423b82a682d3 0x7ea0b5c37d17d2 0x6c0b585550476 0x275c4fb80df1142) (w 0x18ca06fc40b006e 0x55433e416b925a 0x11d42da416d82a6 0x78605b85590aae))) (q (q (w 0x1b32100c6b10499 0x32c36642118f62 0x85621e8a928197 0x22a211dc36d1041) (w 0x110c583424d8456 0x77c3664265860a 0xa2e09680f283bf 0x99a146c3ff08a1)) (q (w 0x12e41d542a79946 0x5f462442b5853e 0x89c53d82691172 0x8fe11f86cc82fb) (w 0x78a0a0c1410d99 0x7c436641e383ca 0x33e0f280ce83e3 0x1b32063c0c70d99))))) (q (q (q (q (w 0x7743664145828a 0x8e611c86cc83bb 0x1b32121c2430d99 0x21f436642b78f86) (w 0xb1640486cc857b 0x1b32171c97d0d99 0x1dfc36642e78956 0xbde4a886cc85df)) (q (w 0x1b32186c9470d99 0x2ad4366433b9372 0xb9617286cc86f3 0x1b32015c02b0d99) (w 0x7945b540cd819a 0xb360f282cc8727 0x1b321cacc430d99 0x79430543ab8aca))) (q (q (w 0xefe0f28776877b 0x314a1f0cc6b0d99 0x794349441783ca 0xea61d486cc888f) (w 0x1b320a6c14d0d99 0x304366414b8296 0x7960f284808183 0x1b32062c0c50d99)) (q (w 0x285c54a44499006 0x48412888151262 0x1d34197878c889f 0x7ba22fc58b0b8e) (w 0x122a23ac0bd18e6 0xc5e26f854f062e 0x193c6478b031351 0x25245e6447d8eaa)))) (q (q (q (w 0x2da429b8bc70406 0x2f843cc87a11746 0x2b411e42038b16 0x120637586d0847b) (w 0x39203ac57d00e9 0x42421f8ba7167a 0xf5430783390602 0x15ca180c6410bc6)) (q (w 0x7c2242c59f03ba 0x1dca11cc1dd0472 0x265224fc3cf0712 0x88c4d144a78afa) (w 0xe241e8892a8957 0x13a6523876c895b 0x2262276c3f90db1 0x3c021833f09ee))) (q (q (w 0x34c01083a70122 0xd6c46082b30e7a 0xe241ea84ad0796 0x8427683068043) (w 0x287a010c38917de 0xe245f742b3939a 0xf2c049830686b7 0xf542af8a39088e)) (q (w 0x1a52049c35b0712 0x13b61ea82bb167a 0x38c54589bb0791 0xc1a284c3d50fb6) (w 0xaec1ea83cb11c6 0x16f42f986e88a3b 0x3fc0bb820f14ee 0x6ac338813281ff)))))) (q (q (q (q (q (w 0x40419f852502ea 0x3fc1fd830706ce 0xf0401e804309da 0x28e41d2800f0a3a) (w 0x14242af85790afa 0x1234513838907aa 0x2b12010c35b0042 0xf2c18384390126)) (q (w 0xf5400682e70122 0x2f8a006c02106b6 0x142400682110af2 0xd6c1c4800d0186) (w 0x361c483d5074e 0x19fc303824709ad 0x23243028633178e 0x12540aa81d915de))) (q (q (w 0x1e8428381fd03f2 0x8625c874d123a 0x1e843a684071169 0x106c3bc40438ef2) (w 0x412021c2310086 0x110c2e940918302 0x2cda049c57d0b3a 0x340d98a671512)) (q (w 0x3fe291896c8187 0xf32080c8cf0d8d 0x26fa082c3c908ae 0xc5426b4133850e) (w 0x55611585ad1172 0x2e6a0c0c3f30915 0x1d6a0d5c2fb13d2 0x1a0444041498292)))) (q (q (q (w 0x83e205824d0456 0x33a143c909175d 0xeb42b6838d004e 0xc1a013c289074a) (w 0x4cc02ec05d1522 0x1d242b6838b001e 0x9c14483a50f02 0x3c1ae83b0804f)) (q (w 0x3a173c38d060e 0xbee14480270752 0x17602e83690dc9 0xbbe1f0856d05dd) (w 0xbbc144805d05f5 0xe2c5164027804e 0x28457d4027804e 0x9c1ed86d480bb))) (q (q (w 0x17602e87aa85df 0x290a17dc5611325 0xbbc5648b4d0142 0x9e144802707a2) (w 0x172173c38b05cd 0x1fbc1f982e7026a 0x9e01381331622 0x13ec15288b10769)) (q (w 0x10ac3cd405d8852 0x80610082628267 0x1fda173c5e914ad 0xcc30442ef9446) (w 0xd6e213828c867f 0x115438483271365 0xd7620985ad0b1a 0x5c21b3c1b90101))))) (q (q (q (q (w 0x15d454041718ca6 0x7a40c2853686d3 0x7520f4c2270382 0x61c13041d5843e) (w 0x27ba1c5c1c10a6e 0x3ca1d4c7b71536 0xd1429a43b1867a 0x4841c1844e876b)) (q (w 0x57c49982c68783 0x98a0afc57907ae 0x191c15643c994f2 0x26142e3862b0aa2) (w 0xc9c5e88bfa855b 0xf862f78a448797 0x57e004830502bd 0x2afa1fdc5070f41))) (q (q (w 0xc2c017440784a2 0x21b40f8430b8742 0x10fc2f4845a8837 0x113e05081f0884f) (w 0x2d6222bc3531349 0x28442de445b97ca 0x60a26bc5890aa2 0x79c3c94183830e)) (q (w 0x541588a0e830f 0x188432389ff0002 0x28ac1bf82ff0c62 0xc9450741e78aae) (w 0x169c1d042b185c2 0x1d3c21480de864b 0xa1a06fcab901ba 0x78409d818712d6)))) (q (q (q (w 0x24741e0413b84e6 0x61e12881211126 0x147a0f0c0d50705 0x1b7416583dd0bda) (w 0x227409d42878902 0xd41398bbd10e2 0x120201ac1d308d2 0x4ee14386d3015a)) (q (w 0x203c2dd86830489 0x225c1c985ba848b 0x16c00742878b2e 0x2fc43af405f80be) (w 0x11b461f439389f2 0x13b61ea827e8783 0xcfa283c43f1081 0x4e17082db0026))) (q (q (w 0x160a19fc4070e25 0x159c2dc44078572 0x142626e85eb090e 0x11f228dc51b1415) (w 0x67609681d3033a 0x4ec34586610ded 0xa6a23ecac716ca 0x9ac183853f149a)) (q (w 0x203c262855f0b32 0xa540d984730b76 0x2c241ed83a3023a 0x17bc38b813b0dee) (w 0x17bc28d847d0e42 0x12ac4a4898e8277 0xd6c32982ff0402 0x6ce2c5812f1362))))))) (q (q (q (q (q (q (w 0x1142100c1dd0435 0x1f7a10dc0e71156 0xd5434e435b90ae 0x31c0f843558d9e) (w 0x1ee14c807a818f 0xbec1248b8b03fa 0x15ec28880dd114a 0x175405588428747)) (q (w 0x11ce06681f08157 0xe2454781651375 0x36430641658576 0x11f607680f301aa) (w 0x303c28dc32f1315 0x21fa28ec55510ce 0xf6c3a4451f8162 0x149609686d48a43))) (q (q (w 0x1a8a294c12d1939 0x14f635286af0006 0x14fe35e80ad119d 0x1d0c39b8ae90e79) (w 0x1f2c18345418e8e 0x292c2f78439087a 0xd661bd83588a87 0xb7a1bdc5ef0f95)) (q (w 0x9414642df867a 0xd6e115835a851b 0x22041d0821d089d 0x27cc327444f8816) (w 0x12be2578a088a9f 0x9922abc57d0f59 0x244bc42658afa 0x25e04b83f68acb)))) (q (q (q (w 0xfa1fbc6511571 0x12f4633403f8262 0x15a625887f4897b 0xac2250c57b0941) (w 0xc16c42b1897e 0x1336266853085b3 0x98a24dc4690935 0x1222298c26716fe)) (q (w 0xc945de457387e6 0xc9605b82730966 0x135620784d50b5d 0x147227ec94909f9) (w 0x7e40fe81d9033e 0xc9c01286f28a3b 0x20a4455402588aa 0x180437344998932))) (q (q (w 0xbba2bbc49b13be 0x2bd44288761065a 0x68e2c5842b0346 0x94460784d30a39) (w 0xf5c10a42ef8b16 0x137c147848a842b 0xcb627d83b4851f 0xee043803b0105)) (q (w 0xcd447589c5001d 0x15fc4b6846d0a46 0x6944fe40878572 0x3e404f41a5948e) (w 0x3e61248564813f 0x23321daca13143d 0x2f72269c7c712fe 0xa6449744fb833e))))) (q (q (q (q (w 0xed61c483b48a3b 0x10601e8041143d 0x1cac10e81350a11 0x74c41c81eb03da) (w 0x94442a808a83db 0x7400d87aa8a13 0xee419583b68a47 0x94e12983fa876f)) (q (w 0x1600280a50ced 0x12e439380270df1 0xee639287a9096a 0xfee2be84431001) (w 0xba644282e91379 0x12cc1f2889d09b1 0xcc42a644b388d2 0x9c5fe43318a2e))) (q (q (w 0x10f447f44d99806 0x10fc0d48ac28a9b 0x137c0c045838afa 0x19342b44181967e) (w 0x69a26fc8ed0f12 0x69e2888639106e 0x1cec38880350e69 0xe9e06683a6806b)) (q (w 0xc1a2b4c9330cb5 0xf3c231881d1902 0x1940e5819088c7 0x181c34641438286) (w 0x166e40289528b0b 0xb822d0cc4d05fd 0xe7c00a837f08ae 0x2f429187ab0742)))) (q (q (q (w 0x1c741258970817b 0x9cc29a84c509b6 0x22ac4ec832f0796 0x1fc4119845507de) (w 0xd4c01b858101ce 0x115e48e85848797 0x4942e083cb0dbd 0x1ab22c2c6db0a4a)) (q (w 0x25541938b5d04e6 0x224c4d7867301ce 0x102c51e812d01de 0xa045df45858b0a) (w 0x16143674281816a 0x1edc19587888b0b 0x14d45e9831509b6 0x92c12785dd09ee))) (q (q (w 0x136e1f784230492 0xa6419688051155 0x34c2de83c5098a 0x2d9c1e487c1043a) (w 0x17041d7857d09b6 0x1fc41f7842306a6 0x166a2d4c597025a 0xa7c02e89db0876)) (q (w 0x16a438280dd1196 0x4b43f883ef0e22 0x169c322891680bb 0x2fec195832d099a) (w 0x103c2fc8abb1156 0x1fc41f7805d0b46 0x1c2c3868883025a 0x4942e085850dea)))))) (q (q (q (q (q (w 0x17636a858107d6 0x12ce139891f0965 0x994266c9d1060d 0x342132c5e1129e) (w 0x4b456380e70966 0x168c13287190dee 0x16041f5805d0a56 0x23143ec40e7806e)) (q (w 0x9ac23385728967 0x86a2c2c9d912be 0xdc29580ef031e 0x114419389551542) (w 0xc4a0c7c40b08aa 0x2e6c05380b50aee 0x1bf4455802f177e 0x11542288327031e))) (q (q (w 0xdc2958aa112aa 0x170436f85250816 0x22ba017c05d01ce 0x12e437b40e7958e) (w 0x83c0738bfc831f 0xa40f840e7915e 0x34c1e385710ada 0x1ab410e863513b6)) (q (w 0x11542118327004a 0x250c2288aa112aa 0x9945fe85250816 0xfcc35b852b0afa) (w 0x22bc2c083eb01ce 0x35c0c7829a804b 0x113c16b830e831f 0x6540fb81d110f2)))) (q (q (q (w 0x18d412782670376 0x255422a83270d5a 0x102c4a184511542 0x2ff40ddc12d032b) (w 0x39c1f98025031e 0x14ac01788af0d6e 0x25743db402580ba 0xa341258149169e)) (q (w 0x8ac424817d136a 0x279c00c81d313e6 0x30da00cc4b91072 0x12ac13482630122) (w 0x1b42017c2ff0ca6 0x1a2a012c6d5004a 0x165c2f18b53193e 0x190419a846080bb))) (q (q (w 0x39e21f85e30c1e 0x2dd20a4c7e30d91 0x2f448587570986 0x226c238805d0e82) (w 0x1745a9803480bb 0x74c4f9857d087e 0xd601286d9024a 0x14fa01fc5e3007d)) (q (w 0x10bc29e803f0fc6 0x160401a83e70dbe 0x28540aa4035804a 0x186c310862d0d0a) (w 0x10540c28559027e 0x21cc2d281eb03de 0x301c23a80b70fe6 0x14e201fc3250456))))) (q (q (q (q (w 0x18141a281bd0a06 0x61409f861b0c5a 0x2dc485887303de 0x301c39c84bd0ea2) (w 0x8ac23a803f0456 0x2c8201ac125006a 0xfe50a832d0b4e 0x1ae4350813101cd)) (q (w 0x92437f87cf0eca 0xc37b87010dda 0x2e84154849680bb 0x61447d85590176) (w 0x21cc0f581ef082a 0x2dc48587f3171e 0x301c37f8a0d08ea 0x17437e81250456))) (q (q (w 0x1ba01ac025006a 0x6e42dc8083003e 0x984162811d0136 0x2b7c0da833504c6) (w 0x1bb432082b70492 0x7e2f185970c1e 0x176572889303c1 0x1b7a00fc01f0dbd)) (q (w 0x7e00f821d0f4e 0x2c4573823300b9 0x165c15b853f0242 0x7c38d86df0bc6) (w 0x7e01a80250006 0x44c038805b00f9 0xc1a02ec2bd0182 0xec042806700e6)))) (q (q (q (w 0x1c40bd406786c6 0x116401d808500ca 0x19c18285570ad2 0x22ea01dc57d00b6) (w 0x16741c782c70b62 0x1962be83050606 0x26404e810508c1 0x1a408a836f001e)) (q (w 0x802034c307058e 0xec033859f01fa 0x30402d813100ba 0x149c19a807e80bb) (w 0x8044a2810d15be 0x71c15e817b1066 0x4c402d805d0396 0x17634e80c1087e))) (q (q (w 0x19c109838f1545 0x1a033c05b0076 0x3ac30b82e104ea 0x82c29981f901ea) (w 0x301c2c787b503b2 0xa7416f4007923a 0x1aac037c7b90c5e 0x19c00385a1068a)) (q (w 0x98448e811d0372 0x1741248bcf04c6 0x147c05080c10f3e 0x49463f8751180e) (w 0x8e4643803a80bb 0xee36b869d07e6 0x14e2033c1310d39 0x301c5d083a9068a))))))))) (q (q (q (q (q (q (q (q (w 0x12540fd40718ea2 0x133c2aa8a730a6e 0x92c124807110a6 0xd140374073849e) (w 0x1f663f869c80df 0x3542a9832d1825 0x214c26780e901b2 0x301c134807100e6)) (q (w 0x1a2038c24f0496 0x1c42d0832300ca 0x301c2be843f0db2 0x19c03e824b0ea2) (w 0x12f401d812518fe 0xee63f806700ba 0x1ed4003852d0545 0x1c03783a8800f))) (q (q (w 0x98c5e787510a3e 0x1b6413081bd123a 0x1ad436d81250076 0x23c424e40078a3e) (w 0x9744498c370c5e 0x23c41d8403b849e 0x224c02ec6330c5e 0x2e6c00540698466)) (q (w 0x1e7c01f8b33073a 0x3a40b681fc807f 0x1a412f803f00df 0x8bc111803b123a) (w 0x17201fc1250db2 0x247444982670f72 0x1c01f86da80bb 0x1e00f8035004a)))) (q (q (q (w 0x1c00fc0030da5 0x1e36886cf004a 0xd61fd84e3060d 0xfe2f484e50b7d) (w 0xc1c0bd8213153d 0x253c1bd803f0a32 0x87436f86ed0c82 0x1b4c01280070eae)) (q (w 0xfe41d80250006 0x1c601280750dbd 0xc1c273806b0321 0x23cc2eb81410b3a) (w 0x15f421f85e905ce 0x146410c825880d7 0x17a41c780931546 0x2b02039c57d087e))) (q (q (w 0xfcc18b830706c2 0x8fc03540758bd2 0x13d428b854a80fb 0x2cd41ba8075060e) (w 0x98408e81d70372 0x23cc124807304c6 0x1ce2be843f0bd2 0x1cc0e6889500f9)) (q (w 0xfc003851f0d6a 0x1ce03885a3004a 0x1b6203ec2eb03ad 0x10fc124807d00ba) (w 0x23cc0e6806a80bb 0x15f421f85e900ba 0x8bc11882230d6a 0x940038073043a))))) (q (q (q (q (w 0x1e3678071007e 0x1b4c00383710db1 0x1e36880250006 0x962918bad1219) (w 0x2ed201fc58117c5 0x2ce43ef824b0382 0x2ec411981d316ce 0x13ac0a1405d825a)) (q (w 0x1c62688c4480d7 0x2512039c3b70869 0x5ec0d681b10fda 0xfcc0b7832100d6) (w 0x147a03ec0630b2e 0xe54415407f8462 0x274423783070886 0x15f44a785e1158e))) (q (q (w 0x245c52986328107 0x132c23e890911e2 0x11a41f2895904fa 0x11f204cc49b0466) (w 0x1f200ac0f3002a 0x1ae121806b18fa 0xe7c183844506b1 0xaec0698017137a)) (q (w 0x30407980ed08fa 0xc8403582390142 0x1a7429286d707e6 0x165c1ab857d0596) (w 0x1ac1c086b480d7 0x245c5c98b9080d7 0x26400a88f10c3e 0x1494581895f0936)))) (q (q (q (w 0x1c165806b08d2 0x1b7c01f859706ae 0x2efa00ac6d90daa 0xc9c32187b70ece) (w 0x11444e084550dce 0x102c4a182331606 0x24e2035c2cb0a4a 0x1b9a03ec4691246)) (q (w 0x4f4096861d0466 0x16bc4db801d045e 0x102c0358907098e 0xfc00380150daa) (w 0x1b7c04186da802b 0x2efc00d81aa80d7 0x255419388ab0616 0x4b433989af1542))) (q (q (w 0x102c01b82cb0b82 0x29c2bb86d88037 0x6c0968a010dde 0x5436a806b0816) (w 0x1b4a00ac03f000e 0x5600a801b806e 0x2a035c301000d 0x14ea005c4030b4e)) (q (w 0x2665cd83291312 0x121c135856f0835 0x26404dc4c50916 0x11e410e82230016) (w 0x8cc34e8c7f0386 0xfcc27686d903ae 0x1a72005c07f0d6a 0xf5421f8c7f04fe)))))) (q (q (q (q (q (w 0x131c03e89588133 0x26411186d90dae 0x1b7c03f800b0d6a 0x14ac0358007087e) (w 0x2912005c03f002a 0x2c36d806b8bd2 0x2e00a8007087e 0x16040808ad111d1)) (q (w 0x2e005801a802b 0x6e00584b50db1 0x18f41f981950da9 0x11dc5df407d8a4a) (w 0x19cc19388ab0932 0x1ea4096840b08a2 0x1b7c03e847113da 0x277404183af0b82))) (q (q (w 0x6e01f800b0036 0x10fc005806b13b9 0x1c6a00dc01b000e 0x1ae06b829b096a) (w 0x1c6403ec40b0d3d 0xb6408f407f8e4a 0x1b7c03f84b50e36 0x1ae00d800b00d6)) (q (w 0xde4041c4b10e2d 0x37a04cc0d70536 0x20c38c409d87ee 0x10d2058c7a9013a) (w 0xaac152827b0cea 0x2924430811f07ee 0xfcc03f81bb0e2a 0xb2c2e080b108e2)))) (q (q (q (w 0x1c04c86df0a56 0x1ac00d800b007e 0xa6c563808280ff 0x308408f408381ae) (w 0x11c41f981bb0e2a 0xb2c05886df0a56 0x1ac03f80830a56 0x6c005803f000e)) (q (w 0x1e368801b003e 0x1da005c21d0135 0x11425284a90586 0xe3c40d8bfe8037) (w 0x204c42e830702f6 0x51c0ad815d08da 0xe44179800e808b 0xae420388e5156e))) (q (q (w 0x112035c3d507f2 0x1162bd846d149e 0x14dc00d834106cd 0x1c742628b010a6a) (w 0x160452a8a4f09ee 0x11403182430af6 0x11b41f988268037 0x2744049830680ef)) (q (w 0xf2a03fc94f0bc2 0x1bec3988083825a 0x20e04186ce8127 0x4b448f89d915ad) (w 0x2b1204cc6ff04e6 0xa4c2218aaf05da 0x122434b8817060e 0x26e2bd846d07e6))))) (q (q (q (q (w 0x24c04c85c10105 0x26c36a88ef0b82 0x1c01f858107d6 0x176c23685728107) (w 0x10244558be504d6 0x4b444187f107fa 0x1cac3a0806d0e02 0xfc00385c10106)) (q (w 0x5740b7406d875e 0x13c40c480e30282 0x1c7422182e901f6 0x165c1af836b060e) (w 0x31a041c0630486 0xecc23f8297026a 0x119c04182f104d6 0x1604031801b0ade))) (q (q (w 0x1c03680450572 0x1b5c34e803f0486 0x1c022859706ae 0x18c42f401b80da) (w 0xe0423e869b0732 0x20e165826b04fa 0x103450185fd1549 0x20c48f86b51606)) (q (w 0x1b5c15c801b025a 0x1c022859706ae 0x1b4022840100da 0x1e4133401b800e) (w 0xbfc32980db186e 0x1161a8812d0692 0x1b7c36a801b0db5 0xd1c42684988037)))) (q (q (q (w 0x19cc44189af1542 0x1b620583af025a 0x2044139845b03cd 0x1b437f87310c52) (w 0x1b620583af11de 0x1edc32186790501 0xd1c37386350616 0x19cc1198aa112aa)) (q (w 0x1e62058943025a 0x1dc03682cb0db6 0x102c01f8007091a 0x1b7a00dc6d50036) (w 0x3e2036c51100fe 0x7340e48b951066 0x2e6c26285490372 0xd0421183271156))) (q (q (w 0x4b433984511542 0x20e20585110b82 0x1b4288807f075e 0x6e36a80070036) (w 0x1b600d8ab90da5 0xdc38d88830ded 0x1fe205807711de 0xb2c03c809d0e35)) (q (w 0xfc003806d00fe 0x30d446940798036 0x1dc201841510b6 0xdc1be8c9108da) (w 0x1e438a87e50e56 0xfc003857b0b82 0x1f404140778036 0x1b400380770b46))))))) (q (q (q (q (q (q (w 0x292421183a280db 0x6c03b806d0e2a 0x15ec5a9401b800e 0x6c36f806d887e) (w 0x34c2504077800e 0x5440fb81fb0492 0x5bc0e8856b0ae2 0x634149802303e2)) (q (w 0xa418d84f30312 0x11b41f984870912 0x24640344079800e 0x88c01d80a70ab2) (w 0x12f418e8939045e 0x1ac47786d704e6 0x1e403586cf0db6 0x10fc035806d00ee))) (q (q (w 0xee00d803f000e 0x7e01d801f0035 0xee2f489870999 0x10c4617816700e9) (w 0x47408b801480d3 0x151426280030156 0x84c10685e906da 0x15144c68b7d063e)) (q (w 0xc1c1b68843034e 0xec36f806907ea 0x144421885e90a0e 0xfc003857b003e) (w 0x107c30040078036 0x1c36840158c4a 0x6e18d8aac800f 0x219200fc48502f5)))) (q (q (q (w 0x103c49a403b83ba 0x10c433d830680d3 0x115a035c5110bd2 0x1fc4441889309b6) (w 0x1b6c36c802506a6 0x15f42cb85a3025a 0x27cc2598a42804b 0x92036c12d03a6)) (q (w 0x1b2012c6d5024a 0x89c10f8bb1176a 0x1bf402e89f3025a 0x940e986ff0df2) (w 0x201424a8204804b 0x14d41a78953046e 0x6f438e84c5065a 0x98c1e48267043a))) (q (q (w 0x1fc422a83ef09b6 0x165c2d183970b02 0x1012036c353000e 0x18bc30386251222) (w 0x177427b8bd3186e 0x1d6124824b049e 0x181c0de8acb0c65 0x24745b38b950792)) (q (w 0x42c028805500ea 0xe242be835300da 0x1b60968597000e 0xa641698859094d) (w 0x1de02b861480eb 0x17e4012806d0db5 0x9636781250b02 0x114c36d83530d9d))))) (q (q (q (q (w 0x1b5401284230a4a 0x276413582e2804b 0x30dc002860680f3 0x13dc5b081e904b6) (w 0x115c11982490bb2 0x4b43f8842303a6 0x22ac03c86b480fb 0xebc36f89b50826)) (q (w 0x11a4141407987de 0x22ac3228a15053a 0x14d45e98315186e 0x170412485d909ee) (w 0x108203fc42307de 0x2b9421b822305f2 0x6f4332866d0c5e 0x2e541e4833d0c0e))) (q (q (w 0xe5c2e0891d16ce 0x4b43f883ef000e 0xa0a041c05500a2 0x30dc263832b0c8a) (w 0x26d442985351156 0x176439d858909ee 0x20c124807f0bae 0x14402a807d00da)) (q (w 0x1fc41f784230216 0xe5c2e0888306a6 0x1c1c4857d075e 0x1b6c0968125004a) (w 0xf0a012c6d50d9e 0x15f454787ed02ca 0x17203ec3d10712 0x2a3c183405d8456)))) (q (q (q (w 0x12b403e85f90aae 0x960038581004a 0x1eda03fc57d15b9 0x1b3c0cb89b50496) (w 0x20f40be8263051a 0x8c41ae40838456 0x5c00280768127 0x161a189d90216)) (q (w 0x1b7c36780190db1 0x9403f86d5025a 0x9403f86de802f 0x2e7c02383cc8033) (w 0x26e1f9816e8133 0xfb402d88ab06a9 0xa3c4c683070136 0x17041f985850472))) (q (q (w 0x1c06586cf0972 0x255403a84de80b7 0xbc1ff894308aa 0x17044ef846912be) (w 0x12e409689b5000e 0x19404c805a813b 0xe242be83af060e 0x16e1f98007051e)) (q (w 0xf34023803d0135 0x1d413b403d8582 0x3c4079810b0112 0x1c1c4857d072e) (w 0x2140888472808f 0xd940ba83ab0102 0x1a740b08783035e 0x11c02780570136)))))) (q (q (q (q (q (w 0x8e44c6805b007a 0x224c04e86d707e6 0x1ad44da84b90196 0x14ac1c4857d0d9e) (w 0x1b640968093000e 0x5c0128019007b 0xd6c36f40198daa 0x15f42fd83390316)) (q (w 0x941e783890b06 0x3343df405b800e 0x941e781a900b6 0x9202dc0070712) (w 0x9602d8007001a 0x1b202dc1270125 0x252c36a86cf007e 0x19636d8007004a))) (q (q (w 0x170444180790fe1 0x1b5436786db000e 0x25bc21d406d8a4a 0x944a5806c80eb) (w 0x1960328007007e 0xe9a03ccbe71155 0x2061c483cf0352 0x28dc0ef8b6f001d)) (q (w 0x1a5c2448b3f0b3a 0x23bc4b383f308da 0x252c01f808100ca 0x1c1c4857d004a) (w 0x1961918306804b 0x6943dd87cd1375 0x1b62040c3d1148e 0x98c12485ad14e6)))) (q (q (q (w 0x1ad420982350a16 0xa6404081490daa 0x15f400c83d10786 0x1c012807f0712) (w 0x5f41278004810b 0x8ac5eb82690106 0x15f436f86cf025a 0x9403f852b0712)) (q (w 0x21436a80071296 0x12417283c2800b 0x1261c4857d07a2 0x6600380050032) (w 0x159417d8a251065 0x15ac2b240858a22 0x50444a823f03e2 0x27c0a2800e8113))) (q (q (w 0x64c161817b0472 0x24740698b19079a 0x92429882670792 0x14ac1c4857d010a) (w 0x1c065802500fe 0x32c02a80570112 0x16c44986b5008e 0x1fc36f86cf0a4a)) (q (w 0x9400280191296 0xe0a002c6d5000e 0x9c31e40198922 0x1c0028025002e) (w 0x5c024803c802f 0xee4012807f09b2 0x7a00bc007000a 0x30bc236844902b6))))) (q (q (q (q (w 0x1c1c48847003f 0x252c01f803d8afa 0x1c0128005002e 0x167c4c68330800b) (w 0x141c2c185170ba6 0x142f4800d079e 0x1c1c4857d004a 0x5e4498018800b)) (q (w 0x149436a87f10db5 0xc1c5b2843f0846 0x1b7c00284450886 0x1b5434780828033) (w 0x10fc21182cb0a4a 0x1b2012c019000a 0xb2c21f86db0982 0x1401280190b46))) (q (q (w 0x60401e88ae808f 0x142228443060e 0x11a4017403d800e 0xc6c4fd86d913be) (w 0xd041a181cf05c6 0x114c1aa86b507fe 0x1b5c292805b08a2 0xc2421f8423007a)) (q (w 0x11c0c080190596 0x11142218307004a 0x10fc36a8007000a 0x963678019800a) (w 0xeb405087e701e5 0xf4421184530682 0x11142218307050a 0x960128007000a)))) (q (q (q (w 0x684274836b0565 0x1a741e882850102 0x48c09586cf0d6a 0x111422183070afa) (w 0x1400c8007004a 0x16002843f0daa 0x13f200cc2250e25 0x2e5a012c9750366)) (q (w 0x16842e582610a02 0x10241fe86591626 0x354167402f889a 0x2e845b080ed037a) (w 0x87411389a10e7a 0x4b40e981eb03aa 0x102436e80b70012 0x19640b8403d87fa))) (q (q (w 0xba023c40907fa 0x944023844d12d2 0xf636d803d005f 0x1d5410e89a10dc1) (w 0x2032023c6dd03a6 0xbc0234049803a 0x94421685ca808f 0x89c4648b8d00af)) (q (w 0x1d0c1df875503aa 0xf6400487910e72 0x11c37f873f03a6 0xf620483fd007a) (w 0x17ac4a780350f09 0x1f2c03287b6806b 0x16ec2cc821d044e 0x1d540ea821d008f)))))))) (q (q (q (q (q (q (w 0x17ac64d8193016e 0x87410f804680cb 0x11e5028c9b0326 0xf436e81d300c9) (w 0x172a01ec3fd0812 0x122032c42d0a0a 0x2e5c3ea81ef183e 0x10241fe8b130f6e)) (q (w 0xd4370404983aa 0x126032804880db 0x149403685eb008d 0x12dc39e40478896) (w 0x2436d8ae10e06 0x15c0778b1280db 0xff439c86ff1192 0x87c01780090812))) (q (q (w 0x11c0368a05044e 0xff4204803d0dba 0x9444f98048807b 0x1ce43a183bf03a6) (w 0x12401786e08093 0xf416583d90f22 0x102436e80470012 0x1b4201ec12d07fa)) (q (w 0x1b7401e85eb103e 0xf601e86d0808f 0x112c18d87851599 0x1243f68a408093) (w 0x12653584230a2a 0x4b4024807d0dc1 0x108c3f886ce8093 0x5e44cc4057825a)))) (q (q (q (w 0xc1c41581e302ee 0xaec23782f50666 0x1b6c02b8a8f144e 0xf4c06487490082) (w 0x15e4004803d14d6 0x1ad201ec6dd008e 0xd419f4041881a 0x10602086bb0452)) (q (w 0x1fb414384ef082d 0x1e141b489a10bbe 0x1b12023c5790012 0x11c00c840d005e) (w 0xf436e86d10082 0xc1c23780968033 0xed419b8a8f144e 0xe2422381e5019e))) (q (q (w 0xe241e988631472 0x242bc8019005f 0xc6200cc03d0dba 0xf62bc8199050a) (w 0x1b7420580610da1 0xba00cc0190dbe 0x1c1a017c5790012 0x1062f5881f14fa)) (q (w 0x11e2bc81b70da9 0x4a4386405787a6 0x1c4c21f836880db 0x17b456986a300da) (w 0x10402b870707ae 0x23540af40418032 0x1e9439640578be2 0x29ac4d6842314fa))))) (q (q (q (q (w 0x75c018871280db 0xc1c1b6899b084e 0xf5c10a85f100ae 0x1b62018c06d0e0e) (w 0x150421186db140e 0x10f421c843f167e 0x29ac28a826b0daa 0xc436886df0012)) (q (w 0xc600c80410dbe 0x6da020c0190da9 0x1062bc804107ae 0x27aa02bca850db5) (w 0x53a018c0310082 0x1f7435f402f805e 0x6dc36f4041877a 0x1b602083d70af2))) (q (q (w 0x1b0c3658a7d00ad 0x1042e1806d0832 0xc40048019005e 0x153418340198dba) (w 0xbe2f7823b0212 0x127a018c9650e25 0x1e52020c439087a 0x6441f405784ea)) (q (w 0xd1c51a88aa80db 0x4b4581845108aa 0x104017407d816e 0x1f4417f402f879e) (w 0x106096825101de 0x1b3c096806d0db5 0x1b41eb86d480db 0x1474559407f97c6)))) (q (q (q (w 0x20e27c83890af2 0x21638382cd1069 0x1b403f804717c5 0x11c03086de808f) (w 0x21dc39b406197c6 0x1fcc38540898e26 0x2a143f987128127 0x6436f80090126)) (q (w 0x24e0308be3008e 0x6404987f30e19 0x24e03080470dbe 0x29d404bc7f30e0d) (w 0x11c36f80610126 0x1b403f8be30032 0x18609b8be2808f 0xf640418a270dad))) (q (q (w 0x1b40ce86d080db 0x2f8a036c04717c6 0x1f438940498092 0xebc030806d0092) (w 0x161a024c6d50032 0xf642bc80490bea 0x20e2024cbe3008e 0x8ac45b8a850cba)) (q (w 0x12400681b70dbe 0x2f8c1ec85790012 0xe92024c6db008e 0x170c0408759007a) (w 0xf61c483d90f22 0x1861ec87910dbd 0x20e405787e10d81 0xf601e8a2700c2)))))) (q (q (q (q (q (w 0x18636f88750da1 0x1b601e83d90f22 0x170c03680970e55 0x6401e83d90f22) (w 0x1b6c5f180470092 0x1cf43f5873a807b 0x2d8c303854e808f 0x3b407980d500aa)) (q (w 0x74c09688930e8e 0x1fac3704049849a 0x1c02036c6df00ab 0x1cb203ec7030fd6) (w 0x2d44036407f812a 0x87446c406d87a6 0x1cf43f58a050e76 0x2d8c38940818012))) (q (q (w 0x3bc54340838eae 0x94430187d100ca 0x8ac09687110e8e 0x204041821d11b2) (w 0x2362040c06d025a 0x1bd443a8701052a 0x1b409680810e06 0xb3453e81ec8103)) (q (w 0x29f403680810e0e 0x193c0a9881880db 0xf8c0528b630c0e 0x11c09688930092) (w 0x2d4403e86e10012 0x21dc385404787a6 0xd2c02040498e5e 0x12403286d10c06)))) (q (q (q (w 0x1142020c00904a2 0x1bec37a80b713ea 0x1b4023812d0082 0x12604487028083) (w 0x10603680470082 0xf4c5a88a7d00fd 0x1c8c04286f8808f 0x11c0368b5107ae)) (q (w 0x1fac02440658082 0x10402380650dbe 0xf45f1801900da 0x26b401a80608083) (w 0xd65f1803d0082 0xf401a8a7d0da9 0x2a5c36f403597c6 0xf401a801900aa))) (q (q (w 0xf401a8aeb17c6 0x2af4145401997c6 0x10a45b882ff067a 0x165201ac12d1466) (w 0x15d43eb403d896e 0x12dc14f85970bbe 0x11e00c86d28083 0x157c2b1879d02d1)) (q (w 0x2b243e240498332 0x1be202ac6b50032 0xf609b8769007a 0x18662381c702dd) (w 0xf406e80410dc1 0x1b7400c86d3026e 0x1b8201ec6df0d9e 0x1b541ef87911752))))) (q (q (q (q (w 0x1b7c36e80190da6 0xf636e8137007a 0x643698ab90da1 0x236a01ec6db007a) (w 0x182020c245021e 0x2fdc1bb848300be 0x1e1c5828465193e 0x43c0ac855f0ac6)) (q (w 0x1041048c470b0e 0xf743a485ed0092 0x1b7c02a88e116da 0x2ae4368803d0dba) (w 0x1b6201ec0190da6 0xf436e800900ba 0x135431740418daa 0x2cc0528601006a))) (q (q (w 0x1d7444989f31322 0xd6096822b03a6 0x1260e980f70f6d 0x1b6a02ac40f00e1) (w 0x2a1402640418082 0x1b7402083dd026e 0x2aac3a1403d807a 0xf438d83dd14ea)) (q (w 0x1b4436e80190082 0x2b3a00cc04713e2 0xf621581331046 0x27e451989b505fd) (w 0x2aac023404181ba 0x17609b86dc809b 0x37414f890315b9 0x1b8436f8019008e)))) (q (q (w 0x1b8202ec04d00ba 0x1b74026805d0aea 0x6642b18b2a80bb 0x1cb4381812d07be) (w 0x17e36e804701ba 0x1862ba81990d9d 0x17436886dd00be 0xd4427405d809a)) (w 0xd639e872d053e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,123703179010133),(2,17114521721),(3,17114497145),(4,2040039),(5,69217054195936639607873588),(6,123709488275657),(9,123616502338691271628070930),(10,1787985132997623812),(11,222656003833885),(12,16107110453),(13,1135039063399112893),(15,77078097884011394145861684),(16,2576175541247722066835967123488790),(18,2576175541549953494720774559596576),(19,132506520821961),(20,8449626715836416032917),(21,1153060607123234868),(22,2069021205924941992424633714917380),(23,9335137994716412043477),(24,9372081013107238641757),(26,628943061456309888126544322613),(27,66527433515093),(29,9076816018191838306356),(30,572013784035155990),(31,991285),(32,15053106167432568447008),(33,38388006922706447633989661),(34,3579073721000796717073),(35,8053768245),(36,30528697710525210650124334),(37,1148550411634647175),(38,8523808821),(42,563005485268705333),(43,468421095860019205),(45,8389402653),(46,9445741840233596092469),(47,633902075168760910720740687925),(48,1153061709051240520),(51,123705863938064),(52,563012082338471968),(53,9408924972111030395086),(55,31132976080824297559695381),(57,866596112205286806849086701590),(58,4169292948722071871494),(59,33852616394546051947839497),(60,487786460479108347909240356937),(61,1148550411633352743),(67,628946084029577262529404018834),(69,4686036006255144190012),(70,1270064574820999191),(71,3837386693622570016800),(72,468429893160804397),(77,1031421082832273460),(84,572024230469156911),(86,139102516093015),(92,11879309372),(95,25389360799403214108672004),(97,9335137992516717682876),(98,959370085729984564),(101,117108525670452),(104,1139536064412590180),(107,16979255381),(109,224855832395784),(112,34155881069802362142638084),(114,68010121106628711629783175),(127,76775645023141755612676297),(131,131954818097257),(140,69826571927574),(141,76171182140333495109787796),(146,1080990367828877417),(148,8523751441),(156,3984965149814423920645),(157,76473450434696401501757526),(165,8449626697142906290228),(166,8449626716382547722292),(177,8486403079601895841820),(181,2140029502324369170438),(185,220455974060076),(193,468429891147636781),(195,8523423773),(205,3763487111394867273767),(208,972894631259349140),(209,4686036006255144476759),(211,77380661425349872177651920),(217,572025878662987793),(223,32988368994321),(235,1179681),(238,12550823988),(239,12013690932),(248,846774597487591476),(250,4058752127208035762239),(255,2039860),(257,4686036006805437251688),(258,4094124070),(264,1013428127953821748),(267,38387564205356126589927447),(278,8523620381),(281,7583686688),(283,37478951172067865758367772),(284,842263300809064500),(286,16979533911),(288,125909182619849),(289,139100905775156),(291,468429891483254789),(297,69827377815599),(312,4649047937567345533001),(317,224855832305670),(328,1076456529350393992),(333,1139537163924217958),(339,38387564205351728073539616),(342,21103725755664602350500046195415957548),(344,36573732668494825799581704),(346,572023680042459209),(356,29017724939481407440912404),(366,15503188055),(369,968391031027638324),(375,4686036006255144509462),(379,1139542110049198132),(383,224306412503116),(389,3394583760066339667988),(390,968391031363182644),(392,68727664648261),(404,508966138500735024),(413,117107988004892),(445,1139543211977056444),(448,6510256157),(451,15052948535398095282194),(453,508967238012223533),(457,4685981958661636341798),(465,1148550411634589783),(475,47834259382294),(476,8486511197329034125408),(480,132506655170733),(482,999917878962077846),(484,4161118240),(496,9335137992517187461321),(505,15369281588),(520,13490077833),(526,29017651170518961356374044),(530,53332421566486),(548,1085494519158644788),(558,12684894270),(559,38388006891177951707627582),(561,9445818456958974992544),(565,224307217989731),(576,16980295892),(597,224858516987950),(599,508963389520404559),(617,534855082268683806469490794558),(619,9334899245653924028484),(624,572023680109690977),(637,4095636583414302564358),(638,38387896282753508818911248),(644,69827377807420),(646,20937612838342158098752098853233999890),(649,1085494519158989007),(653,33854018585813373099032620),(656,1013427027636887699),(660,15033663521),(664,4161011734),(673,76473450434696949580144785),(675,69825095983126),(697,125909249589300),(699,2535600813381837659193616755736580),(713,69823015378970),(725,68727664525357),(767,216055242866692),(768,218254266122244),(770,213858904293420),(772,224851335888900),(776,3252489),(777,3350793),(780,3350811),(786,3252519),(787,30830781623002576042762246),(791,217707194990636),(798,126459139006569),(799,9076811512392852299977),(804,15053106176229332672544),(805,3285319),(809,222657145061452),(810,217709342736460),(811,14757823148216879308818),(815,68723637968928),(816,9408924968812025651401),(817,274744867983368198),(819,37480242601799905253621788),(820,69825498636373),(844,6308945939),(847,544988887400505429),(852,436896997912944672),(857,2147663877),(881,6912925703),(883,1783494178089844768),(888,68725986951197),(934,69827377741886),(937,38387564160312983222321196),(942,5838733332),(943,572024230469492798),(948,8523620439),(949,6308945982),(956,69827377725500),(966,3542202753600629358668),(967,2576175538829759720132764454305838),(976,69827377872958),(977,8523825246),(978,8523849822),(983,15053106167432971141196),(985,69826438160422),(986,8389492795),(987,3320765255823988736044),(988,57181517258799),(990,139104060465340),(992,34087813513238),(995,572019281996005438),(996,4058752127208774164559),(1000,69825498669118),(1012,8523235366),(1016,508960090515644448),(1021,8523595814),(1022,9076811516241478590614),(1034,8523218976),(1042,3984965149814021595204),(1044,69827377856604),(1047,11208220722),(1058,508963937866588197),(1059,125357748330601),(1065,68727664943149),(1066,69827377897532),(1069,5839142982),(1070,139103590695085),(1072,5839167558),(1085,554002134774620228),(1089,62128917282889),(1093,1157562001888608368),(1094,5838544903),(1095,9371959417022582866041),(1096,8389001245),(1097,4899209223),(1100,8523726870),(1109,4649007398023202455628),(1110,125352715100269),(1123,76775866424604137023193254),(1126,4685981958661636407358),(1128,563017031214735420),(1131,896273507364388902),(1134,1013427027905683604),(1143,1080989268317249641),(1144,222656809050118),(1146,1135033560404377661),(1147,1135017067729715261),(1148,9445881518899099295766),(1152,1148550411231887567),(1160,26642407428),(1161,1837530776884428881),(1163,222108932603936),(1165,5838979091),(1166,507923),(1168,572010485097603104),(1172,127002116546622),(1174,222653050953734),(1176,8523227183),(1179,391859351230611484),(1180,4612231016111485501508),(1181,1139533865390080096),(1183,118211795820692),(1184,68726054076475),(1194,68725651120160),(1195,563007134804615245),(1197,972894630990553222),(1199,3837386691975785865248),(1200,486445941273698372),(1201,468429892825489444),(1203,127008962683013),(1204,8523595835),(1209,572024229395554336),(1211,4612172464368527114300),(1213,1040449725718405270),(1216,468429892288651341),(1217,572024229395554366),(1221,33854018585804027250196524),(1222,16174760113),(1224,8389091360),(1227,50583642480708),(1231,8523368657784785150088),(1236,1824027674583752780),(1237,1783495277937418316),(1240,563003284902903825),(1242,563003284903239712),(1255,572025879736934462),(1257,140204444623064),(1261,3154378774),(1263,468430992873742368),(1266,807168341448901064183173947460),(1270,68726255427661),(1272,5839167541),(1276,436896997912944662),(1279,88255422209552704338296836),(1283,572025879736934494),(1287,4464566976134219612168),(1293,129757876101284),(1298,1108018014988288175),(1299,125908511531209),(1304,508966138433806372),(1305,563003285842878496),(1307,9224480049372071608498),(1313,6509740052),(1320,9445881521099398504670),(1321,53881573187643),(1326,120411020501140),(1329,1062975420436652196),(1330,572019282331631663),(1342,136905372737751),(1343,1139543212245663908),(1346,69827377897575),(1354,4161241117),(1363,8523235350),(1365,8523538485),(1372,8322211925),(1374,224853684822022),(1389,1080990362527146057),(1393,8389115933),(1395,1946337300),(1398,139105000063037),(1399,4686036001855420047430),(1403,38387158169791782311002118),(1414,1139543211977056432),(1417,1837521980522930254),(1418,5839044627),(1419,56630687899667),(1426,4649011904371877331020),(1430,5838782483),(1431,563017029335531597),(1439,1031444175731146949),(1440,69826370846742),(1442,382851053470777349),(1443,38386900045993434027507756),(1444,4464566973385440542788),(1451,3763342978061292322820),(1453,64685390401004481809137736),(1455,572019280922140734),(1457,8523620412),(1463,1108012517094514823),(1472,6308945958),(1476,47833453936662),(1477,5839044670),(1482,6510067760),(1489,69827377856572),(1493,34156176249234388490338350),(1499,261234070107906052),(1501,572024229798355023),(1505,8523726907),(1507,68726725271643),(1513,508967238012370989),(1518,3763397025106856566790),(1522,468426593351049284),(1525,572019281995743291),(1526,8523409194030192042134),(1529,240189082819664412155060797484),(1536,52232909922372),(1539,68725584339004),(1543,8523825262),(1553,13429788191944442880044),(1564,1148541615004565708),(1575,508963939410526255),(1581,4899127313),(1594,135805055565988),(1596,123153691615285),(1604,1139543212245655716),(1619,15033098260)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2715732 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x4b44498abd0081 0x11c65386d5008e 0x15419180488083 0x184020805e8093) (w 0x17436886dd0082 0x2aac3704041809a 0x6402383dd13a6 0x10602086d10dba)) (q (w 0x1560238c791571 0x10602089f1008d 0x297439b8049060d 0xf7c013824f0342) (w 0x1c0c4c882630142 0xd40968a431466 0x1c4c396822b01ba 0x2402a804d1116))) (q (q (w 0x1042f885e50a56 0xfc02380190dba 0x13fc21685c48013 0xd614d873a8033) (w 0x10cc1a680130ce9 0x4e5f28c010f1a 0x1b4c01fc0050dc1 0x1c54002872c8083)) (q (w 0xd4006870a808f 0x28449f40358dfa 0x1264bd80d301da 0x13637f800d0e19) (w 0x1f22024c12d0091 0x303c15685cb0aa2 0x14381405584a2 0x1435e405d8dee)))) (q (q (q (w 0x1c389405f8d96 0x19620787ae80c3 0x1b618884d112c1 0x1b8433089011871) (w 0x1c636d88dd07b6 0x3fc04383910c7d 0x294203ec3d50afe 0x87405c407f834e)) (q (w 0x1fa040c37b161a 0x17a403583610882 0x1054201845e80d7 0x20e52e8b3e80ff) (w 0x21600482430b79 0xee0bd80090075 0x144c5128573167e 0x242bf846d0892))) (q (q (w 0x13845f58236810f 0x24128822d16c6 0x2c5c212850c8113 0xa7c5c5824f03ea) (w 0x24e06e89f90972 0x259c00f838d001d 0x3e004804b0af6 0x94444c80d309a5)) (q (w 0x16cc51b401f89f2 0x1b3a025c1df018a 0x14a41314095944e 0x874042802f04a2) (w 0x137453f85670b7a 0x2b4020800907e6 0xac04486c4805f 0x2e542fb83c90f72))))) (q (q (q (q (w 0x1604225812d09c2 0x1afa042c00904a2 0xae00485f70056 0x21401582110d69) (w 0x240028581030e 0xae004804a800b 0x286c0158b6f0299 0xfcc56d857f08da)) (q (w 0x102015c0090712 0xbc01580ad000a 0x1b4a015c0950dbe 0xae36f802b015a) (w 0x1b74017c00903fd 0x3222015c02b0097 0x1222042c00907e6 0xac2d18a1b0036))) (q (q (w 0x13f200dc00907e6 0x4b42d581b30cbe 0x2562c58251172a 0x1bfa04bc0270d9d) (w 0x26604b871b144e 0x1be410180190f1d 0x131410140198b16 0x95412b801914c6)) (q (w 0xac4e784f9140e 0x1be200cc00907e6 0x645ad8a2709c2 0x2404c83f308e2) (w 0x2d6c51381068033 0xfcc2388019096a 0x10400480990a56 0x2eec04a802a8033)))) (q (q (q (w 0x25636a802b0b16 0x21c393409989c2 0x25404c809d8e4a 0x26427087148133) (w 0x945ca4095812a 0x94409685ab1306 0x27401580258b16 0x9438a40998972)) (q (w 0x6401580950132 0x2a1427040958082 0x1b54260802b0133 0xb8a04ec0950032) (w 0x1fc44da83ff00f2 0x17c260812d1106 0x1e600483530de2 0xeb445583230105))) (q (q (w 0x1fc44da83ff07d2 0x32c096888300f2 0x11c1a986f100be 0x641658095013a) (w 0x68a00cc0090056 0xac36a80dd007a 0x1ae411c898c807b 0x241f980270136)) (q (w 0xa2463a88f8808f 0x11c37f87430bf2 0x108c0cd84930aba 0x1a6458a83b702a2) (w 0x2fc0ed8385165a 0x24dc050804f111a 0x16c52180f10d66 0xfcc2d18397025a)))))) (q (q (q (q (q (w 0x6401e80dd0056 0x5432a40478012 0x1aa407886b300a2 0x1094049812d136a) (w 0xac01e804f81ba 0x1c92023c019008e 0x1be400783b904e2 0x11c3968727004e)) (q (w 0x245a007c019007a 0xedc32486530956 0x1acc44680bf070a 0x290c119806901e2) (w 0x374212812d00b6 0xac1cb803d8012 0x3e36a800f0032 0x1ae400cc8f71529))) (q (q (w 0x1bdc02e821104a2 0x2401585a3004e 0x9c026871a804f 0x8443694027872e) (w 0x2f1c22f40478012 0xa642438aef098a 0xf3c3fe83c50ac2 0x8406980470d7a)) (q (w 0x9443d285ab0846 0x9c22583f30b16 0x7c2023c0090056 0x67c0fb81d10676) (w 0x22c10e82231316 0x9442d583f3008e 0x1e942c58c0f065e 0x11e004802b0082)))) (q (q (q (w 0x5ec3da81931315 0x1c6450d83c1098a 0xac10880cb0472 0x58a026c00907e6) (w 0x12e402686bd010e 0x303c2d5832f008e 0x1042c582510f4a 0x9e01580270596)) (q (w 0x8c454a82510081 0x3c36d802b004e 0x7f424a86fc804f 0x94460782dd1712) (w 0x1bfa023c0dd0b16 0x13ea026c0970482 0x16ac0fe81d90542 0x9446078aa71712))) (q (q (w 0x14606e858b056a 0x1b6202dc4b904e1 0x14402d86e100d6 0x1b6c225802b009a) (w 0x23d2013c00f004e 0x13140f88a1b0196 0x10cc2ae8bc703a2 0x5cc33a846b0cae)) (q (w 0x87411184ab09fe 0x214c4e7891d0152 0x94442a87a5181e 0x168c1cb84710b16) (w 0x136004802b07e6 0x10200bc017122d 0x11a026c44b009a 0x6c08d404780a2))))) (q (q (q (q (w 0xac2d1846d1436 0x1b6400480cb07e6 0x37462d86b500ce 0x90402386cf00b6) (w 0x112c026802b0a56 0x8c409080168037 0xac12086cf0036 0x3e36e800f004e)) (q (w 0x1ae437c82110ded 0xbc00740178012 0x1de40058828801f 0x90c3de400b8012) (w 0x241f984dd14fe 0x1c3b487128037 0x1a7c3348030804f 0x9e003802701ae))) (q (q (w 0x712015c00f0da1 0x36c0ab805309f2 0x2c4c31286010c76 0x8144b989ab1352) (w 0x8dc10389691786 0x240bf840b0812 0x244c31d81c48063 0xc2c022827b11e2)) (q (w 0xc42288455085a 0xe04498817f01b2 0x24842988263123a 0xc60968251102a) (w 0x3c013802b0082 0x7c2013c02f0dba 0x24065402b8012 0x11e004813c808b)))) (q (q (q (w 0x90a026c00903b9 0x2411b40518012 0x17e00480be80bb 0xc32033c00905ed) (w 0x2410840698012 0x1e600489fe80d7 0x15ca041c0090295 0x241f940878012)) (q (w 0x88c117851a8013 0x256045874d0f42 0x1afc2b38aed1529 0x1374004801b14fe) (w 0x3c003872d04a2 0x100c3c6401b804e 0x24197800b082a 0x162c38387a5181e))) (q (q (w 0x1c9c1d7801b0e56 0x9c00780070e5a 0x162c2478c0e8037 0x1c5436f803710c2) (w 0x1c396801b1276 0x25e00780270e0e 0x1c9400d82dd0e29 0x3c003872d012e)) (q (w 0xbc394401b804e 0x1b7a00dc0270036 0xfbc2e44085810a 0x21400d40978b22) (w 0x1b4403f800a810b 0x2e1288027001e 0x1fe1d78009010a 0x29f403f803f0db9))))))) (q (q (q (q (q (q (w 0x3c240403f8036 0xc004800a80ff 0x223c03f86df0da2 0x6c001c00f000e) (w 0x2e36d804b007e 0xe6a00dc0270da9 0x9b433f85351846 0x54c3db8605069a)) (q (w 0xe4c2a98591053a 0x9441c5875f119a 0x7a01fc4f91786 0x1fe1ea86d9096a) (w 0xbc36e801b0016 0x54c01f8054810b 0x2a141c9838b0da2 0x13e4007847104a2))) (q (q (w 0x9ec5a2403f8016 0x10cc33586750bfe 0x164424b832b0f1a 0x1f1c06c85510aa6) (w 0x13e45a085c7123a 0x14ac092803e80ab 0x1b641d780850016 0x234553403f8096)) (q (w 0x76411185930c32 0xaa042c7b705fe 0x1e32015c17b009a 0xc1c3fd834d07da) (w 0xa6415f815105b6 0x13dc27f84a3094a 0x2eda026c57f075e 0x1341c588991786)))) (q (q (q (w 0x1b3c260825114ca 0x4413584c5004e 0x24243831b0526 0x6c2e0807d001e) (w 0x11b4043800b0a56 0xec1834011807e 0x128c25282bf02b6 0x56c01540278afe)) (q (w 0xa44463402b80ce 0x1d1442e80270056 0xa42bf802f0022 0x121c18d82930046) (w 0x170403e800f0012 0x21c005852b0036 0x20ba008c03f08da 0x5d404188c703a2))) (q (q (w 0xc6c00885a309e6 0x1f40148487010e 0x2401f846d0afe 0x1704005852b001e) (w 0xc00d40098036 0xe01786dd0012 0x1b82004c0610e1d 0xc007800b800e)) (q (w 0x1822001c02f0dba 0xe1c24a86cf048e 0x8145298bc300d2 0x11a411686b500ba) (w 0x24c448e86d90c7a 0x2e54131817f0fa2 0x1b5c128853101b2 0x1382007c003025a))))) (q (q (q (q (w 0x3c2468049108e 0x1b4401286dd0006 0x3ca007c6d50da6 0x18dc33181c500a6) (w 0x18bc30280d91222 0x24c40bf82210f82 0x46128881504c6 0x9441e884d309c1)) (q (w 0xc36b86cf0976 0x6c06981188037 0x264044401b825a 0x1fc415381c1037a) (w 0x4b400d83530982 0x1b4c36886dd001e 0x192c4f2400f8daa 0x10cc333866f1302))) (q (q (w 0x135c3d18c0f065e 0x6e1398251012e 0x8145e184950c4d 0x17450780f30562) (w 0xf24449893100ee 0x94448e881504c6 0x1b52011c273030e 0x2092007c00f0062)) (q (w 0x3a012c2790992 0x1cd2007c769005e 0x9e001873301a2 0x42007c00f0da9) (w 0xc36b40118242 0x156c59782c88053 0x99c3f481fd01d2 0x3c2258931033e)))) (q (q (q (w 0x303c3d2832f04a2 0x1174231402b8b16 0xc62f7813b0186 0xc1a01dc4b100d9) (w 0xf8436f403f8102 0x10e401f86de8093 0xfe0078049087a 0x1ac01880110d91)) (q (w 0x75a018c251001e 0x1b3c02880230a86 0x4436886df0d6a 0x3c0148031007e) (w 0x250403785768023 0xdfc04b8469016a 0x27b404280950592 0x3c2258ae30056))) (q (q (w 0x16ac3d0874d065e 0x944014891d0b16 0xf140f988d68047 0x841f880d30aba) (w 0x94c01d8017010a 0x108c22584690086 0x16ac3d0874d065e 0xf3c01482510b16)) (q (w 0x3c01186d1001a 0x23d40698bec8043 0x1ac010808b05de 0x1d3421180230da2) (w 0x168c1288029001e 0x301c111898a8043 0xac2d5845f05fa 0x3c22587a113da)))))) (q (q (q (q (q (w 0x8e2c582510052 0x340358019002d 0x12c425f80230da2 0x94400885a30042) (w 0x1b4c014800f0896 0x2e2a006c04b0db6 0x9443d982ef092a 0x3406e80291132)) (q (w 0x4411e86de8023 0x3601786dd001a 0x1fc1b98063133d 0x1a74006800f07aa) (w 0xd2008c00d0252 0xe5c1e78005003e 0x5e006852b001e 0x5c36880550db1))) (q (q (w 0x34128800f0896 0x14ac00286ce802f 0x4c3a94005801a 0xe84012839b132e) (w 0x12ec10e81830036 0x9cc006800f0896 0x3ac5ab81fc8027 0x15c5a482e10066)) (q (w 0x303a00cc273123a 0x64297853310f6 0x4c1318261037a 0x1b44367818704e6) (w 0x4400b848d000a 0x12ec128891d0dbe 0x1636e800d0052 0x19d421988ad178d)))) (q (q (q (w 0x140427f85090956 0x944542874d0f42 0x14006800f0896 0x16369802f0006) (w 0x3e302861b008d 0x1444c8251042d 0x9c00684f90976 0x462c08005075e)) (q (w 0x4e0028b5f0019 0x2f745ab8bab0271 0xe4280855903b2 0x151c44c8aa703fa) (w 0x246c00880dd1716 0x9c00684bb0026 0x9442c08005075e 0x15640008af68023))) (q (q (w 0xc444b1847b001e 0x88c1178501168e 0x20a45d187a10e9a 0x162c00284c70976) (w 0x944008800d150a 0x4494872e8003 0x440068a85000a 0xbc36e800304a2)) (q (w 0x1b7a002c0410003 0x40058005015a 0x1436e400b8dba 0x1edc25581be801b) (w 0x2fca008c3ff00ca 0x26c4008845112aa 0x11a44c889df12be 0x1b9a008c12f0962))))) (q (q (q (q (w 0x164309861100ca 0x3c435980930022 0x4b401e895f13be 0x1b8c06e803708d2) (w 0x1b52008c0010962 0x4008804500e2 0x16344ab841c8027 0x8bc42988450b5e)) (q (w 0x7426387b5001e 0x24e451884af189e 0xdc2348013098e 0x1b3c08180110962) (w 0x3e000801100b6 0x23c4c8809102d5 0x8c4090889115ce 0x3c35a84b108d2))) (q (q (w 0xdc00480dd0dc6 0x34014800b0962 0x13a004c6dd0002 0x1b82005c001007a) (w 0x3944ad400d8002 0x1ec1dd400f8822 0x3741d184231702 0x2cb41db819a8023)) (q (w 0x223402f8385162a 0x290c07886b3126e 0x3a009c0dd025a 0x1142908a5d11ba) (w 0x4c36a86b507b6 0x3e1658007072e 0x7ec2ad802d10b5 0x1acc051888d16ae)))) (q (q (q (w 0x48457380f113b6 0x2416580dd001e 0x2f4a007c00d000a 0x1a2431783530a1e) (w 0x2c12580150e82 0x1aa449b89db0d66 0x37409680131126 0x2e001800111de)) (q (w 0xe143368bc700e5 0x1acc02f801501c2 0x131c06e88930eba 0x2f1c59240138002) (w 0x14ec194876b069a 0x6000825f04ba 0x154c2c683b70839 0x25dc46885af04de))) (q (q (w 0x1b6c26380130002 0x1b3c00180dd0dae 0x4400588ef0dbe 0x1c1cb80ad0db2) (w 0x3c00680090006 0x443984001800a 0xb4403c872f00ea 0x216c1db82af05aa)) (q (w 0x191c0fd85590ab6 0x24b42ff8b570c3e 0x276c35980a3111a 0x40908ae701e2) (w 0x34002800901ba 0x1786dd0006 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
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
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h20 h27 h28 h32 h44 h58 h59 h64 h79 h92 h96 h110 h116 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u84 := (R (R (R Z3963 u15 15) u20 20) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2715732 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R u92 (R (R Z1443 u76 76) u91 91) 92) u96 96),Z2333,Z3321⟩,⟨Z402,(R Z1735 u33 33),(R (R Z2567 u58 58) u178 178),Z3813⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 Z1889 101),Z2815,Z4112⟩,⟨(R u21 Z1080 21),(R u57 Z2074 57),Z3052,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z63 65),(R u32 Z1503 32),Z2354,Z3496⟩,⟨Z459,Z1774,Z2639,Z3906⟩,⟨(R u32 (R u12 Z789 12) 32),(R Z1957 u110 110),Z2851,Z4132⟩,⟨(R u21 Z1143 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3150 121),(R u21 Z1143 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1544,Z2416,Z3632⟩,⟨Z491,Z1809,Z2664,Z3953⟩,⟨(R u84 Z920 84),Z2011,Z2893,Z4163⟩,⟨(R u32 Z1197 32),Z2215,Z3211,(R u32 Z1197 32)⟩⟩,⟨⟨(R u84 Z183 84),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R Z2485 u110 110),Z3706⟩,⟨(R u27 Z532 27),(R (R Z1844 u44 44) u164 164),Z2792,(R (R Z3980 u15 15) u79 79)⟩,⟨(R (R Z988 u81 81) u91 91),Z2045,(R u121 Z2936 121),(R (R Z988 u81 81) u91 91)⟩,⟨(R u121 Z1280 121),Z2266,Z3292,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1461 21),Z2340,Z3327⟩,⟨(R u1 Z408 1),Z1752,(R (R Z2591 u116 116) u122 122),Z3821⟩,⟨Z698,Z1905,Z2826,Z4116⟩,⟨(R u85 Z1106 85),(R u121 Z2093 121),Z3105,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z70 65),(R u32 Z1512 32),Z2387,Z3506⟩,⟨Z466,Z1784,(R Z2644 u116 116),Z3910⟩,⟨(R u32 (R u12 Z794 12) 32),(R u37 Z1961 37),(R Z2856 u117 117),Z4138⟩,⟨(R u85 Z1157 85),(R Z2167 u122 122),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1553,(R Z2432 u79 79),Z3645⟩,⟨Z503,(R Z1815 u97 97),Z2765,Z3959⟩,⟨(R u84 Z925 84),Z2020,(R Z2908 u116 116),(R u84 Z925 84)⟩,⟨(R u84 Z1215 84),Z2220,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u84 Z1215 84)⟩⟩,⟨⟨Z291,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u57 Z2490 57),Z3749⟩,⟨(R u12 Z566 12),Z1849,Z2796,Z4041⟩,⟨(R u92 (R u84 Z1023 84) 92),Z2049,(R u121 Z2940 121),(R u92 (R u84 Z1023 84) 92)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2274 u76 76),Z3298,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1484 85),Z2344,Z3353⟩,⟨(R u65 Z434 65),Z1758,Z2604,Z3854⟩,⟨Z711,(R u37 Z1910 37),Z2837,Z4122⟩,⟨Z1128,(R u121 Z2106 121),(R u57 Z3117 57),Z1128⟩⟩,⟨⟨(R u1 Z91 1),(R u32 Z1516 32),Z2399,Z3522⟩,⟨(R u12 Z472 12),(R Z1791 u33 33),Z2649,Z3916⟩,⟨Z818,(R u101 Z1985 101),Z2872,Z4144⟩,⟨(R u85 Z1168 85),Z2181,Z3186,(R u85 Z1168 85)⟩⟩,⟨⟨(R u12 Z150 12),(R u32 (R u27 Z1560 27) 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3661⟩,⟨(R Z509 u76 76),Z1822,Z2770,(R (R Z3970 u15 15) u79 79)⟩,⟨Z936,Z2026,(R u57 Z2923 57),Z936⟩,⟨Z1235,Z2251,Z3245,Z1235⟩⟩,⟨⟨Z332,Z1725,Z2541,Z3755⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R Z1867 u116 116),(R Z2802 u117 117),Z4048⟩,⟨(R u21 Z1044 21),Z2054,(R u121 Z2944 121),(R u21 Z1044 21)⟩,⟨(R Z1339 u122 122),(R u37 Z2287 37),Z3307,(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1493 85),Z2348,Z3449⟩,⟨(R u65 Z443 65),Z1765,(R (R Z2616 u59 59) u179 179),Z3872⟩,⟨(R Z722 u110 110),(R u101 Z1934 101),Z2841,Z4126⟩,⟨(R u21 Z1133 21),Z2135,(R u121 Z3137 121),(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1532,Z2409,Z3547⟩,⟨Z477,Z1799,Z2655,Z3949⟩,⟨Z902,(R u101 Z1996 101),(R (R Z2884 u64 64) u184 184),Z4150⟩,⟨Z1182,(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3206 u122 122),Z1182⟩⟩,⟨⟨(R Z164 u20 20),(R (R (R Z1600 u79 79) u91 91) u96 96),Z2478,Z3668⟩,⟨(R u27 (R u12 Z520 12) 27),Z1834,(R Z2777 u53 53),(R (R Z3974 u15 15) u79 79)⟩,⟨(R u84 Z968 84),Z2034,(R u57 Z2927 57),(R u84 Z968 84)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2257,Z3261,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨Z372,Z1729,Z2557,Z3794⟩,⟨Z650,(R u37 Z1873 37),Z2811,Z4105⟩,⟨(R u85 Z1066 85),Z2061,(R u121 Z3028 121),(R u85 Z1066 85)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u101 Z2320 101),(R Z3316 u96 96),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1449 21),Z2335,Z3322⟩,⟨Z403,(R Z1737 u33 33),Z2586,Z3816⟩,⟨Z671,(R u101 Z1891 101),Z2816,Z4113⟩,⟨(R u21 Z1081 21),(R u57 Z2076 57),(R u92 Z3088 92),(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z65 65),(R u32 Z1504 32),Z2382,Z3500⟩,⟨(R u12 Z460 12),Z1775,(R Z2641 u116 116),Z3907⟩,⟨(R u12 Z790 12),Z1958,(R Z2853 u117 117),Z4133⟩,⟨(R u21 Z1144 21),Z2152,Z3158,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z125 65),Z1545,Z2420,Z3635⟩,⟨Z492,Z1811,(R Z2670 u20 20),Z3954⟩,⟨(R u84 Z922 84),Z2016,Z2899,Z4164⟩,⟨(R u32 Z1202 32),Z2217,Z3231,(R u32 Z1202 32)⟩⟩,⟨⟨(R u84 Z186 84),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2486,Z3742⟩,⟨(R (R (R Z559 u76 76) u79 79) u91 91),Z1845,Z2793,Z4038⟩,⟨(R u84 Z1016 84),Z2046,(R u121 Z2937 121),(R u84 Z1016 84)⟩,⟨(R (R Z1282 u81 81) u91 91),(R Z2271 u76 76),Z3293,(R (R Z1282 u81 81) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1470 u157 157),Z2341,Z3328⟩,⟨(R u1 Z414 1),Z1753,(R (R Z2593 u116 116) u122 122),Z3822⟩,⟨Z700,(R u37 Z1906 37),(R Z2829 u53 53),Z4117⟩,⟨(R u85 Z1109 85),(R u121 Z2096 121),(R u57 Z3106 57),(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1513 32),Z2388,Z3517⟩,⟨Z469,Z1785,(R Z2645 u116 116),Z3911⟩,⟨(R u12 Z795 12),(R u37 Z1969 37),Z2859,Z4139⟩,⟨(R u85 Z1159 85),(R (R Z2168 u110 110) u122 122),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u32 (R u27 Z1554 27) 32),Z2435,Z3647⟩,⟨Z504,Z1818,Z2766,Z3960⟩,⟨Z927,Z2022,Z2909,Z927⟩,⟨(R u84 Z1220 84),Z2221,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u84 Z1220 84)⟩⟩,⟨⟨Z293,Z1712,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3752⟩,⟨(R u12 Z570 12),Z1855,Z2797,Z4042⟩,⟨(R u92 (R u84 Z1026 84) 92),Z2050,(R u121 Z2941 121),(R u92 (R u84 Z1026 84) 92)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2275 u76 76),Z3301,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1487 85),Z2345,Z3359⟩,⟨(R u65 Z437 65),(R Z1760 u97 97),Z2610,Z3866⟩,⟨Z714,(R u37 Z1911 37),Z2838,Z4123⟩,⟨Z1129,(R u121 Z2109 121),(R u57 Z3118 57),Z1129⟩⟩,⟨⟨(R u1 Z92 1),Z1517,(R Z2404 u15 15),Z3524⟩,⟨(R u12 Z473 12),Z1796,Z2650,Z3917⟩,⟨(R (R (R Z824 u76 76) u79 79) u96 96),(R u101 Z1986 101),Z2875,Z4145⟩,⟨(R u85 Z1169 85),Z2188,Z3193,(R u85 Z1169 85)⟩⟩,⟨⟨(R u12 Z152 12),(R u32 Z1562 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3663⟩,⟨Z512,Z1825,Z2771,(R (R Z3971 u15 15) u79 79)⟩,⟨(R u27 Z954 27),Z2028,(R u57 Z2924 57),(R u27 Z954 27)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2252,Z3258,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z333,Z1726,Z2547,Z3756⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R Z1868 u116 116),(R Z2803 u117 117),Z4049⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2055,(R (R u121 Z2945 121) u122 122),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u27 Z1355 27),(R u37 Z2290 37),(R Z3312 u96 96),(R u27 Z1355 27)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1496,Z2349,Z3488⟩,⟨(R u65 Z449 65),Z1770,(R (R Z2618 u59 59) u179 179),Z3896⟩,⟨(R Z723 u110 110),(R u101 Z1937 101),Z2842,Z4129⟩,⟨(R u21 Z1140 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3138 121),(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z115 65),Z1533,Z2411,Z3550⟩,⟨Z478,Z1800,Z2658,Z3950⟩,⟨Z903,(R u101 Z1998 101),(R (R Z2885 u64 64) u184 184),Z4152⟩,⟨(R u32 Z1190 32),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3207 u110 110) u122 122),(R u32 Z1190 32)⟩⟩,⟨⟨(R u84 Z173 84),(R u32 Z1608 32),(R Z2482 u110 110),Z3670⟩,⟨(R u12 Z521 12),(R (R Z1839 u44 44) u164 164),(R Z2778 u53 53),(R (R Z3977 u15 15) u79 79)⟩,⟨(R u84 Z969 84),Z2042,(R u57 Z2928 57),(R u84 Z969 84)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2260,Z3262,(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨Z389,Z1730,(R (R Z2562 u58 58) u178 178),Z3795⟩,⟨Z651,(R u37 Z1875 37),Z2812,Z4106⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2064,(R u121 Z3036 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R Z2325 u110 110),Z3317,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1452 21),Z2336,Z3323⟩,⟨Z404,Z1749,(R (R Z2588 u116 116) u122 122),Z3817⟩,⟨Z681,(R u101 Z1895 101),Z2823,Z4114⟩,⟨(R u21 Z1083 21),(R u57 Z2080 57),(R u92 Z3097 92),(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z68 65),Z1506,Z2383,Z3501⟩,⟨(R u12 Z462 12),Z1782,(R Z2642 u116 116),Z3908⟩,⟨(R u32 Z791 32),(R u37 Z1959 37),(R Z2854 u117 117),Z4134⟩,⟨(R Z1154 u151 151),(R (R Z2164 u110 110) u122 122),Z3168,(R Z1154 u151 151)⟩⟩,⟨⟨(R u65 Z126 65),Z1546,Z2425,Z3639⟩,⟨Z495,(R Z1813 u97 97),Z2753,Z3957⟩,⟨(R u84 Z923 84),Z2017,(R Z2906 u116 116),Z4165⟩,⟨(R Z1205 u20 20),Z2218,(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z1205 u20 20)⟩⟩,⟨⟨Z287,(R (R (R u32 Z1630 32) u64 64) u160 160),(R Z2487 u110 110),Z3745⟩,⟨(R (R (R Z561 u76 76) u79 79) u91 91),Z1846,Z2794,Z4039⟩,⟨(R u92 (R u84 Z1017 84) 92),Z2047,(R u121 Z2938 121),(R u92 (R u84 Z1017 84) 92)⟩,⟨Z1288,(R Z2272 u76 76),Z3295,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1475 85),Z2342,Z3351⟩,⟨(R u1 Z417 1),Z1754,Z2594,Z3823⟩,⟨Z702,(R u37 Z1907 37),(R Z2830 u53 53),Z4120⟩,⟨(R u85 Z1111 85),(R u121 Z2100 121),(R u57 Z3111 57),(R u85 Z1111 85)⟩⟩,⟨⟨Z88,(R u32 Z1514 32),Z2390,Z3519⟩,⟨(R u12 Z470 12),(R Z1787 u33 33),Z2646,Z3914⟩,⟨(R u32 (R u12 Z796 12) 32),(R u37 Z1970 37),Z2863,Z4140⟩,⟨(R u85 Z1166 85),(R (R Z2169 u110 110) u122 122),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u85 Z1166 85)⟩⟩,⟨⟨Z139,(R u32 Z1557 32),Z2439,Z3649⟩,⟨Z505,Z1819,Z2767,(R (R Z3964 u15 15) u79 79)⟩,⟨Z929,Z2023,(R Z2910 u116 116),Z929⟩,⟨(R u84 Z1221 84),Z2222,Z3239,(R u84 Z1221 84)⟩⟩,⟨⟨(R Z296 u69 69),Z1723,(R u121 Z2516 121),Z3753⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R Z1865 u116 116),Z2798,Z4043⟩,⟨(R u92 (R u84 Z1029 84) 92),Z2051,(R u121 Z2942 121),(R u92 (R u84 Z1029 84) 92)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2276,Z3302,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1488 85),Z2346,Z3417⟩,⟨(R u65 Z440 65),(R Z1761 u97 97),Z2613,Z3868⟩,⟨(R Z719 u110 110),(R u37 Z1913 37),Z2839,Z4124⟩,⟨(R u21 Z1130 21),(R Z2112 u97 97),(R Z3129 u53 53),(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z102 1),Z1519,(R Z2406 u15 15),Z3525⟩,⟨(R u12 Z474 12),Z1797,Z2652,(R (R Z3940 u15 15) u79 79)⟩,⟨Z883,(R u101 Z1987 101),(R (R Z2880 u64 64) u184 184),Z4146⟩,⟨(R u85 Z1170 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3199,(R u85 Z1170 85)⟩⟩,⟨⟨(R u12 Z156 12),(R u27 Z1566 27),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3665⟩,⟨(R u27 (R u12 Z515 12) 27),Z1828,Z2773,(R (R Z3972 u15 15) u79 79)⟩,⟨(R u27 Z956 27),Z2029,(R u57 Z2925 57),(R u27 Z956 27)⟩,⟨(R u57 Z1242 57),Z2254,Z3259,(R u57 Z1242 57)⟩⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z1727,Z2551,Z3757⟩,⟨(R (R Z640 u5 5) u15 15),(R Z1869 u116 116),(R Z2804 u117 117),Z4103⟩,⟨(R u85 Z1060 85),Z2057,(R u121 Z3026 121),(R u85 Z1060 85)⟩,⟨(R u27 Z1358 27),(R u101 Z2313 101),(R Z3314 u96 96),(R u27 Z1358 27)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1500,Z2351,Z3491⟩,⟨(R u65 Z450 65),Z1771,(R (R Z2619 u59 59) u179 179),(R (R Z3897 u15 15) u79 79)⟩,⟨Z777,(R u101 Z1938 101),Z2849,Z4130⟩,⟨(R u21 Z1141 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3143 121),(R u21 Z1141 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1536,Z2413,Z3602⟩,⟨Z479,Z1801,Z2659,Z3951⟩,⟨(R (R Z904 u17 17) u20 20),(R u101 Z2000 101),Z2888,Z4153⟩,⟨(R u32 Z1191 32),Z2198,(R (R Z3209 u110 110) u122 122),(R u32 Z1191 32)⟩⟩,⟨⟨(R u84 Z177 84),(R u32 Z1609 32),(R Z2483 u110 110),Z3694⟩,⟨(R u27 (R u12 Z522 12) 27),(R (R Z1842 u44 44) u164 164),Z2790,(R (R Z3978 u15 15) u79 79)⟩,⟨(R u84 Z972 84),Z2043,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u84 Z972 84)⟩,⟨(R u121 Z1268 121),Z2261,Z3263,(R u121 Z1268 121)⟩⟩,⟨⟨Z400,Z1732,(R (R Z2563 u58 58) u178 178),Z3800⟩,⟨Z654,(R u37 Z1879 37),Z2813,Z4107⟩,⟨(R u21 Z1077 21),(R u57 Z2067 57),(R u121 Z3037 121),(R u21 Z1077 21)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2330,Z3318,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1456 21),Z2339,Z3325⟩,⟨Z405,Z1750,(R (R Z2589 u116 116) u122 122),Z3820⟩,⟨Z690,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2824,Z4115⟩,⟨(R u21 Z1085 21),(R Z2086 u33 33),(R (R Z3099 u116 116) u122 122),(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z69 65),(R u32 Z1511 32),Z2385,Z3505⟩,⟨(R u12 Z463 12),Z1783,(R Z2643 u116 116),Z3909⟩,⟨(R u32 Z793 32),(R u37 Z1960 37),(R Z2855 u117 117),Z4137⟩,⟨(R u85 Z1156 85),(R (R Z2166 u110 110) u122 122),Z3178,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1547 u96 96),(R Z2430 u79 79),Z3644⟩,⟨Z502,(R Z1814 u97 97),Z2764,Z3958⟩,⟨(R u84 Z924 84),Z2019,(R Z2907 u116 116),Z4167⟩,⟨(R u84 Z1214 84),Z2219,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u84 Z1214 84)⟩⟩,⟨⟨Z288,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2488,Z3746⟩,⟨(R (R (R Z563 u76 76) u79 79) u91 91),Z1848,Z2795,Z4040⟩,⟨(R u92 (R u84 Z1020 84) 92),Z2048,(R u121 Z2939 121),(R u92 (R u84 Z1020 84) 92)⟩,⟨Z1305,(R Z2273 u76 76),Z3296,Z1305⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1481 85),Z2343,Z3352⟩,⟨(R Z429 u137 137),Z1755,Z2600,Z3825⟩,⟨Z709,(R u37 Z1908 37),(R Z2832 u53 53),Z4121⟩,⟨(R u85 Z1112 85),(R u121 Z2102 121),(R u57 Z3112 57),(R u85 Z1112 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u32 Z1515 32),Z2394,Z3521⟩,⟨(R u12 Z471 12),(R Z1788 u33 33),Z2648,Z3915⟩,⟨(R u32 Z797 32),(R u37 Z1972 37),Z2869,Z4141⟩,⟨(R u85 Z1167 85),Z2170,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u85 Z1167 85)⟩⟩,⟨⟨Z141,(R u32 (R u27 Z1558 27) 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3651⟩,⟨(R Z506 u76 76),Z1821,Z2768,(R (R Z3969 u15 15) u79 79)⟩,⟨(R Z934 u81 81),Z2025,(R Z2911 u116 116),(R Z934 u81 81)⟩,⟨(R u84 Z1227 84),Z2250,Z3242,(R u84 Z1227 84)⟩⟩,⟨⟨(R Z298 u69 69),Z1724,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3754⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1866,Z2799,Z4046⟩,⟨(R (R u84 Z1038 84) u116 116),Z2052,(R u121 Z2943 121),(R (R u84 Z1038 84) u116 116)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2278 37),Z3304,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1490 85),Z2347,Z3446⟩,⟨(R u65 Z441 65),(R Z1763 u97 97),(R (R Z2615 u59 59) u179 179),Z3871⟩,⟨(R Z721 u110 110),(R u101 Z1932 101),Z2840,Z4125⟩,⟨(R u21 Z1131 21),Z2117,(R u121 Z3132 121),(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z103 1),Z1525,(R Z2408 u15 15),Z3545⟩,⟨(R u12 Z475 12),Z1798,Z2653,Z3944⟩,⟨Z901,(R u101 Z1995 101),(R (R Z2881 u64 64) u184 184),Z4147⟩,⟨(R u85 Z1171 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3205 u110 110) u122 122),(R u85 Z1171 85)⟩⟩,⟨⟨(R u12 Z159 12),(R u27 Z1571 27),Z2467,Z3666⟩,⟨(R u12 Z516 12),Z1830,(R Z2776 u53 53),(R (R Z3973 u15 15) u79 79)⟩,⟨(R (R Z959 u17 17) u20 20),Z2031,(R u57 Z2926 57),(R (R Z959 u17 17) u20 20)⟩,⟨(R u57 Z1245 57),Z2255,Z3260,(R u57 Z1245 57)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1728,Z2553,Z3774⟩,⟨(R (R Z642 u5 5) u15 15),(R Z1870 u116 116),Z2806,Z4104⟩,⟨(R u85 Z1062 85),Z2060,(R u121 Z3027 121),(R u85 Z1062 85)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u101 Z2316 101),(R Z3315 u96 96),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u32 Z1501 32),Z2353,Z3495⟩,⟨Z455,Z1773,Z2636,Z3901⟩,⟨(R u12 Z788 12),(R u101 Z1941 101),Z2850,Z4131⟩,⟨(R u21 Z1142 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3144 121),(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1543,Z2414,Z3613⟩,⟨Z484,Z1808,Z2661,Z3952⟩,⟨(R (R Z906 u17 17) u20 20),Z2009,Z2889,Z4162⟩,⟨(R u32 Z1196 32),Z2201,(R (R Z3210 u110 110) u122 122),(R u32 Z1196 32)⟩⟩,⟨⟨(R u84 Z179 84),(R u32 Z1620 32),(R Z2484 u110 110),Z3703⟩,⟨(R u27 Z528 27),(R (R Z1843 u44 44) u164 164),Z2791,(R (R Z3979 u15 15) u79 79)⟩,⟨Z981,Z2044,(R u121 Z2935 121),Z981⟩,⟨(R u121 Z1271 121),Z2263,Z3291,(R u121 Z1271 121)⟩⟩,⟨⟨Z401,(R Z1734 u33 33),(R (R Z2565 u58 58) u178 178),Z3810⟩,⟨(R (R Z665 u69 69) u79 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2814,Z4110⟩,⟨(R u21 Z1078 21),(R u57 Z2070 57),(R u121 Z3039 121),(R u21 Z1078 21)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z2332,Z3319,(R u92 (R u84 Z1435 84) 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
