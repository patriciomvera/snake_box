import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s2540097 : Store4 := (node (node (node (node (node (lf 155655) (lf 12953510057) (lf 1585320401457348688) (lf 3293515)) (node (lf 82814444134824463330082835) (lf 1441187619047702576) (lf 110016382146554406048989228) (lf 3539315)) (node (lf 999903581216882830) (lf 7315496973) (lf 1859795) (lf 16644472884)) (node (lf 15906218125) (lf 117112082825364) (lf 3244301) (lf 139654889193596))) (node (node (lf 13221568645) (lf 12819325107) (lf 1062975421309026468) (lf 3490135)) (node (lf 46732801122309) (lf 5704818693) (lf 69826572574823) (lf 3473791)) (node (lf 1351717) (lf 7449862223) (lf 8389615707) (lf 125357211287616)) (node (lf 11745419407) (lf 9076798002144061571222) (lf 3309861) (lf 11745419407))) (node (node (lf 11208417415) (lf 139101174472891) (lf 9076870068535266164902) (lf 3309923)) (node (lf 118209782145159) (lf 6912794631) (lf 131407143362735) (lf 139648446742556)) (node (lf 127005875314855) (lf 62128917192783) (lf 14020088513050138345532) (lf 126458065109076)) (node (lf 106114751766697) (lf 68725987057755) (lf 3391797) (lf 106114751766697))) (node (node (lf 113809185431687) (lf 11732417495893935570990) (lf 893035) (lf 3342701)) (node (lf 6241361947) (lf 745549) (lf 1085498367919587504) (lf 1376323)) (node (lf 1053944579064430754) (lf 5839151123) (lf 1148555359906676926) (lf 17046683744)) (node (lf 6863008549520194945170) (lf 69825498701915) (lf 3277119) (lf 6863008549520194945170)))) (node (node (node (lf 1597573) (lf 16711688373) (lf 15504023779) (lf 3359055)) (node (lf 12013723795) (lf 565315) (lf 132507057823917) (lf 3219847)) (node (lf 6509797393) (lf 14027432077) (lf 16712130791) (lf 116560447045686)) (node (lf 4228259887) (lf 52232641372183) (lf 3473689) (lf 4228259887))) (node (node (lf 13221666949) (lf 1548349) (lf 61029808136231) (lf 3277149)) (node (lf 1237015) (lf 97926681115943859833552900) (lf 69826572574767) (lf 98965710602256)) (node (lf 10773348923200854310916) (lf 14966989007) (lf 17114833147) (lf 131954281152576)) (node (lf 16040452239) (lf 136903762043093) (lf 3162411) (lf 16040452239))) (node (node (lf 1122313) (lf 139101174472877) (lf 7584161895) (lf 3457381)) (node (lf 172041) (lf 127008023044231) (lf 1974385) (lf 12885426211)) (node (lf 11342766245) (lf 7584096337) (lf 16980590780) (lf 138552693194836)) (node (lf 132504104607917) (lf 53332555767837) (lf 3522869) (lf 132504104607917))) (node (node (lf 927837190414786694) (lf 12953575599) (lf 1941739) (lf 3342703)) (node (lf 103364630364308) (lf 1794253) (lf 1007715) (lf 1376352)) (node (lf 7315267629) (lf 14698602707) (lf 3187075) (lf 16644882534)) (node (lf 1387141674136125460) (lf 69825364451415) (lf 3227973) (lf 1387141674136125460)))) (node (node (node (lf 1597587) (lf 136352328237236) (lf 55531981545509) (lf 3424597)) (node (lf 5704425491) (lf 1614019) (lf 139104127590605) (lf 3441021)) (node (lf 1297089473536032784) (lf 1062963875027648652) (lf 17114783959) (lf 16644489270)) (node (lf 7449468967) (lf 1540282755446259734) (lf 3244315) (lf 7449468967))) (node (node (lf 2617319431) (lf 35738221977629) (lf 13208364209916567142438) (lf 3375457)) (node (lf 5838659591) (lf 125908377182341) (lf 140203907735783) (lf 16644177936)) (node (lf 125905424130181) (lf 16040714439) (lf 17114816699) (lf 14227767363)) (node (lf 62126769446957) (lf 6376104027) (lf 3309867) (lf 62126769446957))) (node (node (lf 139273) (lf 1564735) (lf 128108608659625) (lf 3424615)) (node (lf 1270064576834273307) (lf 5436399685) (lf 62129856716849) (lf 1335392)) (node (lf 11342749833) (lf 132505178579089) (lf 69826438225983) (lf 138552827412566)) (node (lf 132504104607889) (lf 68725718556701) (lf 3473719) (lf 132504104607889))) (node (node (lf 792713258540826760) (lf 17114325179) (lf 1941613) (lf 3457393)) (node (lf 14966546575) (lf 1053962173398220994) (lf 811059) (lf 1925288)) (node (lf 7315365933) (lf 1531274456545771588) (lf 3293443) (lf 2031723)) (node (lf 12685058213) (lf 140202699612375) (lf 3424585) (lf 12685058213)))) (node (node (node (lf 4630585349) (lf 94905178124558541550665754) (lf 130307766132933) (lf 3359063)) (node (lf 3556941829) (lf 1613893) (lf 8855504637150434525356) (lf 3359103)) (node (lf 1351843) (lf 7449747535) (lf 16712016089) (lf 13087801408)) (node (lf 11879702695) (lf 119311441649815) (lf 3277089) (lf 11879702695))) (node (node (lf 11208302727) (lf 68723570810909) (lf 9076870068535266394310) (lf 3514795)) (node (lf 14429642899) (lf 5839118407) (lf 140203907735727) (lf 105563585773596)) (node (lf 56628540137479) (lf 8781650092566125265038) (lf 68726792364093) (lf 2031683)) (node (lf 97318524493969) (lf 104576584825608357357961242) (lf 3211569) (lf 97318524493969))) (node (node (lf 86321394720901) (lf 69823350956087) (lf 136905372803301) (lf 3178861)) (node (lf 14698127515) (lf 1477224662940811272) (lf 13577312605488510795824) (lf 2031779)) (node (lf 10994736881380318609442) (lf 5839167571) (lf 1720444884026638398) (lf 1925216)) (node (lf 3959873587) (lf 105181121531399715726917660) (lf 3391803) (lf 3959873587))) (node (node (lf 936845489248256136) (lf 1581121) (lf 68727060930637) (lf 3359091)) (node (lf 122056126677134) (lf 7315529805) (lf 2023651) (lf 17047027838)) (node (lf 12684992677) (lf 119311307530389) (lf 3449251) (lf 16644964464)) (node (lf 1396146124410372118) (lf 14967038159) (lf 3162443) (lf 1396146124410372118))))) (node (node (node (node (lf 9518817198302440767492) (lf 16711688375) (lf 1859683) (lf 3342667)) (node (lf 10134659219) (lf 12953575613) (lf 110016824881924623630434348) (lf 3252619)) (node (lf 237585) (lf 100344827939109294114897932) (lf 1728691) (lf 138550545711156)) (node (lf 8707709976289488437388) (lf 118761551593620) (lf 3391763) (lf 8707709976289488437388))) (node (node (lf 10000375941) (lf 12819325083) (lf 1062977070777794724) (lf 3539287)) (node (lf 117108525670547) (lf 6778560517) (lf 62129856897103) (lf 3506559)) (node (lf 29140078338053) (lf 7449731087) (lf 8389615675) (lf 126456722931776)) (node (lf 16040452263) (lf 9076770979996205891734) (lf 3211559) (lf 16040452263))) (node (node (lf 13355901063) (lf 139100906021021) (lf 1908841) (lf 3375461)) (node (lf 963870385950048390) (lf 56630687948871) (lf 8855513644349823500462) (lf 1376291)) (node (lf 127004935774343) (lf 6510223437) (lf 1711436585126035516) (lf 14227955796)) (node (lf 97318390276241) (lf 68725718605909) (lf 3424565) (lf 97318390276241))) (node (node (lf 11745239183) (lf 11732696719620923932718) (lf 909419) (lf 3211631)) (node (lf 85837127663780156267462668) (lf 12175328519692063703106) (lf 1085498367919390896) (lf 1597608)) (node (lf 3288703013) (lf 14430150867) (lf 1148553160883421374) (lf 126459138850916)) (node (lf 1482805) (lf 53332690001999) (lf 3350935) (lf 1482805)))) (node (node (node (lf 1204359) (lf 16711590057) (lf 8634112179769926238370) (lf 3457359)) (node (lf 12013756563) (lf 581699) (lf 139104396091597) (lf 3375485)) (node (lf 532497) (lf 15906480325) (lf 16712130775) (lf 12214599734)) (node (lf 7449485359) (lf 1540282755446358086) (lf 3490073) (lf 7449485359))) (node (node (lf 13221798021) (lf 35738222026805) (lf 13208364209916567371846) (lf 3293533)) (node (lf 3691175955) (lf 125908377247941) (lf 69826438291535) (lf 105562780467216)) (node (lf 99517413531813) (lf 16040730831) (lf 16980599003) (lf 16644571200)) (node (lf 8781505959783715618958) (lf 14564376788) (lf 3195179) (lf 8781505959783715618958))) (node (node (lf 1140924423) (lf 139101174472861) (lf 7584161893) (lf 3539301)) (node (lf 153933104447496) (lf 963883583311200390) (lf 62129856946257) (lf 12886237248)) (node (lf 11879653543) (lf 6510223377) (lf 139105000063164) (lf 139652204838996)) (node (lf 106114751733905) (lf 68725987057741) (lf 3359031) (lf 106114751733905))) (node (node (lf 1187857) (lf 140200686117039) (lf 1958123) (lf 3375473)) (node (lf 103364630364300) (lf 1695939) (lf 1007699) (lf 15302197348)) (node (lf 4094009381) (lf 14430134419) (lf 3195139) (lf 138553901154406)) (node (lf 1387137825643986964) (lf 69825364418639) (lf 3342661) (lf 1387137825643986964)))) (node (node (node (lf 873787397950718084) (lf 4228358203) (lf 13134568226422340206660) (lf 3473749)) (node (lf 46732801122323) (lf 1630403) (lf 139104127590573) (lf 3473789)) (node (lf 303139) (lf 1695823) (lf 16577781975) (lf 138550679928886)) (node (lf 4228243471) (lf 119311441748167) (lf 3277083) (lf 4228243471))) (node (node (lf 1543626759) (lf 68723839311925) (lf 128108608413863) (lf 3408225)) (node (lf 5838921751) (lf 954875284410613892) (lf 132507192058063) (lf 10940022812)) (node (lf 6641602578041397330052) (lf 13893165199) (lf 9372081034554964132026) (lf 786499)) (node (lf 11215908654132681342992) (lf 6241869851) (lf 3326251) (lf 11215908654132681342992))) (node (node (lf 92918464454791) (lf 35738356244535) (lf 136905372803303) (lf 3457383)) (node (lf 1270064576834265106) (lf 4765294601) (lf 13577312605488510992464) (lf 15436374118)) (node (lf 15637749897) (lf 131955422773452) (lf 1720444884832075870) (lf 15301640288)) (node (lf 3691421747) (lf 105181121531399715726983244) (lf 3506487) (lf 3691421747))) (node (node (lf 936828446616682632) (lf 12819292335) (lf 68727060930661) (lf 3482023)) (node (lf 12819030159) (lf 1679437) (lf 679987) (lf 16107503728)) (node (lf 7315234829) (lf 1531274456545771540) (lf 3326211) (lf 2031851)) (node (lf 1499191) (lf 14967070935) (lf 3457353) (lf 1499191)))) (node (node (node (lf 2483200005) (lf 12819341499) (lf 1062977070778040516) (lf 3408215)) (node (lf 5704425477) (lf 5704884293) (lf 9298240007368015970476) (lf 3383707)) (node (lf 1368227) (lf 6375989319) (lf 136905708339416) (lf 116561118134336)) (node (lf 12819243183) (lf 118211661586583) (lf 3293473) (lf 12819243183))) (node (node (lf 13355786375) (lf 95507501207548606221221916) (lf 9076870068535266394278) (lf 3539297)) (node (lf 118209782145171) (lf 6912860231) (lf 132507191861423) (lf 10469769244)) (node (lf 10846928735012479320070) (lf 1712209) (lf 1711436586065690716) (lf 2031811)) (node (lf 132503030849705) (lf 16846119067) (lf 3309873) (lf 132503030849705))) (node (node (lf 95118293082253) (lf 69823350956079) (lf 136904835899561) (lf 3195245)) (node (lf 120407060603027) (lf 1477237857080344584) (lf 13577312605488242360368) (lf 12080971828)) (node (lf 1433773) (lf 6107603027) (lf 1148555360443678942) (lf 16107044960)) (node (lf 3691405331) (lf 105181121531399715324264476) (lf 3277117) (lf 3691405331))) (node (node (lf 936845489248239752) (lf 4362592317) (lf 68727060930605) (lf 3391859)) (node (lf 122058542629014) (lf 6241755205) (lf 2023635) (lf 100067638165556)) (node (lf 15906218149) (lf 118761551708356) (lf 3514795) (lf 138554572243056)) (node (lf 1396149973036613654) (lf 17114587351) (lf 3195211) (lf 1396149973036613654))))) (node (node (node (node (lf 1106053) (lf 16711606441) (lf 6913040483) (lf 3457357)) (node (lf 10403094675) (lf 12953575601) (lf 110016824868412175078228012) (lf 3449251)) (node (lf 532509) (lf 14027432133) (lf 1126035161941164210) (lf 139650057355316)) (node (lf 1433647) (lf 1761367) (lf 3375385) (lf 1433647))) (node (node (lf 13221601413) (lf 12550824091) (lf 1892455) (lf 3359067)) (node (lf 117108525670533) (lf 55531042086981) (lf 62129856897071) (lf 3539327)) (node (lf 55528894341157) (lf 100949364644900102929432590) (lf 8523833435) (lf 12885778496)) (node (lf 12819226767) (lf 9076798002144061472918) (lf 3227943) (lf 12819226767))) (node (node (lf 13356032135) (lf 139101174472885) (lf 62129454243941) (lf 3391845)) (node (lf 188437) (lf 56630687883271) (lf 9372026984762365821102) (lf 1376419)) (node (lf 6715398561535624495238) (lf 7583965261) (lf 16980590828) (lf 131955623329876)) (node (lf 132503030833321) (lf 53332555767885) (lf 3473717) (lf 132503030833321))) (node (node (lf 13892722831) (lf 12953575611) (lf 876643) (lf 3244399)) (node (lf 103914386186381) (lf 1695949) (lf 1085498367650955440) (lf 14228455508)) (node (lf 4094042157) (lf 14698586323) (lf 9408965512754617893054) (lf 16644866148)) (node (lf 33538661720085) (lf 69825498701911) (lf 3375425) (lf 33538661720085)))) (node (node (node (lf 1335431) (lf 16711688361) (lf 1876069) (lf 3375445)) (node (lf 1220629) (lf 680003) (lf 139104396091565) (lf 3391869)) (node (lf 794641) (lf 13758931085) (lf 16712130743) (lf 125356540198966)) (node (lf 4228243495) (lf 1540282755446358038) (lf 3522841) (lf 4228243495))) (node (node (lf 7231862348606289805445) (lf 68723570860085) (lf 13208364209916567371814) (lf 3211615)) (node (lf 5838659603) (lf 117111747289221) (lf 69826438291503) (lf 9664462864)) (node (lf 125905692598437) (lf 14027448463) (lf 16980598971) (lf 138551351017536)) (node (lf 1450033) (lf 16644776150) (lf 3244331) (lf 1450033))) (node (node (lf 73735) (lf 139100905906333) (lf 132506789404901) (lf 3359079)) (node (lf 1270046982634954770) (lf 1035941177349128326) (lf 62129856946225) (lf 1597603)) (node (lf 11342766217) (lf 7583965201) (lf 16980476092) (lf 14362083414)) (node (lf 132504104607913) (lf 68725987057693) (lf 3408183) (lf 132504104607913))) (node (node (lf 26939175854089) (lf 17114341567) (lf 1925347) (lf 3408241)) (node (lf 103364630315148) (lf 1794255) (lf 1007667) (lf 15436415078)) (node (lf 3020201997) (lf 14698569875) (lf 3227907) (lf 139653412798566)) (node (lf 11363464594523139899412) (lf 12913153249393756520526) (lf 3375433) (lf 11363464594523139899412)))) (node (node (node (lf 1089541) (lf 4094124083) (lf 13134568226422340206628) (lf 3490133)) (node (lf 3557007381) (lf 1728707) (lf 130307497500845) (lf 3506557)) (node (lf 319523) (lf 5436465223) (lf 16577650871) (lf 139650191573046)) (node (lf 7449600047) (lf 122610110881991) (lf 3326235) (lf 7449600047))) (node (node (lf 4765048839) (lf 68723839311917) (lf 127008828350631) (lf 3440993)) (node (lf 47832446984211) (lf 1026932878448541828) (lf 132507192058031) (lf 11275567132)) (node (lf 1368103) (lf 16040845519) (lf 2072701) (lf 1597536)) (node (lf 11216124826914795126800) (lf 6376087635) (lf 3457327) (lf 11216124826914795126800))) (node (node (lf 92918464454789) (lf 69823350956091) (lf 132506789404841) (lf 3506535)) (node (lf 10537361555) (lf 7047012361) (lf 13577312605488510992432) (lf 1925283)) (node (lf 8560081976655523119240) (lf 114912791199888) (lf 1720444884832075838) (lf 15435874400)) (node (lf 3959857203) (lf 105180088500219139439820828) (lf 3522871) (lf 3959857203))) (node (node (lf 7674638247921714299016) (lf 17114325167) (lf 62129722662989) (lf 3506545)) (node (lf 14966841495) (lf 5436448837) (lf 1666398938913718322) (lf 2031784)) (node (lf 11879686309) (lf 1531270608053633044) (lf 3350935) (lf 17046683755)) (node (lf 1396149973036711974) (lf 17114587355) (lf 3490121) (lf 1396149973036711974)))) (node (node (node (lf 4630814725) (lf 12685107379) (lf 1062977070778040484) (lf 3424599)) (node (lf 5704687637) (lf 6778626117) (lf 9298226494919463764140) (lf 3408255)) (node (lf 1466531) (lf 7449731143) (lf 2056315) (lf 117660629778496)) (node (lf 16040468655) (lf 9076798002144061571270) (lf 3178789) (lf 16040468655))) (node (node (lf 11208351879) (lf 95509714830349899919622172) (lf 8781695141208057757862) (lf 3195235)) (node (lf 14429642887) (lf 6912925767) (lf 140203773452495) (lf 126454307012636)) (node (lf 10847144907794593103878) (lf 6510223439) (lf 1711436586065690684) (lf 117661971955796)) (node (lf 106114751783057) (lf 1126021967331868826) (lf 3326257) (lf 106114751783057))) (node (node (lf 112710479126669) (lf 69823216705591) (lf 136905372803241) (lf 3244397)) (node (lf 14698373275) (lf 1477237857751449608) (lf 13577312604388730732592) (lf 12215189558)) (node (lf 1532077) (lf 5704933395) (lf 1148555360443678910) (lf 2031712)) (node (lf 12550856883) (lf 1826911) (lf 3309885) (lf 12550856883))) (node (node (lf 1204243) (lf 4362592305) (lf 68726792429645) (lf 3473779)) (node (lf 122058542629006) (lf 7315497029) (lf 2056419) (lf 105565196386356)) (node (lf 12684992653) (lf 118761551708308) (lf 3547567) (lf 16913465468)) (node (lf 12819292327) (lf 17114587343) (lf 3244363) (lf 12819292327))))) (node (node (node (node (lf 1204357) (lf 12953493673) (lf 106993846205060452603936802) (lf 3490125)) (node (lf 10403111059) (lf 106115624304816) (lf 139104396091621) (lf 3187075)) (node (lf 794653) (lf 15906513101) (lf 17114800375) (lf 105565330604086)) (node (lf 3288719399) (lf 52232641470535) (lf 3408153) (lf 3288719399))) (node (node (lf 11074183301) (lf 16845856923) (lf 61029808365607) (lf 3178845)) (node (lf 954862087049461892) (lf 55531042021381) (lf 69826572574799) (lf 11275468816)) (node (lf 55528894275589) (lf 14027448519) (lf 8523833403) (lf 15772155968)) (node (lf 16040583343) (lf 9076798001593970114710) (lf 3309863) (lf 16040583343))) (node (node (lf 7305658333200028598407) (lf 106115557073053) (lf 7047274597) (lf 3424613)) (node (lf 188425) (lf 127008023109831) (lf 9372022478413690945710) (lf 12080930868)) (node (lf 8486322024707295297670) (lf 62128917192781) (lf 139105000063164) (lf 16644735060)) (node (lf 106114751766673) (lf 68725987057749) (lf 3506485) (lf 106114751766673))) (node (node (lf 11745222791) (lf 140200686117051) (lf 1007723) (lf 3285391)) (node (lf 86321998758028) (lf 1679555) (lf 1085497268139327664) (lf 14362673238)) (node (lf 3288702989) (lf 14295916691) (lf 3162371) (lf 139653278580836)) (node (lf 1387141674136125476) (lf 69825498701903) (lf 3408193) (lf 1387141674136125476)))) (node (node (node (lf 1597575) (lf 105565331554472) (lf 59930162520101) (lf 3391829)) (node (lf 3556941843) (lf 811075) (lf 132507057627309) (lf 3416479)) (node (lf 794689) (lf 15906480269) (lf 17114783975) (lf 12214689846)) (node (lf 3154436111) (lf 1540278906820018198) (lf 3195163) (lf 3154436111))) (node (node (lf 1105927) (lf 35738221977645) (lf 13208337187768711561254) (lf 3318163)) (node (lf 3691175943) (lf 125907840311429) (lf 110620845065368920025317422) (lf 126453501706256)) (node (lf 125906229469349) (lf 14966972615) (lf 17114816731) (lf 139650862661696)) (node (lf 62126769446959) (lf 16644776148) (lf 3260715) (lf 62126769446959))) (node (node (lf 73733) (lf 9298023808194401697964) (lf 136904835916005) (lf 3408231)) (node (lf 1270064574820999186) (lf 1035945575395639430) (lf 62129856913457) (lf 786467)) (node (lf 11879653541) (lf 132505178595473) (lf 2089087) (lf 16644751446)) (node (lf 132503030800529) (lf 68725718556749) (lf 3424567) (lf 132503030800529))) (node (node (lf 114910844559503) (lf 12819325111) (lf 2056427) (lf 3441009)) (node (lf 10403111055) (lf 1794243) (lf 811091) (lf 1376363)) (node (lf 7315234853) (lf 1744981) (lf 3252619) (lf 16107044971)) (node (lf 1387141674136010772) (lf 12913288357932669026382) (lf 3408201) (lf 1387141674136010772)))) (node (node (node (lf 2483101701) (lf 4228341787) (lf 13134550210374361710628) (lf 3539285)) (node (lf 5704491029) (lf 1859779) (lf 139104127393965) (lf 3539325)) (node (lf 811043) (lf 6376005711) (lf 16712130793) (lf 12885450816)) (node (lf 91277957943850287122137102) (lf 122610110881943) (lf 3490077) (lf 91277957943850287122137102))) (node (node (lf 10134560903) (lf 68723570810925) (lf 131407143297191) (lf 3490145)) (node (lf 47832446984199) (lf 1630279) (lf 140203907735759) (lf 98966515908636)) (node (lf 56628540203047) (lf 16040714383) (lf 68727732019261) (lf 15435874371)) (node (lf 106114751783081) (lf 6376087579) (lf 3178801) (lf 106114751783081))) (node (node (lf 9887797121270329483268) (lf 35738356211759) (lf 136904835915945) (lf 3539303)) (node (lf 12550643867) (lf 1477237857751449668) (lf 111225344864161882050265136) (lf 2031651)) (node (lf 483375) (lf 1728595) (lf 1720444884831944766) (lf 876640)) (node (lf 3557187603) (lf 105181121531399715726983196) (lf 3359035) (lf 3557187603))) (node (node (lf 936845489248256140) (lf 9371810785588751548590) (lf 62129722662957) (lf 3539313)) (node (lf 104463940632718) (lf 6241787981) (lf 2056439) (lf 16912810108)) (node (lf 15906250925) (lf 1531274456545656852) (lf 3416479) (lf 17047576702)) (node (lf 1396149973036711958) (lf 140202699579599) (lf 3539273) (lf 1396149973036711958)))) (node (node (node (lf 10000343173) (lf 12685107355) (lf 1044961022799544484) (lf 3473751)) (node (lf 46732801187861) (lf 6778691653) (lf 1957999) (lf 3441023)) (node (lf 1859747) (lf 5302181903) (lf 8523849851) (lf 12885688384)) (node (lf 12819226791) (lf 8191327264458147414166) (lf 3227941) (lf 12819226791))) (node (node (lf 13355835527) (lf 106115557187741) (lf 9076843046387410583718) (lf 3228003)) (node (lf 14429905047) (lf 5839052807) (lf 140203773452463) (lf 16644276252)) (node (lf 127005338443943) (lf 7583965263) (lf 1711436586065559612) (lf 14227865684)) (node (lf 132504104607919) (lf 53332555817045) (lf 3375413) (lf 132504104607919))) (node (node (lf 9731956871) (lf 69823216672815) (lf 1080992019110461608) (lf 3309933)) (node (lf 1286173) (lf 1477237857751433224) (lf 1085498367919587536) (lf 12886278208)) (node (lf 1532079) (lf 6107619411) (lf 1148555360443547838) (lf 16912449632)) (node (lf 12550824083) (lf 53332690034775) (lf 3211583) (lf 12550824083))) (node (node (lf 1543675923) (lf 4362575921) (lf 68726792429613) (lf 3506547)) (node (lf 122058542596238) (lf 7315628109) (lf 2056403) (lf 12080382004)) (node (lf 15906349229) (lf 972894631594852500) (lf 3383707) (lf 17047683198)) (node (lf 9076653868811560468630) (lf 6510338141) (lf 3260747) (lf 9076653868811560468630))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x155a3c1c2bd0715 0xd641c647858a3e 0x99c13581608f0f 0x9ae275855684cf) (w 0x19b43c4c68f0c89 0x1e3604e81e88f17 0xfdc1ce478f83a6 0x1a6c30c47918a22)) (q (w 0xe443cac5ed0f27 0x1e6634d85ca8f2f 0x18cc3cdc68f0d19 0x1674094479d8a76) (w 0x159e00185670ad2 0x7da2b4c4a10aa9 0x174c2ab879f89da 0x18842bc857b0d3e))) (q (q (w 0x13cc1c647a18c3a 0x1e9627f837c8f47 0x74c0fb47a78a8a 0x1eae29485448f53) (w 0x1a623d6c35906e5 0x1ec634587af8d36 0xe7e1cf84fb0749 0x14ec1d2c79b0cd9)) (q (w 0x2540f447b389a6 0x99413481608f6b 0x1ee6202842a8f6f 0x18323ddc5290a91) (w 0x13d23dec6190d36 0x179a33cc57f0cf2 0x12e40d547bf8d1e 0x1f0e34485fa8f83)))) (q (q (q (w 0x1f1634c869b0c61 0x170a3e3c7bd06e9 0x19cc30f47c98d0a 0x1e642df47cb8ca6) (w 0x1f3e347860e8f9b 0x116c39047d18c66 0x16fa3e9c6df0e56 0x18e431b47d58afe)) (q (w 0x1efe3df85c08c6f 0x18423ebc51f0aa5 0x171c0f547d98d0a 0x154a3edc6150af6) (w 0x1f7e1c587dd89d6 0x155a3f0c51f0aa9 0x1f9628f87e384b2 0x5822c7c6890b1d))) (q (q (w 0x63c0fa47e78382 0x74c0f5418f8326 0x1fa634d866a8327 0x165a3f5c4870a99) (w 0x1a3c33645978af6 0x1fbe3c584dc8fdb 0xb8c2d8862f0c01 0xc8c3ef47f182b2)) (q (w 0x8a42a4431f863e 0x5642ba85b28647 0x1f7e27884168b67 0x15623f9c52d02c1) (w 0x1a3c2e047f58942 0x1b6439d80128fef 0x1fe6245854c8e77 0x1fee30a86390b8d))))) (q (q (q (q (w 0x184a3edc7db06e9 0xdd43fec6490ce6 0x18e430a47ff882e 0x200e238854c9003) (w 0xef2326c69b0c99 0x13cc1ba48058a56 0x16c62d88158900f 0xef23f4c7e90d31)) (q (w 0xe3206dc36d01b6 0x57c0f0436d84d6 0x46c1068209028a 0x202e3e486909013) (w 0x8e429f880d83d2 0x1a42407c095079a 0x202c29f48118d0a 0x205602c80709027))) (q (q (w 0x1a2a40bc1410dcd 0x96429f81f50f32 0x9640fa48198a3e 0x20762be86969037) (w 0x12bc17187c30cc5 0x1876342861c8cc7 0x20861c5881f8d3e 0x14f2411c6850be1)) (q (w 0x156a40ec5d5103a 0x1a142e748258a52 0x15b2413c69f0b9f 0x5ec24d48298d06) (w 0x17f2415c41b083e 0x20a617180031052 0x79a3cec79d0801 0x13a420a482d83a6)))) (q (q (q (w 0x20c61f2838a905f 0x20ce307868f0bdd 0x107241ac0d90779 0x13c40fa48378922) (w 0x20ee0e981f49073 0x90e121824d02c1 0x4c24b80290621 0x35c04282f102c2)) (q (w 0x90c07680eb01b2 0x4c29580da8623 0xc4402e805905e2 0x4c013818281b7) (w 0x3ac296808502c2 0xc24037854b01da 0x90c06d8353060e 0x1a608d81a100d2))) (q (q (w 0x3fc07c822304ed 0x36e3cc85ec80df 0x104a111c5750ae5 0x183c322837109de) (w 0x77428242778aee 0x14141dd853283bb 0x3fc043839b1012 0x1002043c04501fa)) (q (w 0x1a2a188c6a30c6e 0x18e4310439b8f26 0x20ea2b9c5d30777 0x14ac282457584b2) (w 0xf2404f83728c43 0xbc424b81608c8b 0x15342a4852b0a5a 0xeac28d44978486)))))) (q (q (q (q (q (w 0x20f628f853e9013 0xb2a41fc29f0e41 0xfec19788418526 0x83436e4843808a) (w 0x1b9a423c707108b 0x8a41434849841a 0x43403c86aa9097 0x146c1ca83aa909b)) (q (w 0x21460878728909f 0x20ea429c10f0e41 0x2156345857f0b96 0x215442bc10f0df9) (w 0x11cc20e885290ab 0xf1c42a853b08e2 0x2156087870690a7 0x123c178485390a6))) (q (q (w 0xa4c27284e1064e 0x123c4298850891f 0x82c10681490296 0x9440cf814502c2) (w 0x11bc28e852f0a62 0x1424421855b0ac6 0x10cc02281350236 0x1eb2421c435086e)) (q (w 0x213c2b14853813a 0x137a427c36f03fa 0x210a26fc4e502ee 0x10dc2198509109e) (w 0x213e1ca855a9087 0x21662b183950a35 0x1c6a42dc3a90a35 0x83442d885d821e)))) (q (q (q (w 0x21640cf81fd028a 0x1c7242fc0450236 0x158c1368861821e 0xa4c42f82cb065e) (w 0x43c426485f808a 0x9b40a2814b029a 0xcbc2b1819f03fa 0xa4c1658333064e)) (q (w 0x217c1c280450236 0x21362848433086e 0x51242fc32f0595 0x158a431c1990296) (w 0x210c426485f90be 0x213629881609087 0x46c0a2820d10c1 0x4fc3734817902e))) (q (q (w 0x7e240bc045102e 0x74c1c888658ae6 0xf9436e88678166 0x21a636d86f9056e) (w 0x21a2435c3e510cd 0x21b609a82030412 0x1b7a437c47b0a79 0x205c4368871821e)) (q (w 0x21ce31c85f490db 0x1bf243ac4cd0a79 0xf94087870710ce 0x21e6087872e90ef) (w 0x82c106887790ee 0xadc40b886d0282 0x83442e4817826a 0x16362be858c90db))))) (q (q (q (q (w 0x216c43dc86d0dc9 0x210c2198509102e 0x21f614f8376902f 0x215a43fc29f06e1) (w 0x1f643484881841a 0xa6429d83771107 0x221620e841f08e2 0x1a442bc861110f9)) (q (w 0x1ca2444c3c7110f 0x14ec238847309c2 0x43c44287211112 0xf1c21a84370a3e) (w 0xdca444c433013a 0x1854445c53f09d6 0x171c2bc857b0d22 0x8cc3c7857b8b86))) (q (q (w 0x2741e388890e5e 0x524106820b1102 0x221c38645c38296 0x147c11988850a7e) (w 0x5242e187150e0e 0x5041e38435041a 0x10cc1058881013a 0x15bc2b680028b87)) (q (w 0x15be114878e8adb 0x13cc2bc861106e5 0x15ec29f81e90d22 0x210c2e186f88af3) (w 0x1ef44184611902e 0xa1a30ac35906e6 0x1a9a418c19f0332 0x221e0e88881821a)))) (q (q (q (w 0x57c0d0819f010d 0x8cc36f8203028a 0x1b9c28d83950af2 0x184428f86150de2) (w 0x46c28482b7013a 0x14d421a8433008a 0x210c40b85c3078e 0x1394183849c810f)) (q (w 0x824438461189c2 0x3ea444c6db0c2b 0x21c444488d81ae 0x21e42188170b86) (w 0x170e04e82330af1 0x14ea386c29f0e19 0x15f42ea42fd85fa 0x58240bc1f50bab))) (q (q (w 0x35c0754843827e 0x64e04e81929113 0x1b7a2bec57d0b91 0x83437545c98406) (w 0x1b6a448c721111f 0x4343554893841a 0x1d603a810f112b 0x225e276857b03d1)) (q (w 0x170e2e18233013a 0x56244cc34905ad 0x220c1b945ad8b5a 0x104a44ec53b1137) (w 0x82c36f489f89d2 0x17f62fe82e29143 0xb5a338c6730ce1 0x146a451c29f0896))))))) (q (q (q (q (q (q (w 0x1cb2427c529109e 0x83442788a5821e 0x21640fe819f028a 0x772453c0450236) (w 0x52c0b081450a5a 0x46c27284df0332 0x125c12588308333 0x43c083872f0d82)) (q (w 0x229c3c087770236 0xfd441a41dd8526 0x14240ee44978a5e 0x77616384370866) (w 0xbc40b084950839 0x51429785310292 0xe540cf81fd0ab6 0x46c149851b10b2))) (q (q (w 0x1e242f744df808a 0x1dde40381ea8d83 0x3ea418c87305ad 0x14ac06e85050442) (w 0xc1c24682f102c2 0xe4c0a5819909c2 0x1ca428d83950732 0x11408d82930e4e)) (q (w 0x10d4163813f021e 0x8342848433086e 0x1ae4034806e81bb 0x1a608781070e4e) (w 0x16240ccc6730be5 0x22e04581e08727 0x1a22f9c05b0305 0x132428d83950732)))) (q (q (q (w 0x50409f820d01ba 0x10cc02285090526 0x21c0ee854f058e 0x1a9a06ec87100d3) (w 0x67c07f41dd80a2 0x80c0a281a1114f 0x37428d83950732 0x10cc022811b0a12)) (q (w 0x124c20e406980d2 0x107c14c837481bb 0x22a608386b88343 0x83437b48ab821e) (w 0x22be08788ad8e5a 0x22ba458c0d501f5 0xdca034c08700d2 0x16fa307c5770c1e))) (q (q (w 0x21941c748b38f26 0x2136237884c916b 0xe3a45bc8490e39 0xdcc306857f0c32) (w 0x22e6294855c8aff 0x2022431c11b10c5 0x10cc284836f00d2 0xcbc412887680d3)) (q (w 0xe1415b82930596 0x4d443881410416 0x5062848437008a 0x218243bc06910b9) (w 0x146c0a088770752 0x1b9a0a0c4330a12 0x22e428d83a910d2 0x80c0a2819f0dca))))) (q (q (q (q (w 0x14240a0820d0412 0x10cc02281350236 0xdf20a0c069086e 0x13cc0fc4869811a) (w 0x82c30a4877871e 0x22ee158841e8c2b 0x172e2e5861910ed 0x1c4a034c06910f5)) (q (w 0x3a230cc75110d6 0x43c45b475181aa 0x21de02d807690d7 0x22f60f484ed0a7d) (w 0x15de2bb85c10d1a 0xe0a2e0c4730dd5 0xf9437c48bf8562 0x81437b48c18dce))) (q (q (w 0x158c13688a49187 0x230c09a86190f02 0xcbc16380870e06 0x50421b82b70a12) (w 0x216c16540878c2a 0x41c35b41418526 0x1a404381408597 0x1a628480450866)) (q (w 0x21e34a85c71179 0x1e4038830906a5 0x1c0e06c80e88c33 0x14ea042c08501f1) (w 0x89428248bd88e6 0x8dc29e4227844e 0x1f0c31648c388f6 0x87c12747c385c6)))) (q (q (q (w 0x154c3f484d4843f 0x216642c885e918b 0xa4c08d8145033e 0x10743a9485f808a) (w 0x1a2c29e847108e6 0x2cc11985cb0d36 0x1c2c3a686ff0e3e 0x123c3ad875f056e)) (q (w 0x14742978529109a 0x172e08d813508de 0x1bfa3e6c7cd03d1 0xf74385874d10ce) (w 0xadc09a85cb0ab6 0x4fc105804510c6 0x1a442f8149041a 0x14242198435086e))) (q (q (w 0x8cc406853c8b97 0x1d4c23981d3013a 0x1bfc38f873f0ebe 0x137c247875b0e16) (w 0x11bc28e852f109a 0x216c08d83fb0ab6 0x8342e582c7109e 0x218c42f820b027e)) (q (w 0x10d421980450a12 0x216221ac069086e 0xa4c284843503fa 0x7f621b8433008a) (w 0x1d82219c5090a35 0x10720fec06903fa 0xa641c144358616 0x123e1b1837e886f)))))) (q (q (q (q (q (w 0x105226fc1050d75 0xc1c27045cb89e2 0xb1c1d5480d89ca 0xe3c277842a909f) (w 0x217e1a682dc90b3 0xdca463c4a10aa5 0x1fa426d48c987a2 0x1a7a466c5531197)) (q (w 0x102421f48cf8d0a 0x191a468c509089e 0x1ef41b948119022 0x91c0b047bd8f0e) (w 0x20fc1ba48d3847e 0x226e44d853e91ab 0x25e04b851f07a2 0xb6a46bc3310989))) (q (q (w 0x12b43f846c18d82 0x13bc21748d98956 0x23763ca82da91b7 0x15fa46fc6850cdd) (w 0x13522bfc359057a 0x13a421548e18f16 0x191e342864691c7 0x1a62472c7fd0825)) (q (w 0x233c32846998faa 0x233628f88cc8fab 0x14f2329c6730ca5 0x19cc32448cf88e6) (w 0x17c646f85f08c93 0x237e09a82b7087d 0x3a246dc8db071d 0x121c2a348e781ae)))) (q (q (q (w 0x23ae01d843e91d3 0x17d631c85f505b9 0xe9629d83a509b9 0xb7a476c4fd0ab9) (w 0xd3416f48ef8532 0x88e111800291e3 0x3fa479c51f0749 0xf4429f48f580c6)) (q (w 0x23e624f855c91ef 0x135247dc4050859 0x10ba346c68d0fda 0x151a3f6c2bd080a) (w 0x19419c45478a3a 0x23fe426855c91fb 0xf601c803d00e1 0x1942480c7d50ab1))) (q (q (w 0x9040b046518d0a 0x27c46442418492 0x1ef61ac87bc8d0b 0x2132464c4190a89) (w 0x240e2b1855f0972 0x21340b082710abd 0x158427b8562920b 0x78608e81e08ac3)) (q (w 0x131a237c46f0a65 0x11ac26144c788d6 0xb3614982cc8987 0xaca14bc2970815) (w 0xa4415a42b38522 0x51608d8144856b 0xb3a0a3c11b028d 0x11ac26242cf8526))))) (q (q (q (q (w 0x126623484988817 0x127224dc4690935 0x464099446988d2 0x4ce285885a8233) (w 0x235a045c2250115 0x1184242422588d6 0x120e230848288d7 0x4ea240c4610901)) (q (w 0x45409e413b822a 0x4f614482a8822b 0x101a154c463095d 0x44c094440788ca) (w 0x121622387ec8253 0x236218fc3eb063d 0x44c2b3449d88c6 0x12be2b880028227))) (q (q (w 0x202001c56b0005 0x16a40ac40818b06 0x14ce2d58158898b 0x65a0acc5af02b1) (w 0x175c10c41978b6a 0x8662ec82188ac7 0xb8a2b3c5f905c5 0x17fc171456b8bf6)) (q (w 0x160e30082e28ae3 0xc0a171c60305c5 0x181418145a98c0e 0x16ae30483248607) (w 0xee2192c60b0649 0x18fc20343b98c4a 0x16d631e84068b5f 0x13d2203c641080d)))) (q (q (q (w 0x1a0427a45d78cf6 0x17e633f84f48bb3 0x158a27ac67d09e9 0x1a6c2d545638d36) (w 0xee634d83b88b57 0x862040c68f0101 0x1a3c2eb42198d1e 0x65e33981968baf)) (q (w 0xc92181c6730605 0x18e42c543258ce6 0x16a631c85a88b17 0x159a262c6870989) (w 0x1a2432d45678d0e 0xe34480028bf7 0x15aa299c6890a65 0x1a242da456b8d12))) (q (q (w 0x167e341859e8b6b 0x17a22d2c6830b49 0x1a0c2d745e98d06 0x56633381588b5f) (w 0x166a2b8c6670ae1 0x18bc315459b8c5e 0x12be31784ae8bff 0x16522c1c62f0b05)) (q (w 0x178c2de45958bc6 0xbae17580128b7b 0x4a14ac2950025 0xa4c00942918522) (w 0xb9e17380128527 0x4a177c2ef0025 0x1c6400945e38dc6 0x4e39a80128c03)))))))) (q (q (q (q (q (q (q (w 0xbc2008c01105e1 0x2417846038d9a 0x3e00782f08013 0xa5a178c6d50c05) (w 0x4740454297823e 0x47608b84068117 0x16ba203c1170b69 0x1b142f14117822e)) (q (w 0x16d636586008b5f 0x1cea009c6d10025 0x1dcc004800f0022 0x18062ea81f68bc7) (w 0x5fc2a446038d4a 0x15b2303c4990c0b 0xe341c88361057e 0x181e30385448c13))) (q (q (w 0x1e1a305c37b0616 0xa641c046258f42 0x66c0d280708c57 0x1054274853a8337) (w 0x20a20d2c7890f36 0xb7a317c35d06b6 0x201c0f446398692 0x1fca31ec7f70f9e)) (q (w 0x18fe2a6854902ee 0x157a2bcc8970af1 0x6f40b046418a52 0x2ac2b6465b838e) (w 0xd041a382e28ccf 0x127c1ee855a8683 0x118423184d4868f 0xfcc1b488348ce7)))) (q (q (q (w 0x196c358467b8a56 0x11aa33ec6d90ee6 0x7da33fc5830cbe 0x1a0e055868183b6) (w 0x7da343c5110c81 0x9b4343468989e6 0xfcc2f1468787f6 0x1284215468f87f2)) (q (w 0x442da469b880a 0x7d2366c009001e 0x9b414346d589da 0x1c6602d80708dc7) (w 0x2bc333473580be 0x1fb628f88ce8ccf 0x84c13181590bc1 0x201e291853e8fe7))) (q (q (w 0x20a605c80bd0e75 0x216e0c4818b0aa9 0x11842b386590905 0x61c36a885a912f) (w 0x61c0fd46d58312 0xfec39741fb8312 0x2366202841291af 0x14f2483c3630701)) (q (w 0x14f2484c47f02ca 0xcf416e490b913e 0x243e1a582de921b 0x242623f882f1211) (w 0xe7a0ffc0bf03fd 0x1c9c366491187ba 0xbd417c82768d9b 0x244615b891085eb))))) (q (q (q (q (w 0x1552332c6650551 0xd3c03b49138a4e 0xb1c19c491580ca 0xfe4032834f0966) (w 0x240c0e48286922f 0x197c240491984da 0x19a4154465f8b06 0x16c24681829237)) (q (w 0x247e1b183a6923b 0xe7a490c52d0a95 0x23fa491c8290d1e 0x23fe0e481bf04ce) (w 0x104a492c26d0ac1 0x74414348119022 0x24a624f8552924f 0x10fc21c81a302c1))) (q (q (w 0x152424684fd0a5a 0x12d4220492b8a9a 0x24be1b583a6925b 0x10ea498c0090569) (w 0x114c258855b09fa 0x156c27e84389267 0x114c49984b100d2 0x24d62ea86569267)) (q (w 0x160a49bc2751205 0xdf249cc3e707c2 0x1b3249dc3630752 0x58249ec3f307f2) (w 0x9da0e4c1c9037e 0x7da13bc3c708e6 0x14ea2f2c5e50f32 0x68c0a2493f8a42)))) (q (q (q (w 0xdda4a0c43f0872 0x11b414b49438fa2 0x11b60d384c2852f 0x1da4a2c36b0529) (w 0x9d42ae494780c6 0x17c03849498972 0x2536283851a9297 0x104a487c051121d)) (q (w 0xad24a7c29d08fa 0xa2416b49518616 0x4dc0fa49538516 0x4e40fc41f584ae) (w 0x16c42d684af0cce 0xc6418a842a92ab 0x17c02c85b4862b 0xe7218cc07900f6))) (q (q (w 0x7f421d495787e2 0x141c2a7843903fb 0x256e119853c92b3 0x10024aec3310599) (w 0x147c3d9495f8692 0x147c46249618942 0x121c2a248c58942 0x106620c860692c7)) (q (w 0x181e28784b111fd 0xe3201cc03911d5 0x23ae20086310f26 0x8cc23988110a85) (w 0x23fe03180f69023 0xe8c1d0832f0599 0x10aa4b2c50b06d6 0x1ad24b3c4a30576)))))) (q (q (q (q (q (w 0x1a421d49698496 0x102420d40698872 0xd8c1d1496b889e 0x11c419d84e292db) (w 0x138e15e83908677 0x13524b7c24b0f75 0x10240344971835a 0x154a4b9c509089e)) (q (w 0x5bc44b4975894e 0x2b40588222912f 0x25de2fe82e30c12 0x129c15c831f0b55) (w 0x10aa18fc7af0f26 0x25e61c885ab8f96 0x134a3e5c7cb085d 0x1284463897b8fd2))) (q (q (w 0x25fe283864092fb 0x2162478c05111e1 0xdd242cc7930c9a 0x111420a498191ca) (w 0x2cc1c74983880a 0x261e2048504930b 0xdf24c4c1d303d1 0x1c5a4c5c37b0052)) (q (w 0x9643d0498d821e 0x21d42aa498f87ca 0x179c34e868b0502 0x74c11985d70cf2) (w 0x96428f828f051a 0x1fee3fd81e890eb 0x156a4c8c4b90ac1 0x7a24c9c50f0962)))) (q (q (q (w 0x144c1d14995813e 0x2666125854c932f 0x15824cdc24b0a91 0x4a24cec4b707fa) (w 0x1804311499f8b3e 0x252629489488c03 0xe8a4d0c57d0c95 0xe82197c3a1065e)) (q (w 0x254a4d1c50b0752 0x21ce215865510e6 0x254e28484530a35 0x7aa4d2c44f0865) (w 0x10c1d049a78afa 0x263439949a9873a 0xea44d4498d841a 0x1e3a4d5c50b06c6))) (q (q (w 0x142c28d49ad8466 0xe9e05e83a6935f 0x1e2e209878b09a5 0x25624d8c4950231) (w 0x7c420e49b389fa 0x156c236855e83e3 0x26d611c81e888db 0x26de27b84ff1351)) (q (w 0xdf24dac1d31369 0x60424d49b986ce 0x26f6204841e9377 0x26fe194832b0ac1) (w 0x21ba4e0c05d01d5 0x9640fb486f846a 0x271605989c383a6 0x21ca4e3c3691351))))) (q (q (q (q (w 0x1284147828b0892 0x26364c686e090e7 0x1ea26cc67109b1 0x272e1a889c980ba) (w 0x1ce24e6c2cd0739 0xfcc1d0498d931a 0xda41d049cf86d2 0x274e059870693a3)) (q (w 0x25124eac7a303f1 0x144c1cf83a10592 0x6760ce840a928b 0x13823f3c1b70fcd) (w 0x153412184b50376 0x2766287843893af 0x10ec21e85131081 0x12c4287844093b7))) (q (q (w 0x97412f87f093bb 0x2786015811893bf 0x13f420e841b02f2 0x5e624387eb0a8a) (w 0x24824b3c44912cd 0x88a490c1610486 0x2124f1c0930142 0x1e8c0fb40858106)) (q (w 0x27963c987990166 0x15140bf821b02c1 0x175430b421b8a92 0x14441b4895693cf) (w 0x267e4cf85ac92af 0x130a4f4c16f0a85 0x79a261c1a9066e 0x1e6c3fb823713d2)))) (q (q (q (w 0x9641f2836c93d3 0x27b614f841693d7 0xe324f7c3dd0719 0x21941c647dd8fba) (w 0x27c628788b890cb 0x1582480c9010859 0x15524f9c49f07ba 0x27de12c89f5904e)) (q (w 0x231a4fcc30b0565 0xf942a949fb87ba 0xf1c3d649fd8a3e 0x24b609f892c8f5b) (w 0x10ec4ffc3311081 0x1b0e10686c29403 0x1262501c4b112b1 0x1b22502c30f0302))) (q (q (w 0x1b5c36786c3021e 0x1b262298a028d87 0x1b3e14c808d06fd 0x131a36bc3c70af1) (w 0x280e27084e70656 0x1fe2503c02b0565 0x11bc2824a098496 0x282e113808b01b2)) (q (w 0x45a08ec28f0239 0xa3c2034117851e 0x101e18789ba851f 0x24ca4d1c3631345) (w 0x142403449338a1e 0x26ee283855e80d3 0x24b24c3c509130d 0x111434d492d88aa))))))) (q (q (q (q (q (q (w 0x259600589648d37 0x242233fc4610cfd 0xfac18f490982c6 0x275e22a89d6863f) (w 0x10f621e84f90881 0x5e217ac2f705e9 0xcfc18f417988b2 0xefc1e282e2863f)) (q (w 0x153450280ec8883 0x283609381ea89f3 0x2752507c30b0a99 0x105a4eac7990f26) (w 0x15fa508c1eb1342 0x20e4216457f8166 0x6260c581891073 0x1014509c2bd0855))) (q (q (w 0x2b6056838c942b 0x15ae2b5862d07dd 0x104a50bc2bd071d 0x13bc14e8a1988ea) (w 0x121449a81f89437 0x2d40ed81f8890b 0xf3c17e837083b7 0x159217ec79b0f9e)) (q (w 0x64426d4a1d897e 0x13ac4ba4a1f830e 0x136c0b4867e92eb 0x1794140467f89a6) (w 0x15622f2c25903a6 0xfa42a948cb9196 0xfac3f84a218a4a 0x1e32511c6c307d2)))) (q (q (q (w 0x14041c0478d83aa 0x1276361849c944b 0x18ba001c6c30005 0x1b0c111462f8d86) (w 0x15b6361856c8447 0x16c2257c6c3095d 0x1b0c2d945b18d86 0x16b636185ac8b67)) (q (w 0x14ca262c6c30989 0x1b0c0ac45338d86 0x1826361860882b3 0x1fca3f8c6c30fe1) (w 0x1b0c33347f38d86 0x255636189548ccf 0x277a4bbc6c312ed 0x1b0c4f149df8d86))) (q (q (w 0x1b0e361899e93c7 0x169e25785a70229 0x4a24cfc5710c51 0xd243bc459d8b3a) (w 0x16b42d2813a944f 0x28a61a488ca8277 0x1db2515c34909b5 0x4a516c5070a12)) (q (w 0x1d640088009001e 0x28c611182e2945f 0x12b412f89f51075 0x11f43f849f5826e) (w 0x6040bf80ec9467 0x210e08d884282ff 0xf52360c6c10825 0x44a1eac5670c4e))))) (q (q (q (q (w 0x6e0f381e90036 0x144c0a182c9087d 0xf8c1ef85fc8227 0x8c61188994946b) (w 0x7da4cac29b1461 0x1072518c1d30166 0x113421d4a37940e 0xe9e16483a69473)) (q (w 0xdda51dc51f0ad1 0x7842824a3d8532 0x29062c680ca947f 0x284a521c47b0fe1) (w 0x141c2ae4a4589e2 0x1bc41068772948f 0x1dce287855c8de3 0xe42524c0b313a9))) (q (q (w 0x48420e4a4b8166 0x10744f0841a949b 0x293e1b085d693c3 0x261208bc1170bad) (w 0x5ac29946898d12 0x43c3934a518b46 0x3a2378c7590de2 0xa02011c0eb0046)) (q (w 0xf1c2e147278f7e 0x1efe4d489cc8eb3 0x236e16280b711b5 0x26a629083c30a75) (w 0x26024e6c4a50fe1 0x260604e829f06b2 0x7a40fb807f0035 0x21bc467813903a6)))) (q (q (q (w 0x175428f82330aea 0x1a743cd86a50afa 0x284a03fc2591476 0x1874328878309de) (w 0x294e1f289fd0d3e 0x29561a483e50801 0x180e3d087a30c05 0x1e8e12c80b30fca)) (q (w 0x21fe29d888310fd 0x284a410c821118d 0x208434f84ef0ca2 0x208615e84a1118e) (w 0xb32441c09d0af1 0xa7c1ba4a13807e 0x292e1f28a4a94af 0x29661f384ab0aa5))) (q (q (w 0x296e04e829f0c79 0x2976291822d0a79 0x134a52fc51f118d 0x168a530c4db02d2) (w 0xbdc26e4a638a66 0xc5c18d82d694cb 0x298e531811494cf 0x95612d82550b61)) (q (w 0x1284534c8e30ad1 0xbf61ac82fc94d7 0x22fa536c5a30229 0x4d421848bf814a) (w 0x29c601280ec94df 0x136a539c4e90859 0x4e446d4a75832a 0x6340ca842c91b7)))))) (q (q (q (q (q (w 0x29e6050856c94ef 0xc5e190831709b5 0x18a62b8862907b1 0x98a23fc47f0a79) (w 0x14742a942638bbe 0x29f6269876e94f7 0x32a53fc2590aa9 0x3da169c38f05a6)) (q (w 0xb4c1ba4a8181ae 0xafc11142d386b2 0x5642ed4a8385c6 0x91c48145db847a) (w 0xbf417149039232 0x24661f483eb0a3e 0x110223fc23508fd 0x119433c4a858446))) (q (q (w 0x14941714a8788ce 0x11e02f80469513 0x1134258840913b1 0x189c15c856693b3) (w 0x11aa1ecc2fb07b2 0xbfc532456785fe 0xc5e18b83b10c52 0x143c20484b11471)) (q (w 0x2d605a86808c4f 0x99a314c4930231 0x1bc40b042678de2 0x1a0637887b682c3) (w 0x90a308c6f10c21 0x1bc441542438de2 0x20ae37888d28f6f 0x2412120c6f10481)))) (q (q (q (w 0x1bc400448d38de2 0x18fe378863e8013 0x3a32dc6f10cb5 0x1bc4008400f8de2) (w 0x2416378892a8023 0x722495c6f11261 0x1bc430341c98de2 0x86e378821a8c0f)) (q (w 0x275a3f3c6f10fcd 0x1bc449049318de2 0x1bc637888429243 0xe3a421c9df0ad5) (w 0x12e441549d7856e 0x9b40e685610dc6 0x12e02582dc9473 0x299600480110b5d))) (q (q (w 0x5824c8c2751321 0x27437d4a8b84ea 0x2a3611985428df7 0x26f2547c4ed03cd) (w 0x8bc2d849bd88a2 0x27437f4a918456 0x2dc15f838e9527 0x105e2028416952b)) (q (w 0x287628782751439 0x15aa097c12f1379 0x2a5e1d883c7079e 0x58254cc06300e1) (w 0x3b4074805b01ae 0x9bc0b040e98486 0x127c3dc426f84e6 0xfd41fe86cc84e7))))) (q (q (q (q (w 0x2a7608a883a9537 0x2a7e1fa83fd145d 0x20ac06b87e7050d 0x29960078a648fcf) (w 0x239e12188e702c1 0x2d4550c18d0229 0x1f3c52b40b583b6 0xa24150899483b7)) (q (w 0x265617b82d68513 0x79a551c4a90aa9 0x22340b0416f82de 0x216c1404aa584de) (w 0x2aa625484d4954f 0x2aae29985df04c1 0xa1a556c16b0251 0x280421f4aaf8392))) (q (q (w 0x89421d4a0188ae 0x2ace26180fc9563 0x1ac206ec12d01b9 0xdc0614ab580a2) (w 0x30e25a843a806f 0x261255bc1cb0d61 0x263c3c347cb8f96 0x4343584ab987ca)) (q (w 0x2af61dd82d29577 0x17342e987cf0b16 0xa3e1478a6c957f 0x238a39ac0530e69) (w 0x124c0b048e38942 0x227e44f88bc94db 0x2b0622b84bf12b1 0xdd430687931309)))) (q (q (q (w 0x2b0e1ac829f057a 0x7da554c85b1551 0x29043114ac58b9a 0x107401489f89483) (w 0x1240654029883e 0x4c01784ae93f3 0x1cd60e18734958f 0xdc2521c4791485)) (q (w 0x9b44dd437191ca 0x6460c8855491cb 0x1cac087820b0eb9 0x23724ddc20b040e) (w 0x169a46eca95057e 0xacc3db4a958062 0x86e0d3821a9593 0x141c294897f104a))) (q (q (w 0x43c4dd86fe9597 0x2b36380820d0dfa 0x24dc46949bb9376 0xdc614f8370926f) (w 0x20ac12384b90c21 0x58437880c28973 0x7da567c4fd0a5a 0x187c2ea8653148a)) (q (w 0x2a9a522ca170c46 0x134065425b84b6 0x2b4624f843c954f 0x278a569c7c90cdd) (w 0x160c0f4811d11b6 0x175c17e86530776 0xfac1f487f71232 0x18942e685d10ba6))))))))) (q (q (q (q (q (q (q (q (w 0xd6428f825903ee 0xb4a08ec1d30466 0x171c3c9858b1002 0x2cc3c782d38b7e) (w 0x103c29e42fd813a 0x1fdc3cd85d703ce 0x175e2f788a2881f 0x22d2451c31b152d)) (q (w 0x236e15f88dd0062 0x7e246ec10f0ebd 0x83438f4919826a 0x1fce0c687f293c7) (w 0x2b565188a9783f2 0x227256bc2050e0d 0xd6428f89fd0996 0x166c2d84ad9878e))) (q (q (w 0x18cc56c840095b7 0xdcc30687cf0f5e 0x16aa56cc3c706b2 0x208415e878309d2) (w 0x1e0e1f28ad88b57 0x4740fb840f0b99 0x74c28f823306b2 0x9c4446411d84b2)) (q (w 0x22363ac875c881f 0x2b663be89bb0e56 0x1f461b987d10801 0x14ec200849f0675) (w 0xcee28f83e513fa 0x1b8c56ec56f0e21 0x185c2be81cd0402 0x200434a833b0efe)))) (q (q (q (w 0x18343d787cf0c66 0xf1c1ac809d06e6 0x1df44dd81cd0eba 0x1f9c07e433b95b2) (w 0x80456e82868fcf 0x434358826d0396 0xdcc3bf86170afa 0x1de43ae83c70f06)) (q (w 0xd6456c809d0676 0x81419dc77d1376 0x476059811c8f07 0xdca0bec17d01cd) (w 0x20044c287871146 0x228e2df85c70f26 0x228a56cc0d901cd 0x28c2451c0b306b2))) (q (q (w 0x2b7617e8abf04f6 0x1c2c08e88a30f1d 0x26ec119809d0eb2 0x1fca08ec783131a) (w 0x28c40fc88a3846e 0x20041f285d5010e 0x2cc1b987bd0c2e 0x1c7c0e983c7013a)) (q (w 0xd643c1811d0e0e 0x22943af40879376 0x14245004087810e 0xcec1068086823b) (w 0xcee3ea87f4810f 0x134a3c1c2b715a1 0xf641c747d58be2 0xeec118837506e6))))) (q (q (q (q (w 0x17342e987f70f9e 0x8c60e9835903ee 0x1e1a1ecc06302c1 0xb1445a46018c02) (w 0x9d445c4a018272 0x8c2568c50f097e 0x18fa118c3e904b2 0x41c35f4adf836e)) (q (w 0x2b8e087875c95c3 0x188c572c57d0f1d 0x74c3c3860104f6 0x944425427b8166) (w 0x2b9e0b585da9097 0x6dc3f34ae98426 0x92c51c82870986 0x9b4320850f0ac2))) (q (q (w 0x1b641ee83e50efe 0x94455b82868987 0x92c2618601021a 0x74c05981070d7e) (w 0x1cac3ae82010e22 0x21e04389bb15c6 0x3aa1a5c34b05b9 0x183c2e647e781aa)) (q (w 0x28e633584d28c1f 0x24b649682431209 0x1c2a2d5c4a10b55 0x43c0438ab7840a) (w 0x2bae1218548810f 0x2b72191c32303d1 0x26ec04380b3013a 0x152424e8a7a810f)))) (q (q (q (w 0x1e3c0c9822902d6 0x188c1dd857d0d46 0xe3412e83bf078a 0xd641f286010f7a) (w 0x15ba24ec1d3013a 0xe3431185490afa 0xffc307456f86b2 0xf742af82511462)) (q (w 0xd6429485070ade 0x24a4034460f813a 0x4840d049298d46 0x15240c987cf09fa) (w 0x1c843e982d30c36 0x2741ac8ac3142e 0x1c1c4e982fd0452 0x6864dd820d040a))) (q (q (w 0x97412f8a510229 0x15f451881f90326 0x235446d86170baa 0x2741ac840d053e) (w 0xaca08ac2fd03a6 0x26f441b811d000a 0x64c0fc8121026a 0xb4c55f840911b7)) (q (w 0x1c8c22b81150e42 0x2741c2836f0342 0x81438381d313a6 0x157a08ac9bb041a) (w 0xf740d0c55b0436 0x14a4283856f0437 0x1c1c4e981150e5e 0x26ec10682050d96)))))) (q (q (q (q (q (w 0x26f605b8a00822b 0x1902500c2290fd5 0x1576294855d066a 0x28aa320c9ff1281) (w 0xeec49449ff8ce2 0x15bc3c384fd0a3a 0x1baa494c3e50166 0x1f3c0c983750822)) (q (w 0x186c1dd85f90afa 0x15bc3c3851d0c46 0x2741ac80b303a6 0x113c36d86dd0823) (w 0xeac28d82090406 0xf9408a838506de 0x92c32d828694a3 0x94435e86af0da6))) (q (q (w 0x41c086849d0a5a 0x2cc4c6856f0c4a 0x45436e462587ca 0x1abe1018a510c4a) (w 0x1abc35ec2090db5 0x29043c346af822a 0x97c14785f88da7 0x103428e83bb0062)) (q (w 0x1e1c36988650c02 0x2741ac84110ade 0x1ba2018c1d30166 0x1b72147c1150d5e) (w 0xb4c19144118c4a 0x27436e80b303a6 0xa3c28684f7022a 0x183a147c1150d7a)))) (q (q (q (w 0x80c36e43238166 0x183e37c83230a1b 0x45435e828f022a 0x45436f81150dd2) (w 0x1c9410686ee822b 0xc436e4115822a 0xc61f28203041a 0x83401884250821)) (q (w 0x83410486db0406 0x83436d820d0c1e 0x112439140318412 0x104601886de851f) (w 0x104410289290e0d 0xc439181150886 0x189656b86de8c1f 0x81438389d30939))) (q (q (w 0x183c01887170822 0x127645086fc8823 0x1892208c0310822 0x1044397849d0646) (w 0xb544c240318062 0x18342c687930196 0x83437443238c2e 0x2352018c0310823)) (q (w 0x1c1c4e9809d0646 0x1b7c10582050dfa 0x236a191c359081a 0xe141b78abf05a6) (w 0x274c0e9809d0812 0x82c10286fd0e0e 0x110c19187210dbe 0xbf2169c031022a))))) (q (q (q (q (w 0x81437e87071402 0x112436f87290416 0xc8c39082d30e46 0x582018c1150062) (w 0x18a420f406780ce 0x112c3bc41158836 0x81c37a42d38eca 0x127656f82868647)) (q (w 0x10ea307c4bf13e1 0x18cc2004629897e 0x1af6558843e8d5f 0x1272369c3e50eb9) (w 0x74c369860104a2 0x1b6410087110166 0x1d742618ae08c03 0x924133860e8987))) (q (q (w 0xbf438842418482 0x2cc2b742498402 0x8a412442678986 0x91601882450e02) (w 0x1e3a124c681155d 0x180217ec193155a 0x1c0437a8031048a 0xc437a82070062)) (q (w 0x8041338710848b 0xc8c29487010dea 0x91612280310efe 0x143c0b086f10c51) (w 0xc8e24584e684cf 0xc601882450e55 0x12d425982f102c1 0x13f4295852d00d2)))) (q (q (q (w 0x582122c48b091a 0x1408c44b3891a 0x27840ba841c8987 0x15be09a878282eb) (w 0x281a138c2711515 0x13f420d841d141e 0x180622c848711d2 0x29b2307c8e11305)) (q (w 0x12442a246298a5a 0x228627e89e08da7 0x23562a48ad10485 0x90c2a486290a99) (w 0x45615981148c53 0x43c37448db800a 0xc2474c03111c3 0x128c4e64929821e))) (q (q (w 0x96439381e8939b 0x112c50d472783a6 0x18be146862e93a7 0x290a122c4530489) (w 0x118c4e649f188c2 0x62609b8188939b 0x2082481c26d1205 0x405a48218892)) (q (w 0x2d622485aa8003 0xc5a2d5c4450c1d 0x115449643178ce6 0x19ce2238a148c1f) (w 0x205a25cc24b0971 0x1fd448086a509e2 0x43c3b048178942 0x141c294821a9203))))))) (q (q (q (q (q (q (w 0x1bfc3b086d104f6 0x12ca10dc0311252 0x90c2a4854d0a5a 0x24b615984228967) (w 0x175423384650bb1 0x74c13d8a310462 0x2ae44c6825906b2 0x110c40442318166)) (q (w 0x1c543878507010e 0x814018838506de 0x1c2a043c8e90436 0x26ea10dc2051252) (w 0xc429a821b0462 0x23a410588e9010e 0x21c5718030810f 0x21e27e854a8063))) (q (q (w 0x86e13788f51549 0x1fc2118c935085d 0x13c445a427b8a4a 0x2562217c0b30f96) (w 0x1196204844f097a 0xc404e89bb11d1 0x13c624589308063 0x23522ecc0a91385)) (q (w 0x28c4dc47158a52 0x23842e486dc8f97 0x90612087ba8b93 0xac445d80270705) (w 0xa1c0de863e8f77 0x20262e486f48c7f 0x181629486050f55 0x23a602c80a501d9)))) (q (q (q (w 0x19407f832900f1 0x24a6087872a91eb 0x1d724dcc809040a 0x26e640489b9040a) (w 0x1c2a122c2450a91 0x10f24dcc9b910aa 0x83438849bb9082 0x202640489b90402)) (q (w 0x26e620481311175 0x11d414e83450b51 0x283415187de8b53 0x274c2fe47df824e) (w 0x28061c6860906be 0x169a0eac1d503d1 0x15bc3ee4a0786c2 0x283e52589d50adf))) (q (q (w 0x248406b89c10931 0x12660e181b902c2 0x23423a8c0a30ea1 0x6e424c84091562) (w 0x73c22b850902aa 0x4c24cc14302aa 0x8a409088e90ea2 0x115c36881e903d6)) (q (w 0x1d7435686bb0fee 0x270c08781050b9a 0x32c024854f03a6 0x12642da49c18166) (w 0x8a409088e90ea2 0x115c36581e903d6 0xe3412f8a068933 0x26343c989e513aa))))) (q (q (q (q (w 0x16fc24c4a078166 0x1aac1f288ab140e 0x10944e0872b0e3e 0x32c024854f03a6) (w 0x217439f44998166 0x13402780510932 0x126605980310196 0xf9452587830fb9)) (q (w 0x4d4395871f08ae 0x1e4c3d781f91386 0x2cc24c85850f32 0x1d8224cc80903a6) (w 0x43c35d86d10e2a 0x7cc1084783820a 0x1e0e24c87828423 0x14a436588d51155))) (q (q (w 0x12643c1871f0e5e 0x1e4c3d78a0e8933 0x155a3c1c3e50166 0x127246ac5d50d4a) (w 0x1d4439d87350d02 0x1afc358824b11d2 0x1d1c36c8107021a 0x1d7224ec75d0062)) (q (w 0x83424e473b820e 0x83a24ccacd0932 0x127624c880903e6 0x28c24e0c4990de9) (w 0x18fc28e825111aa 0x1a9c35a824b0a92 0x2cc0658051020e 0x281a507c3e50d8a)))) (q (q (q (w 0x113c01a86eb0fbe 0x1e0c4ea8a4b0886 0x16143fb87890f26 0x10941f28a0f0b0e) (w 0x41c35a47df8166 0x1be450ac96f141f 0x126437487df1437 0x1b6c4e0849d1012)) (q (w 0x6c439344998932 0x3c420422f845e 0xaac21f843b0662 0x14b429583810de2) (w 0x114420484f709fe 0x14ac4958380893b 0x4414846db89fe 0xac415582f1001e))) (q (q (w 0x4414a83808fbf 0xbc400780091256 0x2026494875c85e3 0x2a0a494c2991449) (w 0x24ae16f82dd053a 0xa2e145828d0715 0x1f74304831d0cc9 0x2804390428d8722)) (q (w 0x13e4249849c863b 0x1bd224ec9990a92 0x199638882018402 0x65413549c19012) (w 0xa3614687dd071a 0x20d629583651069 0x27024f5c0b313d5 0x92c24e42118422)))))) (q (q (q (q (q (w 0x281c01a8a4a893b 0xf94059879313aa 0x1d1c1c2849c9383 0x23435f86f50062) (w 0x127624c80950422 0x13fc1c08a7112a1 0x92c4cc87eb0a92 0x25424e87470d7e)) (q (w 0x84424c808d0062 0x215224ec7010423 0x12741068ab7040a 0xad40028140940f) (w 0x121c2728a25064e 0x30e0dd80c30916 0x21c20a0ca070dd1 0x12742868141140e))) (q (q (w 0xadc4684141940e 0x1d5c49582dd0ea6 0x234427589d6856b 0x112c26787530aaa) (w 0x134448987f0899f 0x6c426782b5068a 0xad61f583e90eae 0x2a444748751158d)) (q (w 0xad2267c7570452 0x4fc26785e50192 0x42c35680e9030a 0x26340478099011a) (w 0x66404a86bb0da2 0x1754352836d0ba2 0x9644e185d30776 0x1ba4059820d0e3e)))) (q (q (q (w 0x1d6c24c849d0282 0xae4468831c856b 0x26340598a4b056e 0xb6218ec72507ca) (w 0xbc15f811d1252 0x188c2ea81f90b4e 0x3a40c2813f063a 0x22ac08786cb0d56)) (q (w 0x2341c283490192 0x17b4106898d0166 0x10944e0810d0c86 0x74c047809910a2) (w 0x209c1b6431d841a 0xf9412c89c3131e 0xc7405986df06db 0x13043628628899f))) (q (q (w 0xe0427c89730fbe 0x92c2a484ff0a56 0xc7404a808d0d6a 0x1ebc146431d899e) (w 0xc7415a428d8f26 0xad60a08499093a 0x24c4307813f0185 0x12cc25a84530a12)) (q (w 0x139419386da8187 0x92c0df8549120a 0x30c10781791412 0x1aec36884b3096a) (w 0x1ae20dfc4530a12 0x30e10686cb0186 0x1ad412582451331 0x6fc1b680c3041e))))) (q (q (q (q (w 0x25424e808d056a 0x50405981f30932 0x30c018873e8187 0x91610686e4837f) (w 0x6fc1b682b58e36 0x30c0a080b3093a 0x9a431f40c38062 0x1bf4354824b01d2)) (q (w 0x1b1c35b810f021a 0x1bfc083808d0dfe 0x1cba061c0c30932 0x50637c820d1202) (w 0x1c520dfc0c30422 0x22aa18ec6bb0da2 0x127604a86b30482 0x46c08f811d0d89))) (q (q (w 0xe1424e8715001a 0x12640df8095063a 0x1c54165400d8422 0x3437f87050d8e) (w 0xd3402540c38186 0xfa41af838c8097 0x1ce02f80728237 0x246a08ec08d0c55)) (q (w 0x1234124411f8b66 0x6fe2a4854d0a5a 0x1f02108c36506f5 0xd94282424980c6) (w 0x92c36281be8597 0x13bc118431d941e 0x10fa118c8b503f2 0x13cc118448d9232)))) (q (q (q (w 0x13fc1bd4231885e 0x6fe12581be885f 0xce224cc26d1339 0x2cc1184339859e) (w 0x12763e68a308463 0x1fac0bc84fd03e1 0x7c622c848712c6 0x84629588c90421)) (q (w 0x12d637984490dd9 0x3fa147c28f0e51 0x13ac05a403f807e 0x10bc2a440b59042) (w 0x154c0ca82a8885f 0x133e15c8a008553 0x1346230846314f9 0x123615b83890919))) (q (q (w 0x88e04c808f0445 0xe1e27783870855 0x13e618383050835 0xd9424b452b86a6) (w 0x2b61b080ac86cb 0x1ca224bc4cf0721 0x133e1f28723016a 0x230437980b50df1)) (q (w 0x183e1c286e90dda 0x183a315ca150dbd 0x1ba436f862b063a 0x1ba218ec6e9021e) (w 0x24d40fb460f8c2a 0x30a30ac4f3070e 0xc7618e86f50c1e 0x18ae293825d0aad)))))))) (q (q (q (q (q (q (q (w 0x9de225829f04ed 0x13463b7834909a1 0x1c3c3b882050ddd 0x1aa63cd85428c7f) (w 0x51202bc30100ad 0xc0621d8439008a 0xf440f4880b0a81 0x2af22a0c239013e)) (q (w 0x1a12359c58b1002 0x802342c09f0ff6 0x1e2446c42018406 0x1b1e14f88d88d6f) (w 0x1b6e37280310dcd 0x156237ec5111049 0x8c2382c3e7094e 0x552162c139058a))) (q (q (w 0x1c3e098841f0042 0x1424204844f0871 0x276402286268e2b 0x189e3ef837a808b) (w 0xe723b7c455159d 0x16ba14ac293052a 0x198423547c1841a 0xf9405a446b8b66)) (q (w 0x107e227841e8f9b 0x1fae291852113e1 0x1e4c42c83470721 0x12760e9849c868f) (w 0xfb217dc2fb1329 0xaec16b43ed8f86 0x24c53c42d7862a 0x4e416084308127)))) (q (q (q (w 0x1f0e1ae8372862b 0xe423fdc3270599 0x83436248218572 0x1b6636c810f0d96) (w 0x23261e382770d5d 0x23406488ef120d 0x14cc2dc81b291df 0x23261a488c8920b)) (q (w 0x244a48cc9430801 0xf0449f491b84ba 0x1e242e58a0c9253 0x26122e5c1270fee) (w 0x1b6436848b39166 0x1a4432386c68db3 0xc34182807a9263 0x2fc10d49358566))) (q (q (w 0xbbc0878a2e8437 0x24fe36c82e705d6 0x1fc2168c2d10825 0x26c257494392ce) (w 0x68c20540918122 0xdfa04dc43f0872 0x1f04366437f8752 0xbbc17585e3127e)) (q (w 0xa22173c6d905ce 0xddc065835d009a 0xffc3e7858b06e6 0x2743d485cd0ba6) (w 0xbbe27588bc85d7 0x2a3a21fc3fb11c9 0x1f064618237024a 0x175a49fc45b0f6d))))) (q (q (q (q (w 0x1fc213bc34904ee 0x13ac1c745d79552 0xb2e29782ca871f 0xdc627584e906e1) (w 0xb04317498f8a76 0xa7c16f82db05ea 0x2656047800285eb 0x22ce1ac88b30f1d)) (q (w 0x7b427684f31135 0x8e4342457b8af6 0xc2c20c851a8d0b 0xe0c3d384fb09fe) (w 0xcb4038430b86fa 0xe3c29d432d80f6 0x13ee106872e8833 0x13b446747a78df2))) (q (q (w 0x19242be869303ce 0x226e23989830c96 0x102a1bfc36306fd 0x8e40f7498382b6) (w 0x87c076499d812a 0x102420f421f81ce 0x27061f987de883f 0x5960b2816303dd)) (q (w 0x102451681fd0e29 0x292446f839083df 0x21fa0fec0b30f26 0xd44191437186e2) (w 0x2f405c82948647 0x25444cc4295928a 0xea41b1837b1316 0x175432888388e2b)))) (q (q (q (w 0x191c16887b89073 0x101434586910c9a 0x18c43d788c685a3 0x1ef61f287bc8f73) (w 0x21fe239844511b1 0x1a2380c8930e01 0x240a449c50711da 0x20e434f48d987f6)) (q (w 0x263a41cc5550d4a 0x180c3c248df9262 0x23b606c80fc8c07 0x180a498c2b91495) (w 0x1f5a4a2c3e50166 0x271c166498f893e 0x1342b6495792ae 0x11442049c7809e))) (q (q (w 0x2acc2b2404593b2 0xea41b1839c9083 0x1c0442b49d78a16 0x19343d78a688e03) (w 0xadc21548578942 0x28061ab84ef073a 0x1bf23cfc79f14fd 0x155a37ec4b707ee)) (q (w 0xcf420042a98552 0x1144089433d87ce 0xb244cb41138812 0x1ade35b866c8aaf) (w 0xa4a37fc7010dfd 0x275c4d589a30106 0xa4e05e85568107 0x1da077c0ef00e1)))))) (q (q (q (q (q (w 0x20ac444455780be 0x241a0dec1bd0cb6 0x14a40d047018562 0x262c041893a8343) (w 0x242a444c3630752 0x102a4cbc7890f36 0x1adc26a41a7834e 0x37235bc4a1088a)) (q (w 0xaca06ec40908a2 0x160a012c025061a 0x14fc1f5825505fe 0x28843eb85550a7a) (w 0x16fc2be87af0d2e 0x2644ca49ab8a3e 0x196c1328a80932b 0xadc53781fe940f))) (q (q (w 0x2fc1d0839f0a06 0x7fe2778a10817f 0xb861ed82e107ad 0x1bd21ebc3690c41) (w 0x3a1edc451089e 0x106a165c4bd0596 0x288624a86218fbe 0x1f7c31089b1083d)) (q (w 0x25aa4d8c44f0812 0x7ba516c30f061a 0x2a840fc41ef889e 0x5a429e4a4183ee) (w 0x1f5a11ac2350502 0x3f20cac785032a 0x11444dc4a4381ae 0x15e0b9805688a3)))) (q (q (q (w 0x1fa0b9c42503dd 0x1184235407f90ea 0x11ae27b876e83df 0x47a14ac5130529) (w 0xa2c304411f88c6 0xb4622382d089ef 0x87a145c28b092d 0xb9a0bfc40702fe)) (q (w 0xfa415444978012 0x1826544866905c6 0x1dbe29083b10a7d 0x191c26e81630829) (w 0x13bc34986710d22 0x105628f88bc82c7 0x7da3dac2390f69 0x210a10ac2150426))) (q (q (w 0x2614518838d0636 0xe3605987990f26 0x32a0f7c1ef09a5 0x1f1c50b43938726) (w 0x83439647c786b2 0x96430a8a449087 0x1754350879e8c2b 0x1e7e12c86570ca6)) (q (w 0x36629780d91081 0x157a420c4b11125 0x87a43ac52f07ea 0x25ac20e8025025a) (w 0x210a449c40902fe 0x26e637b877d11ba 0xdcc1ad835d0511 0xbfc3174a4586ee))))) (q (q (q (q (w 0x294614f837714ae 0x6060c0830f08d1 0x253a187c3e50329 0x11a623983450fde) (w 0x1e8a3f7c2b91219 0x1e4c344490d87ca 0x20c1be46898f32 0xb5c17a494f86c6)) (q (w 0x29a6232804485eb 0x198417184811351 0x198601281828903 0x61e0c3818b0861) (w 0xf2c20082f90a75 0x10c612b84c485f3 0x2a9a4d4c04f05bd 0x5a44824a6d815e))) (q (q (w 0x284a0b4c4d309b6 0x27c4da43338666 0x81e10386fe813f 0xa2e3c487930515) (w 0x26d641581bd1531 0x39607288ff1055 0x256c19084cd0cbd 0x1a5c3c285550502)) (q (w 0x1fdc2be87af0bce 0xcf452242818b7e 0x23fe134882a8cbf 0x25d6135897513bd) (w 0x22743e784cb0d5d 0x290a265c3c706e6 0x71e32d81c70d02 0x135a357c8e3118d)))) (q (q (q (w 0x1bac37b834908e6 0x10a452544d78de6 0x238e1e383728853 0x284e05280a305cd) (w 0x1fca36bc09d0dad 0x8dc3de81f9150e 0x74c4c480b31462 0x15f42ea8359078e)) (q (w 0x2743d6860d0c2e 0x9a42448a028f7b 0x5ca142c2850d02 0x4cc37341738962) (w 0x1ef43724a038dca 0x290e37486e70dba 0x12b409b8189032d 0x65a0c4c25f031e))) (q (q (w 0x63c25681370daa 0x634573418f84be 0x65e0fc81f7042a 0xb9a0ebc1d7149d) (w 0x1fc205dc0c10176 0x92c49340c194ba 0x12b61068854842b 0x126a36ac10f0e15)) (q (w 0x102420f841d0556 0xf5a155c119089e 0x11ac4b1485583c2 0x10c07f446b81ba) (w 0x12b6256870a949f 0x102a419c83306ed 0xacc172830509ce 0x5d44f0802b02b6))))))) (q (q (q (q (q (q (w 0x12b436e402b8836 0x12b6115878c8567 0x1e3622784090f75 0x6e0f4808f0035) (w 0x1dee3bd87590e89 0x1eb23ddc32b06a5 0x288436647ad813a 0x27f2297c84d0a5e)) (q (w 0xabc0044a218f5e 0xabe276895a8013 0x1722537c80b12b5 0xb9a159c2b3040a) (w 0xdc22e4c8e90ea2 0xd641b8c4730896 0x172c2f7863894f3 0x112c02782a30132))) (q (q (w 0x172e1e38a788547 0xadc1ee83570739 0xf1c13b88c906e2 0x1bec386837484ef) (w 0xc2618487ba8df7 0x27f2386c3c706e1 0x1a5448547bb92f6 0x232630988010c92)) (q (w 0x13cc2758a6f03d1 0x232452b4a6f8466 0x2326239844b053e 0x2322157c2af03d1) (w 0x11cc119809d14de 0x24ae3f7892a9193 0x27430684cb1441 0x147c1f283590f5a)))) (q (q (q (w 0x1c2c10286e88997 0x12c427e87728f5b 0x52c40647738d92 0x1d643de414b887a) (w 0x1ef601889b9087b 0x236a42ac00710a9 0x894205894105ca 0x1d6427d42258812)) (q (w 0x275a27dc6f90f02 0x227a163c2c707f2 0x1e0623987890f36 0x227e1b183a906f5) (w 0x159246dc2090dfd 0x9441ee849f1366 0x19b4518840109a6 0xacc28485cd0c66))) (q (q (w 0x271c1c9892a9283 0xb8c2ca80d10102 0x23ac08383e3146a 0x150c0f2829d09d6) (w 0x1e0452e8929117a 0xa8c4a0879b034a 0x26341a484730896 0x69615981d30166)) (q (w 0x24cc0e7880d1535 0x69439481e58962 0x1c9422b820b0dfe 0x3aa1c9c10d0d56) (w 0xde406b8505043a 0x28b40bd817f02c2 0x1b34310841f025e 0x1194560852f0fbe))))) (q (q (q (q (w 0x1b64284840902e6 0x4be0a0836508ae 0x1a40fe849f1471 0x19aa0b9c2b30a12) (w 0x25da0bdc66d0516 0x2974482417f9042 0x186c3c4879b1212 0x1374269818b02fe)) (q (w 0x11cc22582a302f6 0x79622b81e4843b 0xf2c1e083ff0439 0x1cb409787210726) (w 0x82c1a486ff0186 0x43435581e50e52 0xacc059898d1156 0xe141d587250282))) (q (q (w 0x30c22b894c8187 0x228c0f440c38282 0x174c2e38a3103f2 0x2622097c1d30166) (w 0x43c06141e58466 0xa2e0c68a948187 0xe42061c20d0185 0xb9a05bc0b7057e)) (q (w 0xde649d87cb014a 0xfec14a43938526 0x10ec24f8a7e8757 0x206434581350f5e) (w 0x30221dc51f107a 0x58c4ba40c19186 0x30434587af0cf2 0x12a425380690806)))) (q (q (q (w 0xf041e587bb093e 0x26341a4844b0f3a 0xf9428f82b303a6 0x4b4014416388e6) (w 0x270a282c89311a6 0xf740548559104e 0xe8e12c839d0746 0xfc41eb822112fd)) (q (w 0x14b40ef89868a5f 0x150e4d286ea83bf 0x158a2cac40b0601 0xc8408f8663076e) (w 0x104c2778370823f 0x26c21b8c6910c8e 0x892165c2cb05d2 0x7cc28484650982))) (q (q (w 0x265a112c44f0566 0x5d21dbc473086e 0x10d420f417582ee 0x14243208958886b) (w 0x256a21bc2b303e6 0x5e44c14563905e 0xa7c372417993c2 0x1e0606a81008c8f)) (q (w 0x67420581a900ed 0x208606a88aa9033 0x1ca105c20b0c1d 0x82c37f40738072) (w 0x3e00784968417 0x1bcc36d85cb0ded 0x125e37486e50dd6 0x1052007c011001d)))))) (q (q (q (q (q (w 0x13d2008c47306e2 0x1baa1b8c4130c92 0x10d2209c6f30896 0x50221ac44f0812) (w 0xacc12882590ee6 0xa7c225801089eb 0x1e722e5c3c70023 0x183e1ef83c10a42)) (q (w 0xf8c15c87970fdd 0x1e5e42a81148db7 0x82c0f1800d1091 0x82c0f1800d10c2) (w 0x82c0f1800d0e9a 0x102451b896a8fdf 0x130c0a2482f889e 0xcc426088d10292))) (q (q (w 0x82c0f182b303e6 0x124c37888d08987 0x20144178115072a 0x10243f783a905d2) (w 0x1c0458503089e 0x7cc10581e303c2 0xe5408041158566 0x102c0d3809b0352)) (q (w 0x45400784910f56 0x142404581e10112 0xacc10581e303e6 0x25cc22784090fde) (w 0xb9c41081008113 0x44c0d48399072a 0x102c0d3809b041a 0x25ac3d581790012)))) (q (q (q (w 0x2241eb800f0922 0x25cc10581e30a12 0x263f7844f0812 0x22636c846b03e1) (w 0x41417387810d75 0x6a43878399072a 0x276c0ce81a70136 0x99c378871f02c2)) (q (w 0x142410680dd0226 0x2436c844f0812 0x3a004c7ef0112 0x1eac2ca408b8f2e) (w 0x22c24889e102b6 0xacc0f985090012 0x1fbc1d4820b03c6 0x26044844f0812))) (q (q (w 0x1244205852f001d 0x7cc28489e10602 0x102410581e30566 0x22e0af815d089e) (w 0x89c04d83950779 0x102428483690a5e 0x224004852d089e 0xdac0ef409b8fde)) (q (w 0x10d44b581310522 0x44c04d800f0922 0x1b643f780090116 0x279c1ba40098112) (w 0x1cfc38f809d0aea 0x22c43180748117 0x107c14c80250042 0xd5c1b582e70262))))) (q (q (q (q (w 0x11940a082b303e6 0xcdc19588d1026a 0x10e41128113041a 0x113c2048509109e) (w 0x82c0f183a90112 0x3f2012c7ef0012 0x9411389870442 0xcd419b81610a5a)) (q (w 0x234421c84930346 0x24172884f105e 0x1424204844f0db2 0x1cfa004c7ef0752) (w 0x1b943f783a910da 0x1cfa012c7ef0752 0x245c4404075821e 0x1ad433d8a0914ca))) (q (q (w 0x1ba410687ef020e 0x42c3564089841a 0x28ba04dc9170117 0x1b4433d809b09e2) (w 0x41c04dc71f09be 0x2240f181f3041e 0x376159820b0fde 0x13c436689171129)) (q (w 0x1fbc36586b90cf6 0x78c15981f3041e 0x26c08780dd0416 0x7cc044820f0fde) (w 0x22610581e30566 0x29041ae81db0b99 0x26342d286670ada 0x3760ff87da8137)))) (q (q (q (w 0x199c04d8587154d 0x97c57385ad14b6 0x2740e9898d04ba 0x36c16f40fd824a) (w 0x36e057804d0f52 0x295c38289d30c5d 0x17543e787890d4a 0x17c450f41018b9a)) (q (w 0x20ec06385a705be 0x36c080868303ee 0xd24083898d01fa 0x74c04e844b01ba) (w 0x112c06dc0dd024e 0x1c94390883f0e52 0x3f6087809d03a6 0x36a080c12701b9))) (q (q (w 0x1bbc37986eb0c8e 0x3f413c809d03a6 0x36e07e820d0826 0xea400480250112) (w 0xacc10585350fde 0x1fa455140fd884a 0x295c1bb84eb062e 0x17f208ac44b053e)) (q (w 0x287c3338525068a 0x206c4e18aa314ce 0x17543d781990ce2 0x45430b860d0c26) (w 0xa7c06e8127131a 0x4140e9809d0896 0x162c065411584b2 0x26c4e1804d0ba6)))))))))) (q (q (q (q (q (w 0x2740e9898d0cce 0x1f3c1ad8a568137 0xd1419f869d0bfa 0x12a408a88cb0ab2) (w 0x2634115827f0b5a 0x27406e812504b2 0x45614f844b03a6 0x270c34180af0b4d)) (q (w 0x1c9c2e681af1036 0x96404d811514b6 0x37410681270e3e 0x1d6c14f844b0dd2) (w 0x22407e87530eae 0x26342128025013a 0x14d4159820b03a6 0xfec0d040098012))) (q (q (w 0x1fbc00481410db2 0x115c10740098a12 0x78c15981f30866 0xe4a012c0090416) (w 0x2542044c71d06c6 0xc2c4cc842f014a 0x26e00489530496 0x21ec04d810f0111)) (q (w 0x2410581e3001a 0x83435a4089881a 0x22404dc1071156 0x3f6082871a8113) (w 0x22604484110049 0x94004820d0a85 0x244d240898112 0x82c21280da822b)))) (q (q (q (w 0x244a985350566 0x50408a808906de 0x2412080248013 0x2601284110db2) (w 0x28ba012c7590e79 0x27dc4e1408987e6 0x12340fe40db8a3e 0x22cc3c785bf0f32)) (q (w 0x85c54e411583a6 0x15c07180d302ae 0xc2c085910b46 0xd6c2a082a10cce) (w 0xf44342837709d6 0x32c05580af0e7e 0x2544c684250206 0x162c2df87990472))) (q (q (w 0x1ed42e388010b2e 0x74c00481070ebe 0x1ea202bc2b30416 0x6406381f90516) (w 0xf44342837706ba 0x1e6404a898d084a 0x1ed42e388010b7e 0x66159820b03a6)) (q (w 0x64372820d01f9 0x24083875f00ae 0x242c14c889e8033 0x192411c84730896) (w 0x1ed42be86970b8a 0x82c0e980090ebe 0x1e341d540578566 0x254c3ad80570ea6))))) (q (q (q (q (w 0xfcc31040d38da2 0x113c3c68471052a 0x15c3a9853d0812 0x1b442be86970472) (w 0x34c0a082c70a3e 0x74c004875f0f6a 0x1d6a02bc20b0566 0x643a6805712a6)) (q (w 0x15c1d4874c80af 0x262a00cc1070032 0x229202bc3630752 0x2445740d38012) (w 0x1bdc10680d281c7 0x3f60ba828681a7 0x840bb83191129 0x2b24417849b000e))) (q (q (w 0x113c2048009127e 0x58405c840e800f 0x10d4098812d05ce 0x1b2c1b78113000e) (w 0x11942958973097e 0x1d6446b844f0812 0x2062003c54f0416 0x2b242618a2d0a56)) (q (w 0x147c4428131025a 0x43400386ab0282 0x2741b780090dbe 0x25cc204844f078e) (w 0x1e10587590992 0xcf41da829b13bd 0x1f5c2aa88e306ee 0x171c3d788010c6e)))) (q (q (q (w 0x221409081eb0b7e 0x1ca436481410a3e 0x127c36b8237000e 0x2634204844f12e6) (w 0xf1c04e82b303a6 0x1e10587590e4a 0x14ec1f0825f1465 0x147c19e87d70aaa)) (q (w 0x1a4364849f0282 0x1ea2010c2b3131a 0xd6c2fe89df0cce 0xcf429d85f908fa) (w 0x18cc2ea898d0a3e 0x283440086950f9e 0x15f40c9812503a6 0xf1c04e887d0c2e))) (q (w 0x50446b893280d3 0x1c94010840300d2 0x1f3c319860d0f5e 0x64c09288010d2a) (w 0x185c2be878f045a 0xf1c04e875910fa 0x40e22b820b0566 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11438305440071300866067),(1,1769950938648330244),(3,5050891988826351918916532832051285),(4,16980582631),(6,1139537711398051893),(7,14631420108),(8,4686036006804833140821),(9,80273342496864),(12,136904700510237),(13,762601289780525077914945159174),(16,2341937568357450068171155238927559692420128193095240466476),(17,103364630364293),(18,64685353331873199203819573),(20,8560320698774942154901),(21,42207836946444176403791051636551778469),(24,16979255381),(27,963870385950048393),(28,9076843046387410083975),(30,792725353370058887),(31,999908531435126919),(34,9408924972111030304974),(35,7305658333200229924999),(37,12101573076290661130247),(43,136903627808901),(51,837764099563708551),(52,2576175536713844392406683654479925),(55,76774980764688875326193806),(57,609136625549358433671041876103),(58,14227767361),(63,38388006967746290789048373),(64,126033542186047456325828627),(65,75263823593770421912248452),(66,122055791108238),(67,139104060465340),(68,1004420928229703776),(69,9664462913),(72,1824004582758588422),(73,14647097636781151133702),(75,4686035991410395021341),(77,16711385185),(79,11363757346091440709661),(86,188022797295635),(90,572019281996005463),(91,1540282755446136839),(93,118209782145156),(95,59487942833848150993293425239011426407),(96,4237311749177297981555786200275051154778791982),(97,9187518973138468347991),(105,1135044010798186593),(108,631423777828923345248166854813),(109,38388006954214600514904086),(110,257522056684557133011378012180),(113,136904700821601),(114,477902286114187410320435323021),(116,9334836216703174738065),(119,6493952054910864425096),(126,4706086072896610349747961729491112),(128,257522056684557133011377881093),(129,41377110001513271593664040728070463573),(137,1040457422433755271),(138,4990047236500343743664629419008053),(139,126045163959114853190877234),(140,810742502202318980),(141,1540300897656692758),(142,117112081784853),(143,309054435422420889709397460848769041859487946475159596),(148,1315106069726666756),(151,8681183309035657821827841908973588),(153,136904768676053),(157,32038674285319895036256262),(158,11953940565911115702276),(160,17047691390),(162,819750800968704134),(163,1035927981531652230),(165,72846562326922614424518825),(172,1806001728584532012),(176,102266259734690),(177,338959789750683565166450978483341110206517),(178,1387137825576951828),(180,61146779990770191806619569453269368848),(183,11363685274753373192237),(185,338959789750928673667267548483748037845072),(189,913633905058179415021413646340),(190,851275447866179732),(191,6936846556150277352340245331492868),(192,138554371768461),(195,13208337187766832341039),(196,8620910540316525224013882622099503),(199,1052364497245899770231578312751),(200,14093884496541143916583),(201,1387155418165714980),(202,1720444885033271343),(203,51510100117918976274520047852777078806),(204,3481929),(205,860283745827127432),(210,2843683972602405129155583337863847216572719157),(222,7121240438656910631052),(223,1139543209829220509),(227,67102504229050576106823822),(228,1085473625552068770),(234,1387141674538803220),(235,15385134050510213914643),(238,11275468809),(240,837769598330101906),(242,11363757335096324431892),(247,500916249433740747871159991840370332123180),(248,1139547611097505960),(250,11437445232199360462895),(253,1396146124343336982),(254,1022612829947960112727198457911),(256,1581239),(259,12953395252),(261,2039860),(264,9335101965918990434517),(266,9335137974922853458065),(268,126035017979635242799349786),(269,67103315912816914985099409),(270,766332336755248512893345355439782457700454926321717526544),(271,76169410996188443938291852),(273,1842008535035191302),(279,38387564029689350561570836),(280,3837386685926659776550),(282,114859759342613973703311405),(289,1139514621251829917),(290,136903426318420),(292,77077913186856835860447377),(298,14905541226988472623148),(301,115464222261428487545389103),(305,14462814842529937571886),(309,1720444882952806462),(311,105015642783906),(312,140200551743650),(313,13208945174268498190406),(315,609131789255329249003517517909),(317,2576170584952838601561957374214188),(320,231232853102056453242602584041569488541095096066940972),(322,628946386297930165079093272738),(324,32039855016569794759639046),(326,8376949636931804880066890956980228),(327,1080990367291875392),(328,887298196832829572),(329,1040450275608510599),(330,8523395679932774629508),(331,15436906723),(337,4169450604949961875461),(340,945896811412547764048678862926),(341,41875732781497202035038913498015137924),(343,940927521757171778295085572116),(345,2039862),(346,136903425425472),(354,468430991934283783),(357,190836401132470654925484309886574112241405397075812484),(358,126457663250566),(359,126458200121478),(360,14056914439506230026321),(361,136355549839465),(363,108210962388052657274740804),(368,12839492374438441811996),(369,15053020595190753755202),(371,9798992004),(373,17614238573117500959467955209464356886),(375,14020088508101866258515),(376,8412697199442136760468),(378,38094378702795274068066930002361793037100629688324),(380,114860939934234693262360653),(381,1477237858623922246),(382,93098061459272188503171076),(385,128452353245149422426816524),(388,131957436063885),(391,14093884498192760496175),(392,1724931989905834064),(394,13208364209916567019527),(398,16979918935),(399,1860056472676393039),(401,9335137996364336988305),(402,128452427041132916653998094),(406,932341889620869256),(407,9076770979996205965462),(409,15436669071),(412,589328980125787105439928926342),(413,13245334264205454065726),(414,1585336894333091919),(416,123314603042287727034376258),(419,8377266591295115421459993787416598),(421,12101532540045724098568),(434,140202431127709),(438,38386973832963681350492182),(440,302090014420140066838627778610),(444,9187451444438664192134),(447,1121514519011033236),(451,108202919607636519708975187),(454,562164084371668669231604741025379937329196),(455,1540298698364862486),(461,3121495),(463,999917878962077846),(465,40878142403238244656329596767354413109),(466,309521886228293921513503588400),(467,9076838537839242788999),(469,9408879927867479441540),(475,8458299659200478544801664596746300),(476,124826092304153396034289690),(477,3514711),(490,2150173130585465956269840052797468),(492,837764099563724943),(493,15638257893),(502,262472306053458114634320543810),(515,138554573168781),(520,16711688288),(521,131956697530473),(522,14020097521898996146268),(523,13134550211474074664996),(524,940937797626638517488289628182),(532,846789374361613980964590379047),(536,117571946960034927953240108),(539,631424684228144656839009960070),(541,334876401347877416337574557083485059080242),(542,4612122915425703354421),(543,1148555360644817089),(544,123314344747336099095494722),(552,1040457422299537541),(562,1148554809681158351),(564,37783101295547713229266992),(566,77078245480486929828659406),(567,1144052860663316666),(575,14020088513049668362285),(576,555403963680349886941672969790262272868396),(577,13429788193594314162220),(578,31133566489222998084861974),(583,972895731307806868),(587,8855464093757597876311),(588,140203907473601),(590,3210012724991399206932),(598,1387155418836852789),(599,1823994134176776196),(601,1139543208554152093),(602,131956831748201),(604,5172611206156221633643797888123037),(610,1751958533056086060),(611,1144045712428351662),(613,38388006967742993730805813),(615,72544035543912610829885504),(616,1657456611449176161),(619,7464550728467576196511717187657776),(620,15680241429891399680048),(623,10469769281),(625,1540287703718486038),(634,1121528813869080639),(635,14648255077280829849604),(636,1044961022799651021),(637,76776087826007685165916213),(642,104913571692875084417561344014309606942356475902778571707116699805),(646,136902151045174),(661,8855482116403384426702),(665,1769972931565568044),(675,139104060145787),(683,936845489248239751),(686,1148557009710866622),(688,140203706269886),(689,7708197100478522779962657584095268),(691,13429788191944442880044),(692,14093884496544566927422),(693,311992929976338370547801489474),(694,1787965337157812228),(695,63477573957288180182837350397078986774),(696,14794766178158820032578),(697,2810167),(698,11437553318590417379366),(699,15385147558008749203476),(700,4612100396326377136148),(701,37782326446705681499455508),(702,3547445),(703,3800443658184346230804),(705,14942340130748496445506),(709,3514649),(710,3547417),(711,3219739),(717,3318049),(718,1747451633954234372),(719,3252517),(722,3252519),(723,30830043577577798159613956),(724,15827815377532200001548),(725,34156213174254881670037540),(726,1783483730447679532),(727,92368775725188),(728,1819512527466643500),(729,1842030525603495980),(730,864771401797632064),(734,3350833),(736,1026913082406740077),(737,563000536660975669),(740,959370085260206214),(741,4686036006804833181781),(743,3449143),(746,3547447),(747,285879952189649323800356369704677015495351146732011564),(748,11437661439067005837365),(749,307041168638452088749129302044),(753,136354073264332),(754,38385793119740276307787798),(756,3252549),(761,71333560125763489279221905),(762,1932101420115869704),(765,3219821),(766,14610298737421724516418),(767,3318109),(768,9335174030110769184956),(769,38388006882169101574660118),(770,17114833069),(771,9408924972108614082722),(772,67798375979969928268801065987965812802),(773,626473226597632967273470402770),(775,4612172460519565484112),(776,76171219038349435975631020),(778,2576138397908276694651119149178902),(780,8855364993670578290824),(782,3449175),(784,71335183677961896652873934),(786,136902083084342),(787,8449590689239293116622),(788,1139536611484385437),(789,1720444882952609847),(791,32039670540121858879045636),(795,3514721),(796,12101573076292473487368),(798,15384967400829514850324),(799,876598),(800,4990064567963310287404147288637574),(802,12544222866021097578525),(803,116559507660869),(804,3481957),(806,3383655),(808,3449191),(809,3481959),(813,869296994543485073),(815,7140250018099407967224213673246726),(816,71334445664062866655125668),(817,2271904730338006202848682145497134),(818,16644579382),(819,1787965339640979460),(824,3481969),(825,1612349146651205719),(828,1860053722890649650),(829,139102919516317),(830,1116998822943662096),(831,500916249433740747871160036878566971506754),(832,106115691282594),(833,170428463505427),(835,140204712845505),(836,15237402456538739040278),(838,14056927951404959334448),(839,136354408882380),(844,3137845),(845,13208440776058035019846),(852,1878069771338743868),(855,945894393560867997995703713862),(857,1932092074602184724),(859,38387564223370526038982704),(862,628947897750361596845895303334),(864,32644834507279762436161544),(865,32040223829836485148057604),(867,13134568226422474448981),(868,1148554810352263394),(871,972894631593811989),(873,139105000005837),(874,12214345782),(875,563003285440004149),(876,163),(877,3837359664329499262984),(881,140200686092464),(893,102767107202295185338417206),(894,1148557009375387855),(895,1474612),(896,1031442526463230085),(897,120409140994196),(902,4612194980717128228946),(906,76473745596112929493098653),(908,6494033123002691993736),(922,779215654804922503),(925,2031645),(936,117110606110867),(940,563003285440045109),(951,1711436584253612092),(953,1148554810352263358),(955,102770058244436240212721684),(957,76171182027701718755057717),(961,124830151204862002941583415),(962,1720444885033271358),(963,1540282755446382614),(964,3416421),(965,279807698323500494243930701892),(967,1387155418501275701),(968,9408812373322977894598),(969,3383639),(970,2810185),(972,3383607),(973,3416445),(974,37783433354953239219109968),(975,13245334262553636167702),(976,12655038443398636167190),(977,4686035996358532931639),(978,138003206545556),(979,139654687866944),(980,1396149973036736534),(981,17114833132),(982,16710893622),(983,3383679),(984,3137917),(985,309521886228302930912586989648),(986,1387177408264028189),(987,76171182117838041390874820),(988,13023973340269412933726),(989,2576175538829796663165456852115536),(990,436896998315450421),(991,74357424408491479600349390),(992,114859316620751259287593005),(993,1531274456545263635),(994,3137889),(995,3800421139085556629524),(996,3449141),(997,118761551274131),(998,572019281996030039),(999,3416405),(1000,29319919527918515348176916),(1001,128105990357056),(1002,12138466567739165966416),(1003,1720444885033402462),(1004,3449173),(1006,115465033918161135642271766),(1007,1031444175731146949),(1008,1720444885033402430),(1009,14093884496543291547703),(1010,14093884498192558989367),(1011,103364630306956),(1013,37783470270965980770877486),(1014,14020097521898996146236),(1016,262470492037476332793191841836),(1017,38085074315869460290175015),(1018,14093884491596093440062),(1019,3416373),(1020,139104395829436),(1021,126457864577158),(1022,2924885),(1023,257522057164249056065618214932),(1024,3514709),(1025,16980082797),(1027,1711436584052031547),(1028,2031808),(1029,3121461),(1030,1085498367650930864),(1031,4612235510911798231069),(1032,2535581006341135292622127065735221),(1033,1391681012522254396),(1034,6493961058811382923397),(1035,314470925970277392872976605222),(1038,1400688211777126460),(1039,3137879),(1041,3449161),(1042,1148557009711120606),(1043,3137847),(1044,136353871487108),(1045,869298643609600157),(1046,1387141674270367780),(1048,1932101420115869764),(1049,1481734860644581396),(1050,1139532766214004893),(1051,9335097462319832735908),(1052,314473646274736963220564008998),(1053,1396149973036736550),(1054,1711437685778513980),(1055,1026926273861558336),(1056,77078208564476386293039201),(1057,1135044006637436992),(1058,136902151159862),(1059,136901411995702),(1061,106114683756605),(1062,1148555905367113890),(1064,131954281152609),(1065,1531274456680013877),(1067,124826276857169123924820030),(1068,124825649627337670324174870),(1069,1720444884831576111),(1070,116561118240852),(1071,12101573076290661130248),(1074,28412966863738020437475350),(1075,3468379737511575330854),(1076,118761551708181),(1077,136903559749718),(1079,14020088513050473668653),(1080,12886278241),(1081,572019281995890755),(1082,140204243116222),(1083,7674638263315883761806),(1084,139650862661729),(1085,136903425531988),(1086,1531279404817883156),(1087,13134644792563942072388),(1088,11275468897),(1089,563000536660934709),(1090,4706086072895540145821421006397460),(1091,1085473624948015201),(1092,1121518367436087458),(1093,114860497212360430753120276),(1094,1116961432769404981),(1095,136904500060260),(1096,136904499298368),(1098,105562780737600),(1099,307042983687519092713074475045),(1100,12101573076292473503812),(1101,37783101291044111051563044),(1102,37783433354950489835978772),(1103,136903627808964),(1104,75868803088981791333515432),(1107,999895335752089742),(1108,105563586043968),(1109,12886179937),(1110,138555176222784),(1112,999903581418209427),(1113,3210116313280722427957),(1114,26297162157928486757777430),(1115,136903559659584),(1116,1148557009711120574),(1117,8560320698775009263749),(1118,14020088513050473963612),(1119,1031443076219117701),(1120,1144031964371361887),(1121,14020088513050473570349),(1122,314474553079800153585719427120),(1123,14093884496544566927454),(1124,4612194980716322758709),(1125,314470926191642825358326612016),(1126,314474553079809160784370073648),(1127,14020088513050473963580),(1128,1121523316177813670),(1129,9408947485157673500834),(1130,1400689311288639550),(1131,1004420927289540672),(1132,77078097884002595636527261),(1133,16711688244),(1134,16912449601),(1135,37782916828108075846828117),(1136,1376321),(1137,12544348973407935283220),(1138,1148555360644874433),(1139,9334836222201068494996),(1140,959370085260206213),(1142,999919526551462030),(1143,12102032503378318852117),(1144,1477242807164370961),(1145,314474553079800153584981114928),(1146,7637807827212045525128),(1147,14020088513048594579485),(1148,1148555360443285615),(1149,13208364209916567396390),(1150,8781650092566125265041),(1151,869299744127860893),(1152,17046683713),(1153,77078097884006443927224477),(1155,118211795779732),(1158,4686035998007800373303),(1159,1477237858892283921),(1160,972895727079120967),(1161,1720444884026376251),(1162,1085481321462112396),(1163,1085494518219399313),(1164,29319919527918515213860884),(1165,1720444884026351671),(1166,626470504595802700874704461969),(1167,9076798001594171441302),(1168,9335115446478148223133),(1169,9150557956290641444996),(1170,140203706269889),(1171,1085473625820594321),(1173,3657466509564609381881813096409088380331163652),(1174,71335183677954199131553924),(1175,9076798001593164415123),(1176,12618144956902162423863),(1178,7822306793146197016708),(1179,9408947495606255190178),(1180,122408425186410819356295234),(1181,136903627808916),(1182,1004420928095387712),(1185,487303126926414804873430394193598350737452),(1186,4686035998007800348727),(1187,936845491261546636),(1188,1148557009711145135),(1189,792713258406576263),(1190,140204444549336),(1191,75263823598275124473905284),(1193,136905372786904),(1194,421967749342159459622661963987299036446724),(1195,631423777459952433327488295118),(1196,9408961004756541432034),(1197,14020088513050138124341),(1198,131407076188294),(1199,1585329197751713884),(1200,314474553079800153585719410768),(1201,139105000104165),(1202,9187514495383337353363),(1203,1612350795918622799),(1204,1139516821281767452),(1206,9076770979996407218326),(1207,140204712665245),(1208,13577600837514064396392),(1209,1121527164602982497),(1211,6936846556150277352341345514569732),(1212,272378244514564324466885181462),(1213,14130714927699797540944),(1214,314473646385435442613838397520),(1216,32644834507279763577151541),(1218,1540278906820018231),(1220,1387141674270367764),(1221,118761551708293),(1222,67),(1223,1720506457818898526),(1224,140203907596463),(1225,1148555360108077278),(1226,1769950940997263366),(1227,126035128867289459990233148),(1228,139104060186781),(1229,139104999710877),(1230,1387177408263913501),(1231,12876304794493026664514),(1232,2924853),(1233,1121518367436087446),(1235,1950087779065298964),(1236,1477237857751433221),(1237,51344007512730298545539453113579569196),(1238,11363757346092111814709),(1239,136904768684247),(1242,58337644395335180918816904),(1243,1130525566757953671),(1244,2064508),(1245,71939646596769812619509894),(1246,3800421137435417001991),(1247,140201759989950),(1248,8449613206687674122437),(1250,11437553330685716389941),(1251,218257487446025),(1252,7674768869354344947848),(1253,8892253978219175354504),(1254,279808000370424893023302664236),(1255,1108005919353659542),(1256,9076798003793396162710),(1258,15237433991081509568534),(1260,1148550411634647238),(1262,9408924972660920205478),(1263,2576128490155799620174094440783916),(1264,71335183677961894102401192),(1265,136900539842624),(1266,1860038328989499447),(1268,15385147558008279416877),(1269,115465033918153988346748983),(1270,13134550210374361849892),(1271,1540353673946349590),(1272,309519165997544756919495245870),(1273,140200484135007),(1274,4686022490505305563183),(1276,153940821983252),(1277,14094316844858177626215),(1278,14093884498193632993367),(1279,15680241429891131383856),(1280,7261711771709979369254528056352851),(1281,1121523861839069268),(1282,131957302001805),(1283,58337201673477412225163406),(1285,5152356035464600899818151333830811),(1287,11275567201),(1288,257522057164172478927826354196),(1289,117108525670534),(1290,1148557006153777249),(1291,1540287703248683030),(1292,107598567378292548068548676),(1293,1139516819872137313),(1294,1148555359436914863),(1295,13577312602188096593959),(1297,2576128491667288936085707345477676),(1298,124808865546388),(1299,136355548766289),(1300,314470926191642827008533577776),(1301,13577312605488242499632),(1304,1396163717401862197),(1309,14093884498193834369086),(1310,1531332181376016404),(1311,619044376919470616649068347538),(1312,93702598165046504173256710),(1313,64685353588617413243961397),(1314,102762605791365006471888902),(1315,1148555360645005502),(1316,1860038328989442086),(1317,12618144956902162350135),(1318,1062977070778040357),(1319,999908531435061383),(1320,6896289168210393001981406527668228),(1321,38388006954236044213231703),(1322,12987079847173117673559),(1323,1531279404348096532),(1324,14093884496543895789647),(1325,1878056575655444533),(1326,1711436585125765173),(1327,14093884498193834369118),(1328,13577312605488242360365),(1329,32040297616812779986280454),(1330,119860593524904),(1332,9408961006405741748438),(1333,945894393560867997995703517246),(1334,153935319040007),(1335,4612172452821238980628),(1336,887312491222302853),(1337,13208422760010325221414),(1338,111225344837124888371527727),(1339,13208337187768711503919),(1343,14093884496544365289527),(1346,2150175606465360032561454028734468),(1347,227056332455986),(1350,14020088505352482988085),(1353,98962489647125),(1355,51510140682738183651674896389533696022),(1356,792729751416569992),(1357,1148540514217754688),(1359,140202699489376),(1364,945897415875457571913424764975),(1365,32038895686787773938122796),(1370,16644177929),(1373,16644178017),(1378,1873531533537984534),(1381,1148557009912316066),(1385,3023157),(1386,421971072473048146018559333621012361478166),(1388,120407060545676),(1389,1301598570319036460),(1393,2031681),(1394,1950105371922587701),(1395,307041168638452088749129244700),(1396,307041168638461097597651427356),(1397,1139548156356477085)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2540097,get4 s2540097 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2540097 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x40c39482ef0e19 0x1b7c43e88010d2a 0x1d6435c80070e42 0x38c105809d078e) (w 0x28c14985b4800f 0xea402b836306fa 0x1e003871b0d72 0x158a081c44f0265)) (q (w 0x17142be86490d2e 0xeaa0afc23303ce 0x43c003417580ae 0x28c35a40078032) (w 0xea41be829305ce 0x5de106805706c6 0x1b9413b89530de5 0x5dc07185090dd6))) (q (q (w 0x66431c4179841a 0x29141f086130512 0x6761a4833d0802 0x1b9437985cb0dd5) (w 0x1a5420180208343 0x200403487af0c66 0x21f4377860d0f9e 0x8b411b83c7013a)) (q (w 0x1bac10582b30dae 0x83428c81a10dca 0x5e40bb80e30282 0x6b424f84d68043) (w 0x1dcc14385610826 0x834004826d07f6 0x15f433889890452 0xf1c43e86170c26)))) (q (q (q (w 0x38c159820b013a 0x5dc122888f0042 0x20ac07e884c8043 0x78c25f843f04da) (w 0x3f622784090416 0x82c0f1802b0839 0x1a5a015c44f0812 0x221429d8121134e)) (q (w 0x504015851f08e2 0x113c20482b303a6 0xf1c105809d12e6 0x83407e86b48057) (w 0x3f636c802112e6 0x38c07e820d0055 0x5dc122802102ee 0x29fa003c019000e))) (q (q (w 0xf3c12d847f023e 0x115c09940218fca 0x1d6c464873f0dd2 0x1c7c004875f0416) (w 0x1f8c34c89888057 0x253c1be83dd011a 0xacc1d4836300ae 0x38e28f820b0466)) (q (w 0x179c34e86970041 0x296c2df857d0af2 0x38c39f809d0f1e 0x147c12c802b0992) (w 0x74c4c684250282 0x1d4c3ab86d10566 0x1d7c105871f0466 0x4d44ee40218012))))) (q (q (q (q (w 0x13d44c9883b072a 0x17344a986c909fa 0x232452d84570eb6 0x8cc3a982b30dd2) (w 0xae004875f0416 0xac39f83a902e9 0x1044368871f0042 0xfec28286e88043)) (q (w 0x1b244ac84bf0206 0x113c20481e30a12 0x104435d86d10042 0x8d2015c0090416) (w 0x15f414085e70d2e 0x1e3c1e783c30fee 0x96428f8233131a 0x83c089829081c7))) (q (q (w 0xea402b889f0f96 0x50421d80e30e7e 0x1aec38f82330056 0x7cc28486d10eae) (w 0x1d7c15981d303c6 0x1034208820b0012 0x1c010844f0812 0x202c4c440078032)) (q (w 0x21ac3a640198a7a 0x30a003c0070043 0x1c23186ef0f76 0x15e10687248057) (w 0xb2a071c5210719 0x56c46886bd0662 0x14155815d03c2 0x2c10581e30012)))) (q (q (q (w 0x1c1c2844f0c82 0xacc0f985090812 0x2e11989e2800b 0x1bbc3ab810f00ad) (w 0x1fc430e893080af 0x97434f88c30782 0x1a2c318840105f2 0xf944a2825f13fa)) (q (w 0xd244c6851f0f06 0x104503807881fb 0x1401c805f0a56 0x1ad437286df0d4e) (w 0x504061843708ca 0x113c4b9849f01fa 0x1b641c285090812 0x10f408384c900ae))) (q (q (w 0x43c00382b30416 0x160878891021a 0x271406d84cd1039 0x147c05982330bca) (w 0x15e00287528083 0x87c05180730025 0x18840078407092a 0x1aec356845106ca)) (q (w 0x1194374873f0a56 0x42c02081150282 0x104438f8233020a 0x1402b8409089e) (w 0x82c0f182b30a12 0x1600384c90012 0x262400c80e30b7d 0xb202bc98d14de)))))) (q (q (q (q (q (w 0x35400982ad00aa 0x23410f80e70e6a 0x3c179805d00ae 0x5041b28959097a) (w 0x1aec09081250d5a 0x4140af810b0082 0x82c0e981e304f2 0x11cc00380090566)) (q (w 0x278c3ab80050896 0x30a005c20b0016 0x82c1a4802b02c6 0x4e2258473000e) (w 0x2c39f88c913c5 0x1400980050416 0xffc0d288c08017 0x1bbc374834902e6))) (q (q (w 0x1c1c2820b0016 0x2e002844b08e6 0xf74015c3cb0439 0x1b7c0a088e5034a) (w 0x43c08681630c1e 0xacc059898d0692 0x1423980070416 0x1ba4377800b09fa)) (q (w 0x10611c8018805b 0x1b02039c20d0059 0xafc0268057023a 0x94c12b8a6308d2) (w 0x2cc51881f904fa 0x11cc0af81250466 0x289202bc1d30896 0x265c4c48299011a)))) (q (q (q (w 0x8cc02b85cd0fee 0x1cfc3ab80730e3e 0x100c01680131302 0xacc212800b0a02) (w 0x112c239820b000e 0x115c470400b800a 0x25402040138016 0xf94015879c805b)) (q (w 0x11cc1a4860f0a3e 0xe941ff817a8057 0x8a414381ad09ba 0xd2422580b30032) (w 0x2392020c4730546 0x2cc28e84eb13de 0xeec02082b3000e 0xac0a0826d025e))) (q (q (w 0x1437786e9021a 0x263410580070166 0x115c00986df0566 0x1f043f940418016) (w 0x1e6c1db8a3103f2 0x17dc2f785d50afa 0x23c06485191256 0x183c0158041011a)) (q (w 0x125c1a482a3021a 0x115c37780130dd2 0xe140e9898d0016 0x82c26482b30166) (w 0x112c239840d000e 0xdb44214005800a 0x1d7a005c6f70186 0x16004800501a6))))) (q (q (q (q (w 0x24105800b0ebd 0x2e15980070166 0x1422984570de5 0x1ca410686f28027) (w 0x13dc2b98a408057 0x106059804f009a 0x15e24f83131375 0x219c4fe8609026a)) (q (w 0xeec01782bf0d46 0x16cc2d684f70ada 0x2cc1c2898d084a 0xbe44a2825f04ba) (w 0x18c41f2851f0d16 0x1ce04c808f0f06 0x34e11b816f0a79 0x109403980410195))) (q (q (w 0x16b42c283e50166 0x16fc06985330b46 0x74c28f87830d16 0x1064a2825d04be) (w 0x102039c90d0e4a 0x4c039820d0dde 0x1400382b30416 0xbfc41e40418016)) (q (w 0x62c3cd866312b6 0x36c2e683e907d6 0x8cc2f289c50f46 0x147c059898d0e3e) (w 0xacc10584250822 0x5040208757000a 0x1bca005c0070016 0x1c005854f0186)))) (q (q (q (w 0x9b41074041800a 0x7cc06180411082 0x153c159820b03c6 0x10600980070016) (w 0x12c4020814b153d 0x174c1dd8391056e 0x82c3b982511462 0x1b2427e899307ba)) (q (w 0x4c00382b30166 0x60401e40738016 0x2034270832906aa 0x83c0a2860709ca) (w 0xadc4ee819f00e6 0x28c42e983bb0722 0x1dcc4c9825107ba 0x29a436484b109fa))) (q (q (w 0x2410581e303e6 0x1b6415980b3070a 0x1d6c00980070016 0x1fb2002c0050082) (w 0x2732003ca5f0f62 0x2626a84dd05ee 0x2e20284451021 0x4e1b580b90741)) (q (w 0xf605c80bd0b69 0x6c423b81250b55 0x1ce12984308083 0x30e35381dd0695) (w 0x38e352865714d5 0x193431b83150cbd 0x19b433586750f9e 0x12d4250834909a6))))))) (q (q (q (q (q (q (w 0x3f637686ef0de6 0x240c35a81070dd1 0x40e28586c507f6 0x1b141c883dd1205) (w 0x249c124882a8227 0x28c40fc8251026a 0x236c0e880b303a6 0x188c2ea810d0d4e)) (q (w 0xaf428386c50226 0x1b9c05980050dda 0x14343748a0f0dd2 0x149c2d641038206) (w 0x175432686790312 0x185c30686130cce 0x1ffc52b8125024e 0x1b8420284470c8e))) (q (q (w 0x1b9404e81d30dde 0x66417a8a568227 0x16142c487cf0c9a 0x45622384050b0e) (w 0xb7c15d83430c5d 0xf14241411d85b6 0x1e2443e86c7078e 0x197408e85ef0f9e)) (q (w 0x32c08980af0cce 0x49437786e1022a 0x10140e98a11024e 0x111c372809d0c8e) (w 0x1a9c08486b4815f 0x1b140e481d1047e 0x1bfc0e9880e8213 0x147c10182090dba)))) (q (q (q (w 0x1ad437481030df2 0x1b9c38a8a0e8227 0x103437b86e9063a 0x249c48e8680822b) (w 0x3740ee812103a2 0x1bfc0e980af013a 0x1b141018209108a 0x1bb422381030df2)) (q (w 0x13243728647000a 0x45408386b50496 0x1baa057c6f70dd2 0x2be37b80af03e2) (w 0xa1408ac9271101 0x1bfc04e85790452 0x1436283c70412 0x116405786e90206))) (q (q (w 0x4e4114801a823b 0x74c43380d3124e 0x82408686ff0d4e 0x186c142857d0f36) (w 0xf9415e8a4b0c46 0x80c36e811d1406 0x1b1437086eb08b2 0x1be428f80050dda)) (q (w 0x47605786e90206 0x1844501849f14a5 0x47e29a80050dda 0x6ac0cc80630185) (w 0x292c24f81350c3e 0xaf452980b3090a 0x262c2d740c3888e 0x18c07b80bd0172))))) (q (q (q (q (w 0x1b9c1b18a0b1102 0x47c28c85170186 0x42414182471056 0x1bb422385350d8a) (w 0x1408e840d052e 0x82437f81d306de 0x1be437482030dba 0x30e05781130206)) (q (w 0x3d44a288890dcd 0x1be436e86c504a2 0x40c3748203022a 0x28fa07ac0c3015e) (w 0x268c1f9896508de 0x1b9c28583630752 0xa1c1288265128a 0x1b7406180f5110e))) (q (q (w 0x1be429a82030412 0xa5c05786e90206 0x30e002811d081a 0x82442280690dfd) (w 0x101406186e50406 0x1bbc37480af023a 0x40c37c80050dda 0x30e1888a5e815f)) (q (w 0x8ec160809d1489 0x6cc0838157030e 0x19c429f8a2b021a 0x1a843e7879b0ca2) (w 0x147c250869d0d3e 0xf9c224896108f6 0x3d61a483c70186 0x3d451d89df0a19)))) (q (q (q (w 0xf8449c85bb0bba 0x11ec23c80c307ce 0xea437283c712c2 0x1f3422483490dce) (w 0x1bb413c86ef0dc2 0x2bc37986e9000a 0x1774083823c81eb 0x27fa081c5550426)) (q (w 0xddc2ed861310b6 0x40c2c1829b020e 0x40e2aa8213013a 0x40c0b880fd0a19) (w 0x112413c86ef0dc2 0x1ba446383e114b2 0x1bcc00286ed0942 0x19da07ec09d015e))) (q (q (w 0x80c51586dd15ca 0x1ba41258287035a 0x1bb405786f30892 0x1bdc07e8a0f000a) (w 0x1284374855504a2 0x2bc37980050dda 0x1b9407a88db01fb 0x1ba43e686e70752)) (q (w 0x2bc37980050dda 0x287c08385da8207 0x7ac0f4842d02d6 0x184c2be864d0ce2) (w 0x2741b986170c1a 0x13ac29382090dfe 0x1bbc08184ed09d2 0x112407a84a104f2)))))) (q (q (q (q (q (w 0x1b9c1d486e50692 0x1437686e90f9a 0x231a081c0af0de6 0x92c2a4851d07fe) (w 0x1bdc08183c90d6a 0x1b9c1d486e501ea 0x1437686e90f9a 0x1532081c0af0de6)) (q (w 0x672084c3c912d2 0x1a0c18a809d018e 0x1b7437f825105d6 0x92c1018209050e) (w 0xcf41f081070d6a 0x6b423881090802 0x19c431b8a2b09a6 0x1a8435185d50ca2))) (q (q (w 0x1b9408186a50d3e 0x11241a486e70752 0x1bb425086ef0f9a 0x2bc37986e9000a) (w 0x286c063c0f50dee 0x27cc1c340f58dd2 0x1b7405989850722 0x1874328826d0406)) (q (w 0x1b9c15e80c70df2 0x2bc37284b50752 0x2492081c0050dda 0x30437f411387ba) (w 0x9b4523851d0412 0x44c20083c10796 0x134c24f84a50946 0xd2406386f90dde)))) (q (q (q (w 0x1ba425a80f50dee 0x1437680af0de6 0x19bc31a86910dc2 0x13f431040c18206) (w 0x1584523851907fa 0x1be4283826d10ea 0x11cc3758471018e 0x1b9407a86f70182)) (q (w 0x25e2089c0af0de6 0x1b744f080b30806 0x8241018519048e 0xaf406386f90dc6) (w 0xea437381070d6a 0x11cc37584710dda 0x127c51581ad0182 0x1ba407a86f70226))) (q (q (w 0x1b9425a81030cde 0x45605786f3000a 0x82428c82471141 0x4541ee86e311ca) (w 0x44c24f8a2b035a 0x30423884730dd6 0x41c35a81030cde 0x1425a80f50dee)) (q (w 0x1be437480af0de6 0x290c37f40c1818e 0xdbc13c82030412 0x30401886f7070a) (w 0x44e34386f68207 0x12bc08ac5a105f9 0x10fc298865a823b 0x43414386a7023f))))) (q (q (q (q (w 0x1bdc36b826d0452 0x1b9c10486ff01ea 0x31c37c80c10206 0x1b8a060c6e90d8a) (w 0xd0426c40c7823e 0x227429d835b0d26 0xd6c47140f5878e 0x30c34e83410f9e)) (q (w 0x3d423c893914be 0x16c429985b90366 0x128428f89f50b66 0x7cc52180c70df2) (w 0x9e436286ef0dc2 0xf1c1b780050dda 0x8dc114809d0d4e 0x2bc37986d7045a))) (q (q (w 0x43446d850d0dd2 0x46421040c78dd2 0x117c1bd88bf0a02 0x18c03b8307060a) (w 0x6f414382471056 0xdc03c40f580ba 0x26fc44480ff038e 0x3d453283fd00ca)) (q (w 0x2bc00286c50f96 0x824283851b0406 0x1a9c1b2826d0182 0x1ba4083810d0d6a) (w 0x1b9a01bc0c70dca 0x1f7c2e040f58f9a 0xf741fc83f312fa 0xd243e686e71112)))) (q (q (q (w 0x1437686c5096a 0xdc37c851f0de6 0x31c37280af0dd2 0x40c44f80f48207) (w 0x1bcc37480050dda 0x1be406386e5015e 0x31e0898037806e 0x3d615381271421)) (q (w 0x146c057800508bd 0x227a081c0c10a16 0xde450741138fbe 0x844089832f017a) (w 0x466285851b06c6 0x65c1df80ab0511 0x1e3c522864506ea 0x173c18a8a010326))) (q (q (w 0x74c3ec86510f92 0x147407e411f813a 0x134c23881090a8a 0xfe408f866f0d3e) (w 0x110c13c86ef0626 0x1b9428583490a36 0x1437684a10232 0x31c37c82030dba)) (q (w 0x82437f81030de6 0x1ba406080370dee 0xf8433f40fd815e 0x18d4337833d0802) (w 0x259c522411f8692 0x19441b9831509de 0x1244084811f0fb2 0x110c37786e105e6)))))))) (q (q (q (q (q (q (q (w 0x274285840d0a36 0x1bb425081190dca 0x1be410186dd000a 0x1ba408186f3018e) (w 0x30410486ff015e 0x2992063c0370dee 0x1efa063c0c701fa 0x31c176836907e6)) (q (w 0x30606080050a16 0xdc37b8a150dd1 0xdc3e686f8806f 0x2bc37980050dda) (w 0xde06086e70dd2 0xfdc3c883311049 0x7444e440af8a22 0xfec05c88b08183))) (q (q (w 0x7ec53a40c784da 0x13c04c80ca81fb 0x1c401d87fa809f 0xee199805b10ee) (w 0x1c041568ad905e1 0x24da081c059120e 0xdc438410987f6 0xbb41f88956806f)) (q (w 0x185c34b888a8233 0x49e09586fe823f 0x93a053c1e3014d 0x78c549412b83c6) (w 0x360f1800c8283 0x1d020a2c1e30df5 0xfb20a5c747000a 0x147c2aa87850642)))) (q (q (q (w 0x57e28f880e82af 0x226a0b1c511123d 0xaba0b7c237024a 0xe420b8c7f70f36) (w 0x1ebc3c989d50ade 0x5d601889b882e7 0xdda0bbc23911ed 0xaec52241799002)) (q (w 0x1ac433e871882f7 0x244c13d415d82ba 0xcfc1a287af0ad2 0x1e2c32181af0362) (w 0x101414f86c70d6e 0x29ca0c0c4a1088e 0x12842e888390ca6 0x237a0c3c2590aea))) (q (q (w 0x16720cbc44908e6 0xf1c0cb407380e6 0x6863248416833b 0x68e3c987af0fb9) (w 0x1ebc3c983e50fb9 0x1ba401b86f4834b 0x2be0578112806f 0x15f44d586971185)) (q (w 0x4843bb41138a3e 0x27420d841d0532 0x2fe28a80be834f 0x29120d4ca771285) (w 0x27ec50040938126 0xdda0d6c4a109d6 0x6dc01b41af8a72 0x6de271874e8363))))) (q (q (q (q (w 0xda0e3c20d006d 0x185405a41c9840e 0x4220e8c0b30942 0x68430941098a22) (w 0x68643e829f088e 0x20ea0edca0501d5 0x97c3cc87af0322 0x40e05281028323)) (q (w 0x1b1a096c12d006d 0xf1c0a541dd888e 0x52e21280050efa 0x10720efc77b0e51) (w 0x7862438459010e 0x3a0f1c205006d 0x14a42ae88750da6 0x5e42e341f18a0e))) (q (q (w 0x5e6211878f0532 0xda0f9c97b0aa9 0x49c01b41f788aa 0x7ee22d8036824f) (w 0xda0a1c143006d 0x147c0bb413f827e 0x7fe305854482ef 0x26220f6c86903d9)) (q (w 0x1392101c7f710d2 0x12c40228607064e 0x222022c44d13b2 0x6a451d408987f2) (w 0x19343d78a5d1186 0xf04336866b0f36 0x10144b084d30796 0x12841a4851f08e6)))) (q (q (q (w 0xf2c4b041a98892 0x23543d4420588f2 0x8262248768840f 0x137a0abc7af02ad) (w 0x43c356420d821e 0xfc41fb800e841f 0x5560aa80368423 0x26bc109c45d006d)) (q (w 0x87e52881dc843b 0x83a110c2130265 0x144408c420f8216 0x3061a880c08233) (w 0x5d2112c24d1239 0x23fc07242278996 0x28605080f481cb 0x36207ac23302e1))) (q (q (w 0x70401b40d987ea 0x7060e1803682e3 0xda0e1c1c5006d 0x73401b41c58396) (w 0x7360e780368397 0xda0ddc1bb006d 0x15401b41b98372 0x14e029803680ab)) (q (w 0xda0a9c153006d 0x53401b41318262 0x53e0a78036829b 0xda0a4c149006d) (w 0x6bc52d403782a2 0x1f3c04e829f03ba 0x13c2d341518f12 0x7aa0d7c035057a)))))) (q (q (q (q (q (w 0x5e04c80cb002e 0x12ba0e7c2bb043d 0x1c8a048c0910f86 0x1aba10fc005038e) (w 0x217a115c6a30caa 0x199211ac6b1156a 0x6f42ab423b8166 0x8f60dc8946837b)) (q (w 0x27c40e983b50cf1 0x63401a813b0636 0x28ec463842d0856 0x8dc3d7864d0942) (w 0xd629b8461045a 0x10241ed8a4d03d9 0x1fb429e876508e2 0x294041413b8a3e))) (q (q (w 0x1b441fd88888107 0xd8c05741ed8eba 0x102409888ba815f 0xac4247423f87b6) (w 0x1fd448888568483 0xcec34d42458f5e 0x25b44d182b707ba 0xe8c38542478a16)) (q (w 0x26844f640438086 0x1d4c0f38405088e 0x49c096823303a6 0x19c17341278242) (w 0x3ec07f80d501ae 0x8a409081e080cf 0x7940f481eb0ebe 0x14cc13141e183a6)))) (q (q (q (w 0x75611681d483cf 0x2362124c0531295 0xb5c44b424f8a22 0x95e20281dd082e) (w 0x14c425f817102c1 0x5c62af8561050e 0x96e05681af0721 0x4b402d81c10305)) (q (w 0x26dc4ae839c84c7 0x14442af856109fe 0x174030800e84cb 0x3a030c55700f2) (w 0x19400742678916 0x148c0ec821884ff 0x16e42c78533019e 0xfec13240cf836a))) (q (q (w 0x124c13141b584da 0x2a34290800883b3 0x8cc0398473119e 0xa9450c400984a6) (w 0x8660e2815480e7 0xcb40c1830706a5 0x1c2a0c1c05b00f6 0x9dc39042538eb2)) (q (w 0x16c0e0807a84c7 0x14c05e804680f7 0x12a132c2c90286 0x6e40d5404b857e) (w 0x12fc09f827500c6 0x7be4e681ee84eb 0x201a13bc2290be5 0x70443b4281845a))))) (q (q (q (q (w 0x156c032832b04e2 0xa0e36c846d0abe 0xa16029805505cd 0x15407380d505cd) (w 0x7344e5805d00a6 0xb9c02e82488513 0xb32081c103001e 0x241a145c333149e)) (q (w 0x43c46b42918fbe 0x272c13f80788527 0xa5c1a7800e852f 0x1a0214bc1cd1396) (w 0x85414b8037044a 0x85636c81c50cf6 0x8960f48ae903d5 0x2b2a151c8730e6d))) (q (q (w 0x7ba152c6d907f6 0x12414b41ef94c2 0x40615381008557 0x17bc327864904ad) (w 0xa7c0f4863d0b8a 0x12ec27c800e83d3 0x95e27384e109fa 0x1eac56583f104cd)) (q (w 0x108a133c6d90dfa 0x70c244812d0cc2 0xab61fc89c0854f 0x14a456586d30421) (w 0xd8c29481ff0db2 0x4cc39f42118752 0x2ec02142af8426 0x12840208255048e)))) (q (q (q (w 0x1d4c3b087570eb6 0x262c5098211055a 0x222444f83a91276 0x143aa850b06c6) (w 0x17fc157873f0db2 0x37c087853505c2 0x1c15687528083 0x1d543ad81ed0ec2)) (q (w 0xf743af8233000a 0x1cfc36c8889113e 0x1e0878041055e 0x22a020c3230115) (w 0x3c25d84e5069e 0x84c0dd867b0082 0x21a020c6d90966 0x1f3c3c781a70452))) (q (q (w 0x1244352869d0afa 0x10e1ee80890fea 0x9643cc85d90489 0x5542b38970810f) (w 0x64c26281210cb2 0x21c2df866b095a 0x1ab409a8137050a 0x1d5c224810b030e)) (q (w 0x10c009875b0942 0x78c3858259045e 0x1d6c0a085350a16 0x7ec00287550082) (w 0x9340ec40138ea6 0x9bc021870a8177 0xa1406a80f704a2 0x24840dc80630c32))))))) (q (q (q (q (q (q (w 0xe5c04483f90922 0x1d6c08586ad0176 0x86c35640438db2 0xb9a044c6d90216) (w 0x1e402c8327008e 0x354142819b0c32 0x18c0dc80f901fe 0xb9c0988154808f)) (q (w 0x11c05c80bd050a 0x29a03cc1fb0372 0x3ac0328059010a 0x58424880d7001e) (w 0x1e412188e71242 0x1c2c0c381350cf6 0x1ab405d80430112 0x7ec00984490216))) (q (q (w 0x1043ad836f0ea6 0x4e36c80050eaa 0x1e2432881cf0d35 0x4e434e869f0f9e) (w 0x9640c380a10fea 0xf740f1870b03a6 0x111420281410eae 0x1043ad80050eaa)) (q (w 0xb9c01381828087 0x3ac12480d5050a 0x704126815b01d2 0xb9a013c6d900b6) (w 0x2e405e8285102a 0x24840dc8063008e 0x61c0c0813508e2 0x9c10d870b04b2)))) (q (q (q (w 0x111408586ad0086 0x1d5c00287550026 0x1b64020875b0e66 0x4c15287608027) (w 0x16fa009c10f000e 0x1c2c0f2825902ae 0x1ccc3ab838503c6 0xf3c1e1875f0282)) (q (w 0x2a449740418ebe 0x12402a80cb05ce 0x142c01d812702aa 0x171c2c580050eaa) (w 0x9240a3814103ca 0x70c109800500b6 0x26440f1808b0e16 0x1d8436c83fb0212))) (q (q (w 0x1063af875b0082 0x2314466833f13e1 0x1fc3d640438942 0x21600287550ebe) (w 0x4c401b814f1269 0x64238841d0836 0x1414184fd0a3a 0x142c464875303f6)) (q (w 0x1c2c08586ad06de 0x2143b083fb03c6 0x1d7c11981410992 0x43c00380130082) (w 0x1e087875d041a 0x4e38f83c70e59 0x13e4390844703d1 0x1514273822909fa))))) (q (q (q (q (w 0x74c49e848b0ff2 0x84c0dd81e30e0e 0xf2404e86b90966 0x1c5c39183bf078a) (w 0x14d4002871f0e36 0x1c0e386d90992 0x1c6a00cc21d0752 0x1060e380138026)) (q (w 0x1c10e83a90032 0x258c24382568033 0x18bc2c68a6c810b 0xc4c0ee83710c96) (w 0x1534293800f08e2 0x3741148ae70ff2 0x111c202810103d2 0x19ec042883f0e42))) (q (q (w 0x6ec0f1870703a6 0x1ae425981850426 0xefc1e283c9013a 0x1c6c39287170e46) (w 0x132429a80050e3e 0x222400381c70db2 0x222402086d90032 0x6636c80070032)) (q (w 0x25b415b88310455 0xa641ee8349007a 0x10639084450e3e 0x143948723055a) (w 0x262c44f88890a16 0x71c36c83a906c6 0x8aa044c019000e 0x11a045c4490bea)))) (q (q (q (w 0x19fa023c0ff033e 0x48415d819315a6 0xc1402484230116 0x6e4031823d00e2) (w 0x1aac05d805d1242 0x78c2488707021a 0x1c5c29a83dd127a 0xd2400287230942)) (q (w 0x28636c81fb081a 0x1e603188a700f1 0x2484037849104fd 0x1b6405d867b00f2) (w 0x1e60dc8a9880df 0xf402c80550c52 0x78c08686ab00de 0xf141df854f0142))) (q (q (w 0x1414783c90d72 0x1be36c871f0e52 0x1f415d82c11509 0x40402482850116) (w 0x6e403181d300e2 0x1740f189210e0e 0x24f408686ab004e 0x27438b872507ba)) (q (w 0x1e2c23883c90d72 0xa3c38f8349080a 0x1ca400287230942 0x18c023407d8db2) (w 0x16402a8070808f 0x6e40318047007a 0x225436c80271242 0x11c41e486b900fa)))))) (q (q (q (q (q (w 0x1c7c1a484050f16 0x1439184a1051e 0x1bc41f87210e52 0x6404481c70e36) (w 0x12840f94047800e 0x1e2443f87d280df 0xf7414c88c70d3a 0x147c444889f0266)) (q (w 0x1cb439487230026 0x71c36c8005000e 0x89200cc019008e 0x246c0f740478afa) (w 0x19343d786710312 0x12842df85c50f32 0x6cc03682dc80fb 0x16dc19f82bb064a))) (q (q (w 0x128402184c50fe2 0x297c34f88230d42 0x59434640438892 0x10a036c47b1186) (w 0x1a942be806d03aa 0x112428f84a114be 0x2b2a021c51f13ea 0x71c36c872f11ae)) (q (w 0x235c444406d800e 0x1b40e386d90026 0x1c7a009c019000e 0x9a41434019838e) (w 0x92c31481b100db 0x6fa044c6d90e56 0x19f412440a18db2 0x3b4509810d0d62)))) (q (q (q (w 0x92c50280070e56 0x2844cd852d1332 0x226003872b0112 0x29e509870105cd) (w 0x9c34088f50205 0x1d4433d81c5050a 0x2f455d86d90496 0xb9c53889068173)) (q (w 0x2243ae40f79426 0x7600e813c8113 0x22407cc73b0d7d 0x17ec2b340898026) (w 0x149c0d9897d0b72 0x128411285db1196 0x97c09b8816824f 0x1e3c0c9816b024e))) (q (q (w 0x1dc43b4820900fa 0x49e0e9809d0e72 0x18642f18037106d 0x4fc03181ab0982) (w 0xf6c05d8681038a 0xa201bc6d90812 0xdc07486bd0292 0x49c28983db0812)) (q (w 0xd241ff810d0d62 0x1de41e283bf0a6a 0x1c395840d0a9e 0x1d1c1e486bf0cf6) (w 0x1b64009875d0112 0x4c003872b0cca 0x35c0ed854a8053 0x6cc51440378a5a))))) (q (q (q (q (w 0xefc22089df0b7a 0x12404540bb878a 0x2ec18982bb0c32 0x1f9a045c1c50942) (w 0x18642f1828500ba 0x1da409f81ab0982 0x5840c280630116 0x1a0406e8037024a)) (q (w 0x1dc401382d3053e 0x74c3b2824b0e72 0xf2435f87790692 0x1cac35881c50eba) (w 0x19ec1ff810d0db2 0x1c1e486bf013a 0x1cac3a386650eba 0x4c0448029000e))) (q (q (w 0x1d1c1e486bf0142 0x4c395875d0112 0x1a1c3bf4029800e 0x1c3958029006f) (w 0x23fc07d40298026 0x29c41480d50ea2 0xd8c28983a7047e 0x284c14840898db2)) (q (w 0x22413283f907e6 0x1a7c41188ee8113 0x1da41048a5f0086 0x1c39583490112) (w 0xf3435f83c70e8e 0xf2c1e0810d0d62 0x10e3bc87710e72 0x1a2c0d587af131d)))) (q (q (q (w 0x23fc3f68063027e 0x9942e482291056 0x1da2044c6d9038a 0x10c3b280890352) (w 0x1c395810d0d62 0xf1c3a387390ee2 0x19943bc83cd0d7e 0x1df4003872b07fe)) (q (w 0x10e009875d0052 0x23a402c80551369 0x39407340898db2 0x1b6405180d50ea2) (w 0x1a0434788ec8117 0x14c0ae80c1052e 0x20a404582e700be 0x1b6408686b10112))) (q (q (w 0x1c395875d0e8e 0x1df41e383cd0d7e 0x1740de40a78eba 0x10a05dc6d906a2) (w 0x10e0098029014e 0x1c39580891575 0xf1c3a383cd0d7e 0x4c3ae80290efa)) (q (w 0xb9c01f8162814f 0xfec13680c71052 0x7404c81ea807f 0x29c01f401d827a) (w 0xf3435f80430efe 0xa43be83c70e8e 0x4c003872b0eba 0x1240608ab4800f))))))))) (q (q (q (q (q (q (q (q (w 0xa62cf82fc8027 0x3da021c2a11351 0x1d7412587510172 0x16402a832c8093) (w 0x71403280ff1052 0x20a400f80ee80cb 0x1741cf80ed01d6 0x71403285e30516)) (q (w 0x100427587b8803f 0x1a0400f83dd0fa2 0x19ec08686b1004e 0x1d1c04e824b000e) (w 0x1de41a487690092 0xebc01b86d90eba 0xf62053c0f90092 0x8c02a861901ae))) (q (q (w 0x1a040e2829500ca 0x89413540238db2 0x18c40c8857d0f5e 0x1f4420084eb0c76) (w 0x9c01140b983a6 0x92c1d7810d0d62 0xd2405c83dd014e 0x1243a3809d0ef2)) (q (w 0x9e407c80df0a6a 0xdc00387710eba 0x1ec414040238cca 0x277c013c7f11476) (w 0x30c23d83e107ce 0x1c513820512c2 0x1de44fa87390ee2 0x1da43bc82090a3e)))) (q (q (q (w 0x20a404582e6806f 0x1ac413280498112 0x5340c1408b821a 0xf6c204812d0d7a) (w 0x153c3bc80110eca 0x714143806d0d02 0x1b5c114810d0d62 0xdc289808b0e8e)) (q (w 0x8c3be80f9000e 0xfa01bc6d90eba 0xfe08686b10112 0x9b406c83af003d) (w 0x8a408686b107f6 0x3e401f87470dae 0x14443ae80230efa 0x5c200fc0370efe))) (q (q (w 0xfec13682751056 0x144400f810d0d62 0x1d7407c80370efe 0x2aea00fc6650db2) (w 0x3e400f875d042a 0xde40989888047 0x1ac402d82490091 0xfe0e5875d021a)) (q (w 0xe7c02a80f302b9 0x1ac4340868f1246 0x54c40640898db2 0x245426380890182) (w 0x434358803b00b6 0x1b4340803f075e 0xdc11481cb050e 0x3e4127877f0a3e))))) (q (q (q (q (w 0x1df4003875d003e 0x12201dc6d90046 0x19400788ed00be 0x2ec024403f8d1e) (w 0xa1a01fc03f00bf 0x16402a807101e6 0x1a3c007829513a2 0x1b6448b85130396)) (q (w 0xa5407880ea80b3 0x30402e807700aa 0x1241d7805906a2 0x72c08686b104ca) (w 0x1dfc28f80370452 0x1df43ae80f9049e 0x7c01d80070046 0x8dc2d640238db2))) (q (q (w 0x24542f1403b845a 0x23fc340870300b6 0x434358805f007e 0x8c046809d0e8e) (w 0x3e400f81cb0eba 0x7e40486650db2 0x10ac4b382c11489 0xa2011c64d0fb2)) (q (w 0x6441bb803b0542 0x161c2c287f70f9e 0xa628f809d006e 0xfe15088330085) (w 0x16c41bb82a10121 0x16fc2e381911002 0x166c2d04043813a 0x74c00b82fd0222)))) (q (q (q (w 0x4440c88ada8093 0x47415083770c1a 0x29b402180490156 0x13bc01a4049813a) (w 0x1f3c3cd83730a76 0x47c28f85870b0a 0x1b6412140358b1a 0x16636c882a80ab)) (q (w 0x181a02ec6d911a5 0x1b6425c405f8db2 0x1b636c84b280cb 0x3a2038c6d915d5) (w 0x1b6413840778db2 0x22e36c88888113 0x2b2a048c6d90211 0x1b6402240a78db2))) (q (q (w 0x19e36c8066808b 0x5c2041c6d90105 0x273c31340bb8db2 0xcf2060c363065e) (w 0x1c7a063ca590f8a 0x45206bc1c71156 0xf840e9893900fa 0x62448d816880fb)) (q (w 0x175432687af0ce2 0xddc30b860d0c26 0x2e4086807d0536 0x78c383807d83a6) (w 0x1c8c25087250e2e 0x2741a4803f000a 0xfc250807c8173 0x1034312809d0692)))))) (q (q (q (q (q (w 0x1c9438b80df0a6a 0x6ca03ec0050e46 0x23ec26d85bb143e 0x11d432686711272) (w 0x18343098125021a 0x21f40d089190f16 0x366390883f080a 0xd2404e84a100fa)) (q (w 0x1c6c14787230e52 0x140e387170e4a 0x1e9c00c80d70752 0x1a0c256895480fb) (w 0x35e0e985d50afa 0x35c30b817b01c5 0x61c1178139026e 0x1ccc0f1870b04b2))) (q (q (w 0xea439f809d0eae 0x37600287550892 0x74c117818f04f5 0x1ebc38584ad14fe) (w 0x184c0f185d50afa 0xd1419f86170c1a 0x374150803f06ee 0x112404e87570e66)) (q (w 0x1cfc00287550942 0x1c087875b0752 0x1c03e8901003e 0x27d4013407d803e) (w 0xf84100870913be 0x258406180c708f6 0x11241a4851f040a 0x1cc43a187450e92)))) (q (q (q (w 0x10a013c7410e36 0x37604e82fd14da 0x37406fc1e3108d 0x1684094857b045a) (w 0xd4230847b1272 0x147c061820512c2 0x112401f88ad032e 0xa8c1a4809d043e)) (q (w 0x141d480270692 0x43c00f80070056 0x13bc011402780fa 0x5dc04b868b0d22) (w 0x1124250809d0472 0x27d42cf803a8047 0x25e116851f01ba 0x30e3af85c30031))) (q (q (w 0xea400380270e7e 0x1d2a013c07d003e 0x1f4013876109f6 0x22aa013c01f0752) (w 0x1a1c46b86ab0506 0x142c002810d021e 0x1f600f85290a9e 0x22403340dd804e)) (q (w 0x19e098812d007a 0x108c4e684710f65 0xa6414d84eb06b6 0x1a0a071c37706e6) (w 0x29b408e80ab152e 0x185c2ea858d0afa 0x1c1c0e9806701c6 0x1f4c390822d046e))))) (q (q (q (q (w 0x67436b81e3007e 0x1cb446b88ab051e 0x71c38b87250e46 0x21ec2a78005021e) (w 0x1c00f83a9004e 0x77a033c34901ba 0xea406e8067038e 0x27443d4067803e)) (q (w 0x19e00f83a900ce 0xa7c1bb87fd10fd 0x1cfc15280c28157 0x7c1d4800700ce) (w 0x71c00f4027804e 0x14087872280cf 0xde405e80c08187 0x7c285887b1156))) (q (q (w 0x30649d885c817b 0x1dd4392825900dd 0x1be23084670c7e 0x20c052804106f5) (w 0x43c45580c10e5e 0x2f443d83630a16 0x7c01380c3003e 0x2e4397404180ce)) (q (w 0x2962068107021e 0x1284439810f01b1 0x21e404e84490692 0x11240378041014a) (w 0x7c03380c30692 0x19c4288535000e 0x2960fd851a8083 0x43c39681a90e41)))) (q (q (q (w 0xd24224806f10e6 0x104052885110f2 0x9c00f850b0186 0xd8c0ff404180ce) (w 0x1f402040678a52 0x1f628580a480df 0x6d2052c01f004e 0x9c00f80b9800a)) (q (w 0xa4c04540bd8082 0x112422587628183 0x3062a780c08187 0x43c39682630e35) (w 0x142c05280bd0182 0x1bc0208027003e 0x1bc05c885080df 0x10600f80270082))) (q (q (w 0xadc054879f0d35 0x142c12c83a3048e 0x1d843d684a106c6 0x1f43a987550e3e) (w 0x1be3ad81c7000a 0x1bc08c80af00cd 0x143aa4067800a 0x11c42a3867880df)) (q (w 0x1cc0ee862f0452 0x1924536878f12ce 0x184c2c6857d0c9a 0xddc08086170c1a) (w 0x1c8441f809d080a 0x14061871b0e4a 0x50443e407383a6 0x18343a980a58e7e))))))) (q (q (q (q (q (q (w 0x1d8400280c3010e 0x1bc0e3870b00e6 0x1c0f1806700fa 0xa9400f80270082) (w 0x19e020801f0eb6 0xdc10180c51589 0x8cc0e9851f04b2 0x259c3f58a8c80df)) (q (w 0x1734327869703ea 0xdc2bb857d09d2 0x1ce11981d303ca 0x11cc20a82d112c1) (w 0x1c8439787230942 0x1b3c00540878186 0x1bc3b6876700e6 0x144c681c7010e))) (q (q (w 0x1d7c03e87ad06c6 0x10403381ed0eb6 0x2e00f8007004e 0x1db43b180110e81) (w 0x1d9c04e80aa8023 0x170c3a0406f8e96 0xd3401f407d8e46 0x8b411b80970092)) (q (w 0x2740118035006e 0x147c03f871b0e4a 0x170c39740238892 0x170c38340358e96) (w 0x1f401a80230e12 0x1420681e3131a 0x2fc0a287088047 0x28ec0d683dd04a2)))) (q (q (q (w 0x19343d787d914be 0x128403f868b0d22 0x44119806f107a 0x71c01180c3010e) (w 0x1c3af850b000a 0x7c0208067004e 0x170c39440118016 0x1c0088745038e)) (q (w 0x7c02080670ebe 0x7ec4a640118016 0x1d4c0a080aa8047 0x1401187550e7e) (w 0x1d7c00580110eb6 0x9c00f800700ce 0x6340f3400b8082 0x19ec0dd80848023))) (q (q (w 0x180408386b900aa 0x71c109821d0752 0xbcc238892c8047 0x48434a84810a76) (w 0x10c04981931002 0x25c53685b3002a 0xa411682370076 0x103438d809d0dae)) (q (w 0x31c4fa87250e2e 0xab44d140158a3e 0xea4120837f007a 0x20c156889e804f) (w 0x57c35c8015004e 0x13240e980230e5a 0x140e387230426 0x1c7c0e3872f0c4a))))) (q (q (q (q (w 0x8a44014015838e 0x15f4324878f03ba 0x27443e86170c26 0x87439083a90e36) (w 0x87c4568023838e 0x24f40454027802a 0xa2405181028053 0x73401482e505d2)) (q (w 0x1c6c35c810d0d56 0x1c94397806902be 0x87c20281d3038e 0x9c448801f0016) (w 0x7c0058007002a 0x11c413b86b8802b 0x7c00a80de804f 0x28f200ac01f0032))) (q (q (w 0x4b42e384231002 0x121c11480910f1e 0x78c38380230c02 0x71c396871b013a) (w 0x8e1098133043e 0x1224096822902f1 0x1aaa014c09d054e 0x27c3c781dd004e)) (q (w 0x17bc2be8649121e 0x54430b86130242 0x20fc223887d0342 0x2440e180290e42) (w 0x1c8c312871b013a 0x4cc0028023038e 0x1c00a80190426 0x29fa00ac00b003e)))) (q (q (q (w 0xdcc52284eb0956 0x1ebc2c5880114da 0x1d5c0f085bf0b8e 0x5043d680050eaa) (w 0x88408787610e7e 0x1c2412987128047 0x62409280d6804f 0x40450885d50c9a)) (q (w 0x96430b860d0c26 0x111c14f814103a6 0x1cfc38580a5080a 0x1d843aa87330eae) (w 0x8c00281e30ea6 0x7c003810f0442 0x1daa011c0150016 0x5201ac7410eb2))) (q (q (w 0xa4048403d821e 0x1cfc22c81e30e16 0x26b43d640298442 0x1d4c05286170afa) (w 0x884133875f0e7e 0x54003803d0052 0x1e00f800b0046 0x16fc14283670275)) (q (w 0x13040d186190d16 0x4fc03181ab093e 0x714143822900b2 0x180c128810d0d62) (w 0x1d1c1f281d30166 0x1d3c3e68769044e 0x1afc3328779000e 0x1da4006877d079a)))))) (q (q (q (q (q (w 0x1dfc3bc87cd075a 0x1cac3ae80070e9e 0x1da43e6875c8017 0x56003874f001a) (w 0xbfc17b87d505f5 0x28c441387e0803f 0xfac4cf83d28047 0xaf405a801f0762)) (q (w 0x5d43b887390f9a 0x1da410484a10e9e 0x1c3a7877d001a 0x4141ea401f8efe) (w 0xf2c3ae4029821e 0xfe1e0875c807b 0x1dc439c803d0052 0x22343bc800b003e))) (q (q (w 0xa63bc800b003e 0xe2c01984f30035 0xae419f83250722 0x233c003874f0e72) (w 0x1a843cd861d10de 0x44c3eb869d0d3e 0x147c01484a707d6 0x1ce4005801f0466)) (q (w 0x1d3c3bf87790ee2 0x543be400b800e 0x199200ac77f0ef2 0x98200dc5511462) (w 0x25dc04c898903aa 0x15c42f081950f0a 0x4441a682d8803f 0x1ed400e81af138e)))) (q (q (q (w 0x28c412f81f90002 0x80438881d30166 0x15f42c685d50e56 0x169434888230d2e) (w 0x15c42cc85fd0bd2 0x1a2c18f87710e72 0x1c3a787790efe 0xe24065400186de)) (q (w 0x14402582350446 0x1c3a7873900d6 0x1a4441186970b1a 0x1c440168110803b) (w 0x1cac00f801d0402 0x1ebc3c986970afa 0xb8c34a863714aa 0x1dc439c85710b32))) (q (q (w 0x2c29f868b063e 0x1c3a7877f0a3e 0x543bc84730896 0x1a5431b8a550002) (w 0x1dfc00a851f0a7e 0x1c3a787790016 0x1cac00d84d28003 0x1dfc3bc834508f2)) (q (w 0x1b0a00dc0070e9e 0x20b412e809902da 0xc0c01b8a3104be 0x1edc10082990e22) (w 0x1c3a787710886 0x15f42ea86930a6a 0x1dfc28f853f0d2e 0x1de41a2847905e6))))) (q (q (q (q (w 0x5ca00ec7650812 0xf6c10087110166 0x6c00fc77f0e9e 0x1a5c2ea872b003a) (w 0x14fc34986710d16 0x1d94003877f0a3e 0x1c444ca80368037 0x1340d982010b72)) (q (w 0x23cc47882df02ce 0x112c14e85a91552 0x423c83450036 0x1ebc3b4872b0e72) (w 0x19c434888230d16 0x147c29f86950d26 0x1de4005877f002a 0x442987468003))) (q (q (w 0x1d3c29f86910fb2 0x5428f800b000e 0x12a401140018efe 0x8b41f58a2313be) (w 0x207c3eb401b846e 0x13c253803b09ee 0x81c2c289df04be 0x1c44059801b003e)) (q (w 0x1d3c3b887390402 0x1cac3bf851f0ef2 0x1d9411b80070ed2 0x175a00ec001002a) (w 0x1a4c3d7831f0ce2 0x112c23988bd0d16 0x1d3c3b88739003a 0x1dfc28f87790016)))) (q (q (q (w 0x411b822d000e 0x29543ae4001802a 0x11e429d86950c6e 0x1d3c3bc877f0a3e) (w 0x400a800b000e 0x334091899c8003 0x2aac2ef858f0006 0x85c05980b104c2)) (q (w 0x46c0568785032a 0x15f43c987af0772 0x1dc439c86970d16 0x1d3c1af83e90a3e) (w 0x45c01d4003800e 0x81c08d825f0c36 0xfa428f81d30166 0x105429f866506be))) (q (q (w 0x1de400587710006 0x1dfc39580150a3e 0x6003874f0002 0x14fc345823b10b1) (w 0x109410484a10a3e 0xe003874f057a 0x6c4f8834512c1 0xfac1f4851f13ea)) (q (w 0x8240018665045a 0x1d3c3b88739016a 0x4212872b000e 0x1de43bf80150016) (w 0x25bc07c400195c6 0xe39580010efa 0x2ec2b084bf00b1 0xffc3ae400b8a1e)))))))) (q (q (q (q (w 0xf74136800a802b 0x3f412d400b8d7e 0x1e4c52486710b16 0x16fc2e285c70f32) (w 0x6e0598989093a 0xafc05b87951131 0xb8c06486da803b 0xe0c14c801d0446)) (q (w 0xd24059801b011a 0x1ac409082188037 0x43441681430072 0x7f43e585bf05ce) (w 0x110c1698409047e 0xf341d686bf0036 0x143c3bc87710e72 0x1c3a787110002))) (q (q (w 0xf4001872b0eba 0x563b48003002a 0x6e05981d315a9 0x2e000800b0e55) (w 0xc00a82390ed2 0xeec00b817e803b 0x17342e987f70b16 0x74c1e5801b003f)) (q (w 0x743ae82370166 0x1dc439c8711002a 0x1c000854f0e9e 0x80439540158006) (w 0xc01f8015003b 0x540a5875c802b 0x563b480030a6a 0xb5450f849f02d1)))) (q (q (w 0xe3c0fc80cb0aca 0x186c336851d0a46 0xdc08685cd0b0e 0xd2405981d30aee) (w 0x3b418685e28047 0x28742b28059097a 0x9b428783830f4a 0x41c35f808d06ca)) (w 0xf74136802307ba 0x1cac3bc874f0ee2 0x8e38880070a1e 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139654621691957),(1,1117024657305239605),(2,2040039),(3,1761333),(4,19084645202558091937032809702182296596117043652447142964142084),(5,74962256293646134436864028),(6,139103723774005),(7,14631420108),(8,38085074315869460088848423),(9,9150670540783029035017),(10,9150665980551841185845),(11,11364455386441161293829),(12,16710893632),(13,6287858970061661988773336017444908),(14,16644497472),(15,51675888504316523062869037399083991062),(16,16711860310),(17,190836309721705194620091463085134549328865017477955637),(18,64685353331873199203819573),(19,9298113876330537205813),(21,136905304703040),(24,16979255381),(26,76170813092814747005886517),(27,37783433282875301598502932),(34,9408924972111030304961),(35,71946980553112057894194050500774821908),(39,153935184838661),(41,9731907719),(43,70126220897272134661693519),(46,1148553159809286316),(47,1148550411634352305),(48,65894131807251809006846087),(50,631422266376491898638158921885),(54,139104395575453),(56,139104999555229),(57,2535581006038571652195110644785172),(58,14227767361),(59,1139506373773656209),(60,96216999362696),(61,936843840786145416),(63,38388006967746290789048373),(64,126033542186047456325828627),(68,17114325164),(77,16711385185),(80,139104395731101),(83,140204713124062),(103,312047864807224770123569977191680805879127891995934736),(105,114859316620756203868667949),(109,38388006954214600514904086),(122,15385147566805177770004),(124,2031772),(149,9298023808194401632309),(151,8681183309035657821827841908973588),(158,11953940565911115702276),(172,1806001728584532012),(183,4612194981816908029997),(185,1022608598670229526448183894038),(186,8322211925),(190,851275447866179732),(204,3481929),(210,15237582622516415488022),(219,12618689956779578343446),(220,11879702673),(224,11879686289),(227,2040001),(228,1581108),(229,16174817457),(230,16174686353),(232,38387564205356126589952055),(235,15385134050510213914643),(241,2039991),(242,11363757335096324431892),(248,1148557009912373438),(251,16175145191),(256,1581239),(261,2039860),(262,1278017),(263,1179713),(265,16712081641),(271,16710942784),(273,1842008535035191302),(280,3837386685926659776550),(285,136352394567703),(292,96766755176583),(313,13208945174268498190406),(320,1711436584052023349),(321,631424986976148929156377452689),(322,9799082121),(324,1085480220675440785),(326,8376949636931804880066890956980228),(327,1080990367291875392),(331,1085487367500996744),(340,945896811412547764048678862926),(341,1085487367500996617),(346,136903425425472),(354,468430991934283783),(359,126458200121478),(369,15053020595190753755202),(380,114860939934234693262360653),(381,1477237858623922246),(388,131957436063885),(391,14093884498192760496175),(401,9335137996364336988305),(406,932341889620869256),(412,589328980125787105439928926342),(419,8377266591295115421459993787416598),(434,140202431127709),(455,1540298698364862486),(461,3121495),(477,3514711),(524,940937797626638517488289628182),(532,846789374361613980964590379047),(588,140203907473601),(590,3210012724991399206932),(599,1823994134176776196),(615,72544035543912610829885504),(616,1657456611449176161),(635,14648255077280829849604),(688,140203706269886),(693,311992929976338370547801489474),(694,1787965337157812228),(702,3547445),(703,3800443658184346230804),(709,3514649),(710,3547417),(726,1783483730447679532),(728,1819512527466643500),(729,1842030525603495980),(737,563000536660975669),(740,959370085260206214),(746,3547447),(753,136354073264332),(754,38385793119740276307787798),(770,17114833069),(786,136902083084342),(789,1720444882952609847),(809,3481959),(818,16644579382),(824,3481969),(825,1612349146651205719),(836,15237402456538739040278),(852,1878069771338743868),(857,1932092074602184724),(874,12214345782),(881,140200686092464),(925,2031645),(940,563003285440045109),(951,1711436584253612092),(963,1540282755446382614),(967,1387155418501275701),(969,3383639),(973,3416445),(976,12655038443398636167190),(977,4686035996358532931639),(980,1396149973036736534),(981,17114833132),(982,16710893622),(990,436896998315450421),(995,3800421139085556629524),(998,572019281996030039),(1003,1720444885033402462),(1019,3416373),(1046,1387141674270367780),(1050,1139532766214004893),(1059,136901411995702),(1061,106114683756605),(1068,124825649627337670324174870),(1074,28412966863738020437475350),(1075,3468379737511575330854),(1089,563000536660934709),(1098,105562780737600),(1108,105563586043968),(1113,3210116313280722427957),(1114,26297162157928486757777430),(1115,136903559659584),(1116,1148557009711120574),(1134,16912449601),(1148,1148555360443285615),(1150,8781650092566125265041),(1152,17046683713),(1186,4686035998007800348727),(1188,1148557009711145135),(1194,421967749342159459622661963987299036446724),(1199,1585329197751713884),(1201,139105000104165),(1220,1387141674270367764),(1222,67),(1226,1769950940997263366),(1238,11363757346092111814709),(1246,3800421137435417001991),(1250,11437553330685716389941),(1258,15237433991081509568534),(1266,1860038328989499447),(1268,15385147558008279416877),(1269,115465033918153988346748983),(1272,309519165997544756919495245870),(1274,4686022490505305563183),(1276,153940821983252),(1289,117108525670534),(1291,1540287703248683030),(1304,1396163717401862197),(1316,1860038328989442086),(1317,12618144956902162350135),(1329,32040297616812779986280454),(1334,153935319040007),(1347,227056332455986),(1357,1148540514217754688),(1373,16644178017),(1393,2031681)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2540097 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x279452482810021 0x18cc318879b13d2 0xeb41a480230802 0x153c3bc87710eba) (w 0x543b480030002 0x1c3a7871103a6 0x4444187468023 0x2a008c0150006)) (q (w 0x6a005c0030472 0x8e11b863b0baa 0x2c011895f0eb9 0x42a787790ee2) (w 0x1d3c38880150ed2 0x8040018011000e 0xeec1c7400b8e56 0x460598037025e))) (q (q (w 0xb7423c86a90bdd 0x4411180c905c6 0xb1415e87710e72 0xd2422480070e9e) (w 0x1e6c1dd84188023 0x6c4f885cd0ba6 0xffc008822d046e 0x1dc439c83df07c6)) (q (w 0xaf411881370166 0x1d7422480070e9e 0x153c001800b0e22 0x4ba008c7790002) (w 0xaf41a482dd0192 0x6643ae80158892 0x440db861f0776 0xc000854f0ee2)))) (q (q (q (w 0x1c44003874f0166 0x43c00e87790016 0x1dbc1cd8a168003 0x17bc17d400386be) (w 0x11e44ca807301ea 0xc1f7856b0c5a 0xaf416282330166 0x6000875c8007)) (q (w 0xb0c3c9856b0f0d 0x8cc4d688b30b7e 0x28407c400b82ea 0x2552008c72b0002) (w 0x34c00b842703ae 0x147c0e981f90c56 0x199400bc7d70f36 0x16342be86a3061e))) (q (q (w 0x188c30d83bb0baa 0x1dc439c83e5036e 0x1da4008877d0e56 0x2622008c0070e9e) (w 0x16143fb86891096 0x1d7200dc0cb0b0e 0x2aea008c77f0022 0x6c046875d0512)) (q (w 0x1afc1b285e30026 0x1d3c15e81cb0e76 0x19940008499000e 0x4639587690022) (w 0x7e4432835f003d 0xbe453680d314c6 0x1a2c2c285bf0c62 0x74c21281f702e6))))) (q (q (q (q (w 0x97412f83e50a3e 0x7dc02b4013928a 0x219c15487d7026a 0xeec01782bf0d46) (w 0x16cc27b856d0cd2 0x1a2c2df80d30b5a 0x4c04c808f051a 0xf944a2825f04ba)) (q (w 0x74c21284c90a3e 0x1b8c0fb80648027 0x4c3bf804500be 0x1ce438881070d7e) (w 0x343be80010ee2 0x4410080070e9e 0x212a006c75d0e56 0x171c518878f0396))) (q (q (w 0x438886b30ba6 0x1c3a7809d0e56 0x1cac00687470402 0x1c3a7872b0476) (w 0x34c067400195c6 0x62c3fb879b011e 0x179406d85cd093a 0x74c05989c504b2)) (q (w 0x342006c51f0466 0xd8404080e10766 0x5642d88593095e 0x4e0e380008023) (w 0x6e385844903a1 0x7635d81050031 0x200fc4cf0e5d 0x76000801d0136)))) (q (q (q (w 0x8e0008007116d 0x140e3801f0e3d 0x22447c40298042 0x141c1a3866b09a6) (w 0xb629482bd0692 0x11c401680b30c49 0x1cb414787ab0c0a 0x87c01481c70e3e)) (q (w 0x1c0008021000a 0x1d52014c0010056 0x6a016c005021e 0x6e01687cd03c6) (w 0x1d4a017c10f0051 0x7c432988b904e6 0x2cc1c8861f0112 0x29c302870b07ba))) (q (q (w 0x78c15e84490a0e 0xb400d802f0ec2 0x1c00080210052 0x158418480608037) (w 0x2242e481b900f2 0x861b2812b00ba 0x3c50983050701 0x1ec0e0832d0492)) (q (w 0x13fc298802100b6 0x2372010c3650506 0x1d6a00dc0290036 0x6e00d8029021e) (w 0x62014c21f0001 0x8c00080290f9a 0x3540be812a8053 0x14c1428a130b92)))))) (q (q (q (q (q (w 0x1414180210a62 0x141c00d8535003a 0x7c08686ab0002 0xf740008005038e) (w 0x134400a401d8046 0x187c1dd81990ce2 0x112415e80b30722 0x87c00e80130c4a)) (q (w 0x400d80230052 0x43c00ac0010032 0x79406482dc8033 0x128c42c85bf0bda) (w 0x1fc0598003067e 0x543d68449057a 0x400287550036 0x1c3a687570e66))) (q (q (w 0xd1409e40038032 0xb7416d85eb02de 0x9f406482230012 0x1ea402781e5105a) (w 0x15f43cd81990ce2 0x186c30f85d50b1a 0x2cc16283910c46 0x1eb422482bd0466)) (q (w 0x6c00a836f0006 0x1ccc00080050eaa 0x1c00c874d0eae 0x4087802a8007) (w 0x32001c0030eb6 0x263d183e90216 0x71c38f87bd0e35 0xc00081e3108e)))) (q (q (q (w 0x943a6400d8046 0x6601a8754802b 0x1cfc45981e3004d 0x6411982bd021e) (w 0x5400080050a6a 0x1c00d8003001a 0x16fc543800a8007 0x74c4d680b3131a)) (q (w 0x170c1e183cf06b2 0x1d3408780228017 0x225438f400d800e 0x1c8200ac001038e) (w 0x154c339851d12c6 0x1a8c12881ab093e 0x1e8403181350ca6 0x1dc433861f0776))) (q (q (w 0x1cb435c83e51496 0xaf400081c70e3e 0xc0e6800d0166 0x5604a808d002a) (w 0x188c3d08107008d 0x544338391026e 0xf9415e81d30166 0x1c7c39187250e0e)) (q (w 0x78c00680050026 0x252403840158002 0x141c00188a90037 0x1cb439785290002) (w 0x5600a80130e3e 0x1e4c0d2842913a9 0x1a8c00b401d87ca 0xeec2c285bf0baa))))) (q (q (q (q (w 0x292c00e86230c36 0xf9415e89f50166 0x1c7c39187250e0e 0x3428f80050026) (w 0x5400081e3131a 0x32c15586aa802f 0xd94097858b021a 0x76059872f0e4a)) (q (w 0xb3c25b834f11f9 0xa240298a9b001e 0x1c08686ab052e 0xd940018001000a) (w 0x1ae400e808d0e5e 0x1c1c001800d020e 0x78c15a80130e3e 0x5600b80150002))) (q (q (w 0x8b411b81370021 0x22cc45a861b0542 0xaf42bf8a170f8e 0x26f4059809d02ea) (w 0x1c8c38b835903a6 0x1c1c3928001000a 0x78c00a8013001a 0xd3c19c40118002)) (q (w 0x3c03180530976 0xc8c41a806d052e 0x1ab41ee875f039a 0x42c1c880090d76) (w 0x132400382bd020a 0x1d5405980030426 0x1a944f58757000a 0x27142e983bb0baa)))) (q (q (q (w 0x1cfc0008011001a 0x17541dd86a513d6 0x3400889c50ba6 0x4e4808010800f) (w 0x1d7c35d85290035 0x4140018013021e 0x43c00840158022 0x560038014802f)) (q (w 0x1c00a85070025 0x27e414b40138002 0x834107858b06ca 0x5605981e50b8e) (w 0x3c25b834f09c9 0x83c1b281cd0512 0x23404a80170d76 0xc1098901002a))) (q (q (w 0x1d40088001001a 0x1b5400380110026 0x1e00081e30022 0x1d5c08280090015) (w 0xc264870b0032 0x5d43ac803106de 0x4002800d0022 0x600081e3000e)) (w 0x72439540038416 0x1800115c6 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h20 h28 h36 h44 h58 h59 h64 h79 h92 h100 h110 h112 h122 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2540097 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u92 Z1425 92),(R (R Z2456 u44 44) u64 64),Z3668⟩,⟨Z429,(R (R Z1628 u28 28) u64 64),Z2776,Z3841⟩,⟨(R u79 Z776 79),(R u37 Z1915 37),(R u121 Z2942 121),(R Z4047 u60 60)⟩,⟨(R u85 Z1112 85),(R (R Z2168 u110 110) u122 122),Z3375,Z4167⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1484 85),(R Z2592 u122 122),Z3722⟩,⟨Z479,(R u36 Z1727 36),Z2811,Z3884⟩,⟨Z883,(R u37 Z1972 37),(R u57 Z3111 57),Z4071⟩,⟨(R u85 Z1167 85),Z2219,Z3495,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1530,Z2645,Z3773⟩,⟨Z558,(R u36 Z1775 36),Z2851,Z3960⟩,⟨Z971,Z2019,(R Z3183 u58 58),Z4117⟩,⟨Z1219,Z2332,Z3564,Z1219⟩⟩,⟨⟨Z333,(R Z1574 u15 15),(R u37 (R u21 Z2710 21) 37),Z3817⟩,⟨(R u16 Z675 16),(R u37 Z1875 37),(R Z2907 u128 128),(R Z4020 u20 20)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u57 Z2080 57),(R Z3261 u128 128),(R Z4140 u112 112)⟩,⟨Z1282,Z2385,Z3610,Z1282⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u92 Z1433 92),(R u121 Z2516 121),Z3680⟩,⟨(R u65 Z446 65),(R u37 (R u1 Z1666 1) 37),Z2792,Z3868⟩,⟨(R u16 Z792 16),(R u101 Z1935 101),(R u121 Z3027 121),Z4054⟩,⟨(R u21 Z1131 21),Z2188,Z3436,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z70 65),Z1500,Z2613,Z3746⟩,⟨Z512,Z1737,Z2815,Z3901⟩,⟨(R Z906 u20 20),(R u101 Z1986 101),(R u121 Z3132 121),Z4075⟩,⟨(R u85 Z1171 85),Z2252,Z3517,(R u85 Z1171 85)⟩⟩,⟨⟨Z141,Z1541,(R u36 Z2653 36),Z3780⟩,⟨(R u16 (R u12 Z576 12) 16),Z1811,Z2859,Z3987⟩,⟨(R u92 Z1017 92),(R u36 Z2028 36),(R (R (R Z3207 u110 110) u122 122) u128 128),Z4122⟩,⟨Z1223,Z2342,Z3570,Z1223⟩⟩,⟨⟨(R Z349 u69 69),(R u79 Z1587 79),(R u101 (R u85 Z2736 85) 101),Z3825⟩,⟨(R (R Z720 u80 80) u110 110),(R u101 Z1891 101),(R u57 Z2923 57),(R (R Z4025 u20 20) u112 112)⟩,⟨(R u21 Z1080 21),(R u121 Z2102 121),Z3318,(R Z4151 u60 60)⟩,⟨(R (R Z1311 u28 28) u58 58),Z2394,Z3635,(R (R Z1311 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u92 (R Z1443 u76 76) 92),Z2551,Z3710⟩,⟨(R u12 Z463 12),(R u101 (R u65 Z1692 65) 101),Z2796,Z3876⟩,⟨(R u16 (R Z801 u15 15) 16),(R Z1957 u110 110),(R u121 Z3037 121),(R Z4062 u60 60)⟩,⟨(R u21 Z1142 21),(R (R Z2195 u44 44) u59 59),Z3445,(R u21 Z1142 21)⟩⟩,⟨⟨(R u1 Z91 1),Z1512,(R Z2619 u59 59),Z3758⟩,⟨(R u12 Z521 12),Z1758,Z2837,(R Z3915 u60 60)⟩,⟨Z925,(R u101 Z1996 101),(R u121 Z3144 121),Z4081⟩,⟨Z1197,(R u37 Z2278 37),Z3524,Z1197⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1553,Z2677,Z3787⟩,⟨(R (R Z642 u5 5) u15 15),(R u36 Z1819 36),Z2869,(R Z4000 u112 112)⟩,⟨(R u92 Z1029 92),Z2053,Z3231,Z4131⟩,⟨Z1228,Z2348,Z3577,Z1228⟩⟩,⟨⟨(R Z400 u80 80),(R u79 Z1595 79),Z2753,Z3829⟩,⟨(R u79 Z765 79),(R u101 (R Z1904 u69 69) 101),(R u57 Z2927 57),(R Z4029 u20 20)⟩,⟨(R u21 Z1085 21),(R (R Z2138 u44 44) u58 58),Z3325,(R Z4156 u60 60)⟩,⟨(R u92 Z1325 92),Z2420,Z3654,(R u92 Z1325 92)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1470,Z2579,Z3716⟩,⟨(R u12 Z473 12),Z1712,Z2802,Z3880⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1961 37),(R u92 Z3098 92),Z4066⟩,⟨(R u85 Z1156 85),Z2205,Z3472,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1519,Z2641,Z3763⟩,⟨(R u79 Z551 79),(R u36 Z1770 36),Z2841,Z3946⟩,⟨Z956,Z2009,Z3178,(R Z4097 u60 60)⟩,⟨Z1214,Z2299,Z3546,Z1214⟩⟩,⟨⟨Z284,Z1560,Z2684,Z3810⟩,⟨(R u79 Z648 79),(R (R u36 Z1840 36) u44 44),(R Z2883 u64 64),(R Z4012 u60 60)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2067 57),(R (R Z3236 u59 59) u64 64),(R Z4136 u112 112)⟩,⟨(R u57 Z1248 57),Z2353,Z3591,(R u57 Z1248 57)⟩⟩,⟨⟨(R Z404 u80 80),Z1606,Z2767,Z3833⟩,⟨(R (R u79 Z772 79) u80 80),(R u37 Z1908 37),(R u121 Z2936 121),(R Z4033 u20 20)⟩,⟨(R u85 Z1107 85),Z2147,Z3333,(R Z4162 u60 60)⟩,⟨(R (R Z1365 u28 28) u59 59),(R u79 Z2426 79),Z3661,(R (R Z1365 u28 28) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u92 Z1427 92),Z2488,Z3670⟩,⟨(R u65 Z434 65),(R u92 Z1633 92),Z2777,Z3854⟩,⟨(R u16 (R u12 Z788 12) 16),Z1931,(R u121 Z2944 121),Z4048⟩,⟨Z1128,(R (R Z2169 u110 110) u122 122),Z3403,Z1128⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1487 85),(R Z2593 u122 122),Z3724⟩,⟨Z492,(R u36 Z1728 36),Z2812,Z3885⟩,⟨Z900,(R u37 Z1974 37),(R u57 Z3112 57),Z4072⟩,⟨(R u85 Z1168 85),Z2220,Z3500,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1536,Z2647,Z3775⟩,⟨(R Z562 u76 76),Z1782,Z2855,(R Z3981 u20 20)⟩,⟨Z972,(R u36 Z2022 36),(R (R Z3184 u58 58) u64 64),Z4118⟩,⟨Z1220,Z2335,Z3566,Z1220⟩⟩,⟨⟨(R u79 Z334 79),(R Z1577 u15 15),(R u37 (R u21 Z2716 21) 37),Z3820⟩,⟨Z696,(R u37 (R Z1888 u5 5) 37),(R Z2909 u128 128),(R Z4021 u20 20)⟩,⟨(R u21 Z1077 21),(R u121 Z2093 121),(R Z3262 u128 128),Z4141⟩,⟨Z1288,Z2387,Z3613,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u92 Z1435 92),Z2537,Z3684⟩,⟨(R u65 Z449 65),(R u37 (R u1 Z1672 1) 37),Z2793,Z3873⟩,⟨(R u16 (R u12 Z794 12) 16),(R u101 Z1937 101),(R u121 Z3028 121),(R Z4056 u112 112)⟩,⟨(R u21 Z1133 21),(R (R Z2191 u44 44) u59 59),Z3437,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z71 65),Z1501,(R Z2615 u59 59),Z3747⟩,⟨(R u12 Z515 12),Z1755,Z2823,Z3903⟩,⟨Z920,(R u101 Z1987 101),(R u121 Z3137 121),(R Z4076 u60 60)⟩,⟨Z1180,(R (R (R Z2271 u76 76) u100 100) u112 112),Z3519,Z1180⟩⟩,⟨⟨(R u36 Z148 36),Z1542,(R u36 Z2659 36),Z3783⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R Z1813 u100 100),Z2862,Z3988⟩,⟨(R u92 Z1020 92),(R u36 Z2029 36),(R (R Z3209 u110 110) u122 122),Z4123⟩,⟨Z1225,Z2343,Z3572,Z1225⟩⟩,⟨⟨Z353,Z1588,(R u101 (R u85 Z2742 85) 101),Z3826⟩,⟨(R (R Z721 u80 80) u110 110),(R u101 Z1894 101),(R u57 Z2924 57),(R Z4026 u20 20)⟩,⟨(R u21 Z1081 21),(R u121 Z2106 121),Z3319,Z4152⟩,⟨(R (R Z1312 u28 28) u58 58),Z2399,Z3641,(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1449 21),(R Z2562 u58 58),Z3712⟩,⟨Z469,(R u101 (R u65 Z1698 65) 101),Z2797,Z3877⟩,⟨(R u21 (R u1 Z836 1) 21),Z1958,(R u121 Z3039 121),Z4063⟩,⟨(R u21 Z1143 21),Z2198,Z3446,(R u21 Z1143 21)⟩⟩,⟨⟨(R u1 Z99 1),Z1513,Z2630,Z3759⟩,⟨(R u12 Z522 12),(R Z1760 u100 100),Z2838,Z3942⟩,⟨Z930,(R u101 Z1997 101),Z3155,(R Z4085 u112 112)⟩,⟨(R Z1203 u20 20),(R u37 Z2285 37),Z3525,(R Z1203 u20 20)⟩⟩,⟨⟨Z173,Z1554,Z2678,Z3789⟩,⟨(R (R Z644 u5 5) u15 15),(R u36 Z1822 36),(R Z2880 u64 64),Z4004⟩,⟨(R u92 Z1035 92),(R (R Z2058 u100 100) u112 112),(R (R Z3232 u59 59) u64 64),(R Z4133 u112 112)⟩,⟨(R u57 Z1239 57),Z2350,Z3578,(R u57 Z1239 57)⟩⟩,⟨⟨(R Z401 u80 80),(R u79 Z1596 79),Z2764,Z3830⟩,⟨(R u79 Z767 79),Z1905,(R u57 Z2928 57),(R Z4030 u20 20)⟩,⟨(R u21 Z1086 21),(R (R Z2140 u44 44) u58 58),Z3327,(R Z4157 u60 60)⟩,⟨Z1341,(R u79 Z2421 79),Z3656,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1475 85),(R Z2588 u122 122),Z3718⟩,⟨(R u12 Z474 12),(R u36 Z1723 36),Z2803,Z3881⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1969 37),(R (R Z3099 u122 122) u128 128),Z4068⟩,⟨(R u85 Z1157 85),Z2211,Z3473,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1521,Z2642,Z3764⟩,⟨Z554,(R u36 Z1771 36),Z2842,(R Z3952 u112 112)⟩,⟨(R Z957 u20 20),Z2011,(R (R Z3179 u58 58) u64 64),(R Z4098 u60 60)⟩,⟨Z1215,(R u101 Z2322 101),Z3550,Z1215⟩⟩,⟨⟨Z287,Z1562,Z2688,Z3811⟩,⟨Z651,(R (R u36 Z1842 36) u44 44),(R Z2884 u64 64),(R Z4017 u20 20)⟩,⟨(R u85 Z1060 85),(R u57 Z2070 57),(R Z3258 u128 128),(R Z4137 u112 112)⟩,⟨(R u57 Z1251 57),Z2355,Z3602,(R u57 Z1251 57)⟩⟩,⟨⟨(R Z405 u80 80),(R u16 Z1609 16),Z2768,Z3835⟩,⟨(R (R u79 Z773 79) u80 80),(R u37 Z1910 37),(R u121 Z2937 121),Z4034⟩,⟨(R u85 Z1109 85),(R (R Z2164 u110 110) u122 122),Z3337,Z4163⟩,⟨(R (R Z1366 u28 28) u59 59),(R u79 Z2427 79),Z3663,(R (R Z1366 u28 28) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u92 Z1429 92),(R u57 Z2490 57),Z3675⟩,⟨(R u65 Z437 65),(R u92 Z1637 92),Z2778,Z3861⟩,⟨(R u16 (R u12 Z789 12) 16),(R u101 Z1932 101),(R (R u121 Z2945 121) u122 122),Z4049⟩,⟨Z1129,Z2170,Z3432,Z1129⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1490 85),Z2594,Z3733⟩,⟨Z503,Z1729,Z2813,Z3886⟩,⟨Z901,Z1983,(R u57 Z3117 57),Z4073⟩,⟨(R u85 Z1169 85),Z2221,Z3501,(R u85 Z1169 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1539,Z2648,Z3776⟩,⟨(R u16 (R u12 Z566 12) 16),Z1785,Z2856,(R Z3982 u20 20)⟩,⟨Z983,(R u36 Z2023 36),(R (R (R Z3205 u110 110) u122 122) u128 128),Z4120⟩,⟨Z1221,Z2340,Z3568,Z1221⟩⟩,⟨⟨(R u79 Z335 79),(R u79 Z1582 79),(R u37 (R u21 Z2719 21) 37),Z3821⟩,⟨Z705,(R u101 Z1889 101),(R Z2910 u128 128),(R Z4023 u20 20)⟩,⟨(R u21 Z1078 21),(R u121 Z2096 121),Z3263,(R Z4145 u60 60)⟩,⟨Z1305,Z2388,Z3614,Z1305⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u92 Z1438 92),Z2541,Z3707⟩,⟨Z459,(R u37 (R u1 Z1677 1) 37),Z2794,Z3874⟩,⟨(R u16 (R u12 Z795 12) 16),(R u101 Z1938 101),(R u121 Z3029 121),Z4057⟩,⟨(R u21 Z1140 21),(R (R Z2193 u44 44) u59 59),Z3439,(R u21 Z1140 21)⟩⟩,⟨⟨Z87,Z1507,(R Z2616 u59 59),Z3752⟩,⟨(R u12 Z516 12),Z1756,Z2824,(R Z3909 u112 112)⟩,⟨Z922,(R u101 Z1988 101),(R u121 Z3138 121),Z4077⟩,⟨Z1182,(R (R (R Z2274 u76 76) u100 100) u112 112),Z3521,Z1182⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1546,Z2674,Z3784⟩,⟨(R (R Z639 u5 5) u15 15),(R Z1814 u100 100),Z2863,Z3992⟩,⟨(R u92 Z1023 92),(R u36 Z2030 36),(R (R (R Z3210 u110 110) u122 122) u128 128),(R Z4124 u112 112)⟩,⟨Z1226,Z2345,Z3574,Z1226⟩⟩,⟨⟨Z359,(R u79 Z1589 79),(R u101 (R u85 Z2745 85) 101),Z3827⟩,⟨(R (R Z723 u80 80) u110 110),(R u101 Z1895 101),(R u57 Z2925 57),(R Z4027 u20 20)⟩,⟨(R u21 Z1082 21),(R u121 Z2109 121),Z3321,Z4153⟩,⟨(R Z1313 u58 58),(R Z2404 u15 15),Z3652,(R Z1313 u58 58)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1452 21),(R Z2563 u58 58),Z3713⟩,⟨(R u12 Z471 12),(R u101 (R u65 Z1703 65) 101),Z2798,Z3878⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1959 37),(R u121 Z3041 121),Z4064⟩,⟨(R u21 Z1144 21),Z2201,Z3449,(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1515,Z2636,Z3760⟩,⟨Z528,(R Z1761 u100 100),Z2839,(R Z3943 u20 20)⟩,⟨Z936,(R u101 Z1998 101),Z3158,(R Z4086 u112 112)⟩,⟨(R Z1205 u20 20),(R u37 Z2287 37),Z3540,(R Z1205 u20 20)⟩⟩,⟨⟨Z179,Z1557,Z2680,Z3791⟩,⟨(R u79 Z645 79),(R u36 Z1828 36),(R Z2881 u64 64),Z4008⟩,⟨Z1038,(R (R Z2059 u100 100) u112 112),(R (R Z3233 u59 59) u64 64),(R Z4134 u112 112)⟩,⟨(R u57 Z1242 57),Z2351,Z3579,(R u57 Z1242 57)⟩⟩,⟨⟨Z402,(R u79 Z1599 79),Z2765,Z3831⟩,⟨(R u79 Z769 79),(R u37 Z1906 37),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z4031 u20 20) u60 60)⟩,⟨(R u85 Z1103 85),(R (R Z2141 u44 44) u58 58),Z3328,Z4160⟩,⟨(R (R Z1363 u28 28) u59 59),(R u79 Z2424 79),Z3658,(R (R Z1363 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1478 85),(R Z2589 u122 122),Z3719⟩,⟨(R u12 Z475 12),(R u36 Z1724 36),Z2804,Z3882⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1970 37),Z3105,Z4069⟩,⟨(R u85 Z1159 85),Z2217,Z3488,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1524,Z2643,Z3767⟩,⟨(R u79 Z556 79),(R u36 Z1773 36),Z2849,Z3954⟩,⟨(R Z959 u20 20),(R u36 Z2016 36),(R (R Z3180 u58 58) u64 64),Z4114⟩,⟨Z1216,(R Z2325 u110 110),Z3551,Z1216⟩⟩,⟨⟨Z288,Z1566,Z2691,Z3813⟩,⟨(R u79 Z660 79),(R (R u36 Z1843 36) u44 44),(R Z2885 u64 64),(R Z4018 u20 20)⟩,⟨(R u85 Z1062 85),(R u57 Z2074 57),(R Z3259 u128 128),(R (R Z4138 u60 60) u112 112)⟩,⟨(R u121 Z1274 121),Z2382,Z3603,(R u121 Z1274 121)⟩⟩,⟨⟨Z406,(R u16 Z1614 16),Z2770,Z3839⟩,⟨(R (R u79 Z774 79) u80 80),(R u37 Z1911 37),(R u121 Z2939 121),Z4035⟩,⟨(R u85 Z1110 85),(R (R Z2166 u110 110) u122 122),Z3339,(R Z4165 u60 60)⟩,⟨(R u92 Z1372 92),(R u79 Z2428 79),Z3665,(R u92 Z1372 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u92 Z1431 92),Z2511,Z3677⟩,⟨(R u65 Z443 65),(R (R Z1656 u80 80) u128 128),Z2790,Z3866⟩,⟨(R u16 (R u12 Z790 12) 16),(R u101 Z1934 101),(R u121 Z3026 121),Z4050⟩,⟨(R u21 Z1130 21),Z2181,Z3433,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1493 85),Z2607,Z3742⟩,⟨(R Z509 u76 76),Z1732,Z2814,(R Z3900 u20 20)⟩,⟨Z903,(R u101 Z1985 101),(R u57 Z3118 57),Z4074⟩,⟨(R u85 Z1170 85),Z2222,Z3505,(R u85 Z1170 85)⟩⟩,⟨⟨Z139,Z1540,(R u36 Z2650 36),Z3778⟩,⟨(R u16 (R u12 Z570 12) 16),Z1808,Z2858,Z3984⟩,⟨Z988,Z2025,(R (R Z3206 u122 122) u128 128),(R Z4121 u60 60)⟩,⟨Z1222,Z2341,Z3569,Z1222⟩⟩,⟨⟨(R u79 Z343 79),Z1583,(R u37 (R u21 Z2720 21) 37),Z3823⟩,⟨(R (R Z719 u80 80) u110 110),(R u101 Z1890 101),(R Z2911 u128 128),(R Z4024 u20 20)⟩,⟨(R u21 Z1079 21),(R u121 Z2100 121),Z3317,Z4147⟩,⟨(R (R Z1310 u28 28) u58 58),Z2390,Z3615,(R (R Z1310 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u92 (R Z1441 u76 76) 92),Z2548,Z3708⟩,⟨(R u12 Z462 12),(R u37 (R u1 Z1678 1) 37),Z2795,Z3875⟩,⟨(R u16 (R u12 Z796 12) 16),(R u101 Z1941 101),(R u121 Z3036 121),Z4059⟩,⟨(R u21 Z1141 21),(R (R Z2194 u44 44) u59 59),Z3443,(R u21 Z1141 21)⟩⟩,⟨⟨Z88,Z1511,(R Z2618 u59 59),Z3756⟩,⟨(R u12 Z520 12),Z1757,Z2829,Z3911⟩,⟨Z924,(R u101 Z1995 101),(R u121 Z3143 121),Z4078⟩,⟨Z1191,(R (R (R Z2275 u76 76) u100 100) u112 112),Z3522,Z1191⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1548,Z2675,Z3786⟩,⟨(R (R Z640 u5 5) u15 15),(R Z1815 u100 100),Z2866,(R Z3999 u112 112)⟩,⟨(R u92 Z1026 92),Z2047,Z3211,(R Z4130 u60 60)⟩,⟨Z1227,Z2346,Z3575,Z1227⟩⟩,⟨⟨Z389,(R u79 Z1591 79),(R u101 (R u85 Z2746 85) 101),Z3828⟩,⟨(R u79 Z761 79),(R u101 Z1898 101),(R u57 Z2926 57),(R Z4028 u20 20)⟩,⟨(R u21 Z1083 21),Z2117,Z3322,Z4154⟩,⟨(R (R Z1314 u28 28) u58 58),(R Z2406 u15 15),Z3653,(R (R Z1314 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1461 21),(R Z2565 u58 58),Z3715⟩,⟨(R u12 Z472 12),(R u101 (R u65 Z1704 65) 101),Z2799,Z3879⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1960 37),(R u92 Z3087 92),Z4065⟩,⟨Z1154,Z2203,Z3456,Z1154⟩⟩,⟨⟨(R u65 Z116 65),Z1518,Z2639,Z3762⟩,⟨Z532,Z1765,Z2840,Z3944⟩,⟨Z954,(R u101 Z2000 101),Z3167,Z4089⟩,⟨Z1213,(R u37 Z2291 37),Z3545,Z1213⟩⟩,⟨⟨(R Z270 u5 5),Z1558,Z2682,Z3792⟩,⟨(R u79 Z647 79),(R (R u36 Z1839 36) u44 44),Z2882,(R Z4011 u60 60)⟩,⟨(R u21 Z1050 21),Z2064,(R (R Z3234 u59 59) u64 64),(R Z4135 u112 112)⟩,⟨(R u57 Z1245 57),Z2352,Z3589,(R u57 Z1245 57)⟩⟩,⟨⟨(R Z403 u80 80),Z1601,Z2766,Z3832⟩,⟨(R (R u79 Z771 79) u80 80),(R u37 Z1907 37),(R u121 Z2935 121),(R Z4032 u20 20)⟩,⟨(R u85 Z1106 85),(R (R Z2143 u44 44) u58 58),Z3331,Z4161⟩,⟨(R (R Z1364 u28 28) u59 59),Z2425,Z3660,(R (R Z1364 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1481 85),(R Z2591 u122 122),Z3721⟩,⟨Z478,(R u36 Z1726 36),Z2806,Z3883⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1971 37),(R u57 Z3106 57),(R Z4070 u112 112)⟩,⟨(R u85 Z1166 85),Z2218,Z3491,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1529,Z2644,Z3769⟩,⟨(R u79 Z557 79),(R u36 Z1774 36),Z2850,(R Z3958 u60 60)⟩,⟨Z969,(R u36 Z2017 36),(R (R Z3181 u58 58) u64 64),(R Z4115 u112 112)⟩,⟨Z1217,Z2330,Z3563,Z1217⟩⟩,⟨⟨(R u79 Z331 79),Z1571,(R Z2696 u100 100),Z3816⟩,⟨Z671,(R (R u36 Z1844 36) u44 44),(R Z2906 u128 128),(R Z4019 u20 20)⟩,⟨(R u85 Z1066 85),(R u57 Z2076 57),(R Z3260 u128 128),(R Z4139 u112 112)⟩,⟨(R u121 Z1280 121),Z2383,Z3608,(R u121 Z1280 121)⟩⟩,⟨⟨(R u1 Z408 1),(R u16 Z1620 16),Z2771,Z3840⟩,⟨(R (R u79 Z775 79) u80 80),(R u37 Z1913 37),(R u121 Z2940 121),(R Z4041 u112 112)⟩,⟨(R u85 Z1111 85),(R Z2167 u122 122),Z3341,(R Z4166 u60 60)⟩,⟨Z1393,(R u16 Z2439 16),Z3666,Z1393⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
