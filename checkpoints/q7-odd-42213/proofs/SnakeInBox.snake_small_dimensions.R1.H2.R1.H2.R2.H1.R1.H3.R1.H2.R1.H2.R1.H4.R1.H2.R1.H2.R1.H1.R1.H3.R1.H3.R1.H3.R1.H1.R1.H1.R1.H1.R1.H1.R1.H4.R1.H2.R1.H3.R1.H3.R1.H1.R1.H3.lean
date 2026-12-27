import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s2569911 : Store4 := (node (node (node (node (node (lf 155653) (lf 1613893) (lf 139104127590605) (lf 138553901154406)) (node (lf 7674638256168252850312) (lf 1695823) (lf 3293443) (lf 7674638256168252850312)) (node (lf 1319057) (lf 15101272279) (lf 11275468816) (lf 1319057)) (node (lf 1958063) (lf 15101321423) (lf 16912449588) (lf 1958063))) (node (node (lf 13221666949) (lf 56630687948871) (lf 508967238281003056) (lf 13221666949)) (node (lf 14295408773) (lf 53331750412305) (lf 3195173) (lf 14295408773)) (node (lf 811043) (lf 8255152219) (lf 105563317338136) (lf 811043)) (node (lf 106114751733905) (lf 53332488618016) (lf 15033172035) (lf 106114751733905))) (node (node (lf 9731907719) (lf 118760544960648) (lf 2072701) (lf 9731907719)) (node (lf 972865490711117960) (lf 6107619411) (lf 3350935) (lf 972865490711117960)) (node (lf 1892487) (lf 12839366271999406669900) (lf 14227767331) (lf 1892487)) (node (lf 68723839311925) (lf 15839568036) (lf 123159530176596) (lf 68723839311925))) (node (node (lf 112709673787525) (lf 1053962173398220994) (lf 17181819102) (lf 112709673787525)) (node (lf 990895282853200020) (lf 52232641470535) (lf 3178845) (lf 990895282853200020)) (node (lf 7315365933) (lf 14832804045) (lf 1925288) (lf 7315365933)) (node (lf 35738289045536) (lf 893035) (lf 125359358771296) (lf 35738289045536)))) (node (node (node (lf 1597575) (lf 11953868503918561476612) (lf 1135037413930401964) (lf 16644923512)) (node (lf 1220629) (lf 6375989319) (lf 3178761) (lf 1220629)) (node (lf 12953329817) (lf 14564384921) (lf 116557896908816) (lf 12953329817)) (node (lf 62125695688721) (lf 1827035) (lf 123158187999296) (lf 62125695688721))) (node (node (lf 1543577607) (lf 15503843527) (lf 1007699) (lf 1543577607)) (node (lf 1252047976952643590) (lf 12396644407632502292496) (lf 3162411) (lf 1252047976952643590)) (node (lf 10773132750418740527108) (lf 14967087323) (lf 117657945423896) (lf 10773132750418740527108)) (node (lf 4026966052) (lf 9445746397716005126304) (lf 15435874371) (lf 4026966052))) (node (node (lf 84122371432581) (lf 745549) (lf 68727664902236) (lf 84122371432581)) (node (lf 1794203) (lf 46734814781461) (lf 3293509) (lf 1794203)) (node (lf 96768365985928) (lf 139103322218715) (lf 16643981347) (lf 96768365985928)) (node (lf 11658900734477227950124) (lf 495453140528414790) (lf 15772319828) (lf 11658900734477227950124))) (node (node (lf 13758472325) (lf 7315529805) (lf 17249050817) (lf 13758472325)) (node (lf 14966546575) (lf 51682885648406) (lf 3318163) (lf 14966546575)) (node (lf 11611185293) (lf 1826911) (lf 12885426228) (lf 11611185293)) (node (lf 106115489988768) (lf 1941739) (lf 15033303136) (lf 106115489988768)))) (node (node (node (lf 2483101701) (lf 13758931077) (lf 16040911055) (lf 16912449648)) (node (lf 29138736029701) (lf 14966989007) (lf 3211543) (lf 29138736029701)) (node (lf 15101075617) (lf 14564368537) (lf 126453501706256) (lf 15101075617)) (node (lf 11215908654132681342992) (lf 1843297) (lf 15772155968) (lf 11215908654132681342992))) (node (node (lf 1171591) (lf 15503777927) (lf 17181909208) (lf 1171591)) (node (lf 13745371906056) (lf 15101206733) (lf 3309867) (lf 13745371906056)) (node (lf 94569275629700) (lf 1810525) (lf 10201423896) (lf 94569275629700)) (node (lf 4228358203) (lf 106993846205060452603936802) (lf 1925315) (lf 4228358203))) (node (node (lf 10268778629) (lf 1679555) (lf 140754468831452) (lf 10268778629)) (node (lf 14832378011) (lf 46734747664404) (lf 3162443) (lf 14832378011)) (node (lf 1925293) (lf 16980353243) (lf 1376323) (lf 1925293)) (node (lf 16980091053) (lf 60480052543558) (lf 123159664394326) (lf 16980091053))) (node (node (lf 13892722831) (lf 14027432133) (lf 141303956119745) (lf 13892722831)) (node (lf 14899478670) (lf 122060287959238) (lf 3309933) (lf 14899478670)) (node (lf 8707709976289488437388) (lf 1576312102422495310) (lf 14362001460) (lf 8707709976289488437388)) (node (lf 140750441808032) (lf 62129722662989) (lf 15772450916) (lf 140750441808032)))) (node (node (node (lf 4630814725) (lf 117111747289221) (lf 62129856946225) (lf 4630814725)) (node (lf 10182836929063844724740) (lf 16040714383) (lf 3244315) (lf 10182836929063844724740)) (node (lf 12953329809) (lf 16711884953) (lf 138548129792016) (lf 12953329809)) (node (lf 106114751783057) (lf 53332555735073) (lf 14227767363) (lf 106114751783057))) (node (node (lf 13745036271621) (lf 14564237449) (lf 17181909208) (lf 13745036271621)) (node (lf 972865490711117960) (lf 1008921229322190992) (lf 3178813) (lf 972865490711117960)) (node (lf 1892521) (lf 53332555767885) (lf 138548666662936) (lf 1892521)) (node (lf 35738222026805) (lf 486445941139456068) (lf 16644595832) (lf 35738222026805))) (node (node (lf 11342585993) (lf 1794255) (lf 1153060608667254972) (lf 11342585993)) (node (lf 14832328845) (lf 118761551593620) (lf 3293515) (lf 14832328845)) (node (lf 3288703013) (lf 139103322218701) (lf 15033761888) (lf 3288703013)) (node (lf 35738356260897) (lf 66527500755045) (lf 15772336214) (lf 35738356260897))) (node (node (lf 6493974569610265067656) (lf 15906480325) (lf 3195139) (lf 6493974569610265067656)) (node (lf 53328528744465) (lf 14899929286) (lf 3219847) (lf 53328528744465)) (node (lf 7449600047) (lf 123710025162959) (lf 876596) (lf 7449600047)) (node (lf 680003) (lf 68726792429645) (lf 15435915366) (lf 680003))))) (node (node (node (node (lf 9518817198302440767492) (lf 55531042086981) (lf 139104127590573) (lf 917611)) (node (lf 7674638256168252833928) (lf 5436465223) (lf 3318163) (lf 7674638256168252833928)) (node (lf 1581217) (lf 136904298930391) (lf 9664102416) (lf 1581217)) (node (lf 16040452239) (lf 1843423) (lf 13087801408) (lf 16040452239))) (node (node (lf 13221798021) (lf 56630687883271) (lf 508967238012370992) (lf 13221798021)) (node (lf 47830433718291) (lf 62128917192781) (lf 3227941) (lf 47830433718291)) (node (lf 1351717) (lf 6376087635) (lf 10201096216) (lf 1351717)) (node (lf 864788446912544936) (lf 9445746397716005191888) (lf 15033983072) (lf 864788446912544936))) (node (node (lf 92919001325703) (lf 118761216065672) (lf 68727732019293) (lf 92919001325703)) (node (lf 1269787) (lf 5839151123) (lf 3178821) (lf 1269787)) (node (lf 126455515512966) (lf 12839492374438441861196) (lf 15301640227) (lf 126455515512966)) (node (lf 68723839311917) (lf 129757741613220) (lf 125358553464916) (lf 68723839311917))) (node (node (lf 11611021453) (lf 1679437) (lf 1949918) (lf 11611021453)) (node (lf 990895282450497676) (lf 47834326425623) (lf 3277149) (lf 990895282450497676)) (node (lf 12685025453) (lf 16980353237) (lf 1376368) (lf 12685025453)) (node (lf 35738154827808) (lf 909419) (lf 126458870415456) (lf 35738154827808)))) (node (node (node (lf 13020217476) (lf 11953940561512599404548) (lf 1957999) (lf 16912449643)) (node (lf 29138736029715) (lf 7449731143) (lf 3211529) (lf 29138736029715)) (node (lf 15100813465) (lf 136903762043033) (lf 117657408552976) (lf 15100813465)) (node (lf 62126769446957) (lf 14967038159) (lf 125357211287616) (lf 62126769446957))) (node (node (lf 4764803079) (lf 13893165191) (lf 811091) (lf 4764803079)) (node (lf 1253401) (lf 15101206735) (lf 3195179) (lf 1253401)) (node (lf 10773348923200854310916) (lf 14832853147) (lf 123155503644696) (lf 10773348923200854310916)) (node (lf 4026966036) (lf 9445746397715736690848) (lf 15436636262) (lf 4026966036))) (node (node (lf 92918464454789) (lf 745551) (lf 68727664902204) (lf 92918464454789)) (node (lf 10805797013) (lf 51132995510293) (lf 3342661) (lf 10805797013)) (node (lf 483373) (lf 15101305051) (lf 16912449571) (lf 483373)) (node (lf 12953559213) (lf 60480119693410) (lf 14227996756) (lf 12953559213))) (node (node (lf 13758734477) (lf 6241755205) (lf 17249018081) (lf 13758734477)) (node (lf 10738679950) (lf 47834259308566) (lf 3342687) (lf 10738679950)) (node (lf 15906218149) (lf 53332690034775) (lf 548916) (lf 15906218149)) (node (lf 140750441906352) (lf 1958123) (lf 136354475212896) (lf 140750441906352)))) (node (node (node (lf 4630585349) (lf 15369674949) (lf 16040911023) (lf 138555109113976)) (node (lf 46730922074117) (lf 16040730831) (lf 3277079) (lf 46730922074117)) (node (lf 10805780625) (lf 136903762026649) (lf 15771762704) (lf 10805780625)) (node (lf 11216124826914795126800) (lf 53332690051153) (lf 12885819456) (lf 11216124826914795126800))) (node (node (lf 1630343) (lf 127008023109831) (lf 2097401) (lf 1630343)) (node (lf 17593863946248) (lf 14027432081) (lf 3326251) (lf 17593863946248)) (node (lf 1433769) (lf 53332555817045) (lf 15771828248) (lf 1433769)) (node (lf 8254890043) (lf 59930162520101) (lf 917571) (lf 8254890043))) (node (node (lf 11342520453) (lf 1794253) (lf 140754468831420) (lf 11342520453)) (node (lf 10403094669) (lf 50583239688212) (lf 3195211) (lf 10403094669)) (node (lf 1925295) (lf 123709890928845) (lf 1597608) (lf 1925295)) (node (lf 138551351550124) (lf 16040911047) (lf 125358687682646) (lf 138551351550124))) (node (node (lf 927837190414786694) (lf 14832771277) (lf 1157563659344150720) (lf 927837190414786694)) (node (lf 14899429518) (lf 122060287959238) (lf 3285391) (lf 14899429518)) (node (lf 1433647) (lf 123710025195735) (lf 15033172020) (lf 1433647)) (node (lf 1597507) (lf 62129722662957) (lf 15301738596) (lf 1597507)))) (node (node (node (lf 11074084997) (lf 125908377182341) (lf 62129856716849) (lf 11074084997)) (node (lf 10268876933) (lf 8781650092566125265038) (lf 3277083) (lf 10268876933)) (node (lf 15100813457) (lf 9150593986187843240088) (lf 10200834072) (lf 15100813457)) (node (lf 106114751766697) (lf 53332622934096) (lf 14228676692) (lf 106114751766697))) (node (node (lf 1188959098322862084) (lf 118761216065732) (lf 8389615707) (lf 1188959098322862084)) (node (lf 118757994471572) (lf 5839167571) (lf 3277117) (lf 118757994471572)) (node (lf 15503532167) (lf 68725987057749) (lf 1376291) (lf 15503532167)) (node (lf 68723839311931) (lf 486445941139456036) (lf 16912449603) (lf 68723839311931))) (node (node (lf 11342651529) (lf 1925327) (lf 17248936159) (lf 11342651529)) (node (lf 10805747853) (lf 120960574849172) (lf 3342667) (lf 10805747853)) (node (lf 4094042157) (lf 15101305037) (lf 15302197348) (lf 4094042157)) (node (lf 35738221944865) (lf 66528037642343) (lf 14362214486) (lf 35738221944865))) (node (node (lf 7674566190327676371080) (lf 15906611405) (lf 3227907) (lf 7674566190327676371080)) (node (lf 53330676293657) (lf 123709622509781) (lf 3309947) (lf 53330676293657)) (node (lf 11879702671) (lf 15101321431) (lf 1925172) (lf 11879702671)) (node (lf 811075) (lf 68726792429613) (lf 15772467302) (lf 811075))))) (node (node (node (node (lf 1106053) (lf 55530505150469) (lf 139104127393965) (lf 1925232)) (node (lf 1543675923) (lf 6376005711) (lf 3326211) (lf 1543675923)) (node (lf 1843361) (lf 123709622509721) (lf 105562780467216) (lf 1843361)) (node (lf 1450033) (lf 14967070935) (lf 116561118134336) (lf 1450033))) (node (node (lf 7231862348606289805445) (lf 12027736546106338197510) (lf 508966138500743216) (lf 7231862348606289805445)) (node (lf 47830433718279) (lf 53331750395921) (lf 3309861) (lf 47830433718279)) (node (lf 55528894341157) (lf 8255168603) (lf 13087473688) (lf 55528894341157)) (node (lf 864788446912544912) (lf 8302034753247350751392) (lf 15301640259) (lf 864788446912544912))) (node (node (lf 10268778631) (lf 118761216049288) (lf 68727731888189) (lf 10268778631)) (node (lf 155035032051730) (lf 102157552558725185994768402) (lf 3227973) (lf 155035032051730)) (node (lf 11879653541) (lf 12839492372788973043788) (lf 1925155) (lf 11879653541)) (node (lf 68723570810925) (lf 15369535652) (lf 126458065109076) (lf 68723570810925))) (node (node (lf 13758505101) (lf 5436448837) (lf 17249050873) (lf 13758505101)) (node (lf 990895282853150860) (lf 52232641372183) (lf 3342685) (lf 990895282853150860)) (node (lf 15906250925) (lf 16980353229) (lf 16644374648) (lf 15906250925)) (node (lf 141300197728433) (lf 876643) (lf 15033262176) (lf 141300197728433)))) (node (node (node (lf 1089541) (lf 14295867589) (lf 62129856897103) (lf 16913358972)) (node (lf 46730922074131) (lf 7449862223) (lf 3293449) (lf 46730922074131)) (node (lf 12953329809) (lf 15101272277) (lf 123154966773776) (lf 12953329809)) (node (lf 62125695672337) (lf 1827031) (lf 126456722931776) (lf 62125695672337))) (node (node (lf 4764917767) (lf 15503909063) (lf 8188084306) (lf 4764917767)) (node (lf 18143619768341) (lf 14027448465) (lf 3244331) (lf 18143619768341)) (node (lf 125905692598437) (lf 14967070875) (lf 125354526933016) (lf 125905692598437)) (node (lf 3557064724) (lf 9445746396616225063072) (lf 1925187) (lf 3557064724))) (node (node (lf 9731907717) (lf 12175328519692063703106) (lf 68727664771132) (lf 9731907717)) (node (lf 10805797005) (lf 50583239802948) (lf 3227975) (lf 10805797005)) (node (lf 10994736881380318609442) (lf 139103053766869) (lf 1376308) (lf 10994736881380318609442)) (node (lf 139101174472877) (lf 57181517660230) (lf 136353669906516) (lf 139101174472877))) (node (node (lf 9731956871) (lf 7315497029) (lf 17249018049) (lf 9731956871)) (node (lf 14899478682) (lf 51682885550102) (lf 3162467) (lf 14899478682)) (node (lf 15906349229) (lf 53332690001999) (lf 1597492) (lf 15906349229)) (node (lf 140750441906336) (lf 1941613) (lf 138553498501216) (lf 140750441906336)))) (node (node (node (lf 2483200005) (lf 14295801989) (lf 16040714415) (lf 2483200005)) (node (lf 46732801155093) (lf 14027448463) (lf 3293463) (lf 46732801155093)) (node (lf 12953329817) (lf 16711950553) (lf 9664593936) (lf 12953329817)) (node (lf 106114751783081) (lf 53332690051105) (lf 136352327729216) (lf 106114751783081))) (node (node (lf 1122313) (lf 8486466157489704943750) (lf 17181909208) (lf 1122313)) (node (lf 17593863929864) (lf 123709085556881) (lf 3178801) (lf 17593863929864)) (node (lf 15503581353) (lf 68725987057755) (lf 10201464856) (lf 15503581353)) (node (lf 8254906427) (lf 55531981545509) (lf 1597552) (lf 8254906427))) (node (node (lf 92919001391241) (lf 1925325) (lf 140754468700348) (lf 92919001391241)) (node (lf 14832328853) (lf 120960776315076) (lf 3244363) (lf 14832328853)) (node (lf 15704899756) (lf 139103322218709) (lf 14228455508) (lf 15704899756)) (node (lf 174826577149998) (lf 15973802182) (lf 126458199326806) (lf 174826577149998))) (node (node (lf 1187857) (lf 15906513101) (lf 3162371) (lf 1187857)) (node (lf 1318945) (lf 14899937495) (lf 3252619) (lf 1318945)) (node (lf 4228259887) (lf 15101321435) (lf 15301640244) (lf 4228259887)) (node (lf 565315) (lf 68727060930637) (lf 136354743648356) (lf 565315)))) (node (node (node (lf 13221568645) (lf 8412670172895966150788) (lf 62129722499121) (lf 13221568645)) (node (lf 14295441557) (lf 1712209) (lf 3293467) (lf 14295441557)) (node (lf 15101075617) (lf 1794139) (lf 11275534360) (lf 15101075617)) (node (lf 97318390276241) (lf 53332622934048) (lf 14362001475) (lf 97318390276241))) (node (node (lf 84122371432583) (lf 972891882010476680) (lf 8389615675) (lf 84122371432583)) (node (lf 118757524668552) (lf 6107603027) (lf 3277119) (lf 118757524668552)) (node (lf 1433735) (lf 68725987057741) (lf 426019) (lf 1433735)) (node (lf 68723570860085) (lf 468429893160960036) (lf 16913031292) (lf 68723570860085))) (node (node (lf 9731940485) (lf 1794243) (lf 2097390) (lf 9731940485)) (node (lf 12684894357) (lf 990910679573102740) (lf 3293521) (lf 12684894357)) (node (lf 7315267629) (lf 16980386013) (lf 15436415078) (lf 7315267629)) (node (lf 35738289143840) (lf 66528037642341) (lf 136353804124246) (lf 35738289143840))) (node (node (lf 7674638247921714299016) (lf 15906480269) (lf 3252619) (lf 7674638247921714299016)) (node (lf 53330676293649) (lf 14564384981) (lf 3342715) (lf 53330676293649)) (node (lf 16040468655) (lf 15101321431) (lf 917556) (lf 16040468655)) (node (lf 1614019) (lf 110016382146554406048989228) (lf 15435956326) (lf 1614019))))) (node (node (node (node (lf 1597573) (lf 55531042021381) (lf 1067481769849749676) (lf 16643981419)) (node (lf 369309464572100627) (lf 7449747535) (lf 3350935) (lf 369309464572100627)) (node (lf 10805780625) (lf 16711885015) (lf 13087408144) (lf 10805780625)) (node (lf 62126769446959) (lf 14967070935) (lf 117660629778496) (lf 62126769446959))) (node (node (lf 1105927) (lf 14430101703) (lf 1007715) (lf 1105927)) (node (lf 1252013892092182534) (lf 62128917192721) (lf 3326245) (lf 1252013892092182534)) (node (lf 55528894275589) (lf 4501428942933745877018) (lf 116558433779736) (lf 55528894275589)) (node (lf 33538661720085) (lf 9445746397716005191840) (lf 15302418532) (lf 33538661720085))) (node (node (lf 11342520455) (lf 647245) (lf 68726792364093) (lf 11342520455)) (node (lf 155037179789339) (lf 1744981) (lf 3260741) (lf 155037179789339)) (node (lf 11879653513) (lf 123709890978005) (lf 917539) (lf 11879653513)) (node (lf 11658630518499585720364) (lf 1892455) (lf 14227955796) (lf 11658630518499585720364))) (node (node (lf 11610988677) (lf 6241787981) (lf 17249050849) (lf 11610988677)) (node (lf 14966595739) (lf 51682885648454) (lf 3211615) (lf 14966595739)) (node (lf 12684992677) (lf 9298167940976811344076) (lf 16912810108) (lf 12684992677)) (node (lf 141300197630113) (lf 1007723) (lf 15772418144) (lf 141300197630113)))) (node (node (node (lf 1409359877) (lf 15369609413) (lf 62129856897071) (lf 16643981424)) (node (lf 46732801122323) (lf 14027448519) (lf 3178773) (lf 46732801122323)) (node (lf 15100813457) (lf 16711885013) (lf 125353990062096) (lf 15100813457)) (node (lf 62126769446929) (lf 1827023) (lf 12885778496) (lf 62126769446929))) (node (node (lf 1122439) (lf 14430036103) (lf 2039929) (lf 1122439)) (node (lf 17593863946260) (lf 123709085573265) (lf 3260715) (lf 17593863946260)) (node (lf 125905424130181) (lf 122060556427418) (lf 126454038577176) (lf 125905424130181)) (node (lf 32988905898004) (lf 6913040483) (lf 1597547) (lf 32988905898004))) (node (node (lf 92919001325701) (lf 1695949) (lf 68726725247036) (lf 92919001325701)) (node (lf 12684894363) (lf 50583239802900) (lf 3342663) (lf 12684894363)) (node (lf 1433773) (lf 14832853205) (lf 12886278208) (lf 1433773)) (node (lf 16980123837) (lf 60480119693382) (lf 138552693194836) (lf 16980123837))) (node (node (lf 11745239183) (lf 7315628109) (lf 17248821441) (lf 11745239183)) (node (lf 122056529363086) (lf 122610110881991) (lf 3244397) (lf 122056529363086)) (node (lf 15906218125) (lf 1576312652513886286) (lf 14227767348) (lf 15906218125)) (node (lf 1153027620096835744) (lf 68727060930661) (lf 126459138850916) (lf 1153027620096835744)))) (node (node (node (lf 4630683653) (lf 15369543813) (lf 1076488969238724782) (lf 4630683653)) (node (lf 46732801122309) (lf 16040845519) (lf 3326231) (lf 46732801122309)) (node (lf 15100813465) (lf 15101272217) (lf 136349106503696) (lf 15100813465)) (node (lf 97318524493969) (lf 53332689952801) (lf 138551351017536) (lf 97318524493969))) (node (node (lf 13745036271623) (lf 14027366537) (lf 2040024) (lf 13745036271623)) (node (lf 87971199090824) (lf 15101206673) (lf 3211569) (lf 87971199090824)) (node (lf 1384583) (lf 68725718605909) (lf 136349643374616) (lf 1384583)) (node (lf 1548349) (lf 59930162274341) (lf 16643981379) (lf 1548349))) (node (node (lf 10268844169) (lf 1695939) (lf 139104060407996) (lf 10268844169)) (node (lf 12684845197) (lf 120960776315028) (lf 3260747) (lf 12684845197)) (node (lf 1417261) (lf 15101305045) (lf 14362673238) (lf 1417261)) (node (lf 1581121) (lf 62129454243941) (lf 14362173526) (lf 1581121))) (node (node (lf 44533509398537) (lf 14027432077) (lf 3187075) (lf 44533509398537)) (node (lf 35736342700049) (lf 122060287959238) (lf 3187075) (lf 35736342700049)) (node (lf 7449485359) (lf 15101321435) (lf 15435874356) (lf 7449485359)) (node (lf 581699) (lf 68727060930605) (lf 138553766936676) (lf 581699)))) (node (node (node (lf 11074117765) (lf 1630279) (lf 508967238281003088) (lf 11074117765)) (node (lf 117108257235077) (lf 62128917192783) (lf 3178789) (lf 117108257235077)) (node (lf 303139) (lf 6376104027) (lf 10200973336) (lf 303139)) (node (lf 106114751766673) (lf 53332622835744) (lf 14362894422) (lf 106114751766673))) (node (node (lf 92918464454791) (lf 114362498449544) (lf 13946297033705294348346) (lf 92918464454791)) (node (lf 118757994471560) (lf 5704933395) (lf 3326271) (lf 118757994471560)) (node (lf 1892527) (lf 68725718556749) (lf 12885426211) (lf 1892527)) (node (lf 35738221977645) (lf 15839568068) (lf 117661971955796) (lf 35738221977645))) (node (node (lf 95117487743109) (lf 1925339) (lf 2097374) (lf 95117487743109)) (node (lf 990879889287708812) (lf 1761367) (lf 3277139) (lf 990879889287708812)) (node (lf 4094009381) (lf 139103053717709) (lf 1376363) (lf 4094009381)) (node (lf 292768064666468384) (lf 1925227) (lf 138552827412566) (lf 292768064666468384))) (node (node (lf 7674638256168252850316) (lf 8707854109071898083468) (lf 3260675) (lf 7674638256168252850316)) (node (lf 1319065) (lf 136903762043093) (lf 83572547584016) (lf 1319065)) (node (lf 1433743) (lf 15101321423) (lf 16643981364) (lf 1433743)) (node (lf 1630403) (lf 110016824868412175078228012) (lf 136354877866086) (lf 1630403))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x115a21fc3e7087d 0x185e0db861586c6 0xb3230cc2bb05d1 0x6aa30dc4490852) (w 0xe2c178461d812a 0x11dc24f812a8c3f 0x7a224fc00308ea 0x60c0394621828e)) (q (w 0x188e15d82ce80e7 0x18961bc822705e5 0x165a313c46508a1 0x2fa314c5ed0222) (w 0xebc1e4462b8216 0x15fc187856e8c5b 0xc6418885cc8c5f 0x14dc18785268c63))) (q (q (w 0xc5c2f546318c62 0x11a422a46338632 0x17ac08885948c6b 0x11b423285968c6f) (w 0x18ee27c84d28c73 0x4441c1846f074d 0x18fe23284388c7b 0x1652320c42b05cd)) (q (w 0x190e31c861308d2 0xb42322c20d05a9 0xc5c2c446478576 0xbde11782f68c93) (w 0x119c22a464b871a 0x193e07f80be8c9b 0x3aa248c491014d 0x3fc05b465181fe)))) (q (q (q (w 0x19560cd81548ca7 0x115a106c20d05b9 0x125232bc33107da 0x13a426c44838906) (w 0x12560a6824d0962 0x12ca32cc22f0015 0xbd2259c14d090e 0x3fc05c465b871a)) (q (w 0x197e04e856e8cbb 0x2a24bc487092d 0x119421945b98b72 0x19660ff86588cc3) (w 0x198e08b81150b11 0x3c2258c4b10299 0x832332c1110706 0xd4122466786c2))) (q (q (w 0x11b42c24669853a 0x19b604d80c08cd7 0x11ea337c1390aa9 0x5ac204467189ea) (w 0x522339c3bf078a 0x5ae204816502d6 0x934001867109a9 0x19d608080f08ce3)) (q (w 0xeea33bc4f509a9 0xd441974679884e 0x10041df467b8192 0x19fe0e881548cfb) (w 0xee2242c4870909 0x6b2243c2cd0856 0x7040f146818246 0x1a1618785548d07))))) (q (q (q (q (w 0xe7a343c10303e1 0x40c0f64689854e 0x11f423d80028d17 0x11f60e0844c88f7) (w 0x552346c26d0891 0x4d40aa468f827e 0x1a461f78562826b 0x1534349c1c10c39)) (q (w 0x53234bc54f0d2b 0x10a422444ad895a 0x109c1dc4699859e 0x135626a824c8d37) (w 0xb3434ec4290899 0x1a861b484628d3f 0xe24351c0c9065d 0x1a9e08080828d4b))) (q (q (w 0xf02354c0950359 0x11d400146ab8806 0x254311447588ee 0x1532356c33b08ef) (w 0x47c35446af8272 0x1ace08681e88d63 0xf1235ac30f086d 0x24405a421b8436)) (q (w 0x1ae6031807e8d6f 0x10da35dc319086d 0x3fc05d43138626 0x1afe1f784488d7b) (w 0xdc4126863b09cd 0x1b0602d80c08c77 0x1562361c0ff0632 0xdf41d246c5862a)))) (q (q (q (w 0xbfe17f84368d8f 0xbac364c42b0791 0x1b3603780808d97 0x117a1b9c37305e1) (w 0x72c0aa46cf86f6 0x1b4e1c1845e8da3 0x10da36ac3af0795 0xac41d646d7862a)) (q (w 0x19b21acc3590db3 0xfbc225466d80a2 0x1b3e23786ce8db7 0x7c436ec17d08b9) (w 0x121624280028dbf 0x202370c06f01e1 0x8c412146e380da 0x1b9e20584628dcb))) (q (q (w 0xf320bfc17f01e1 0x1c414d46e9875e 0x1b740e681548537 0x10e618a8438839b) (w 0x131612686770989 0xfbc1fa86778416 0x1ce14c80728dbb 0x105a11ac1ff0469)) (q (w 0x7f410e441787d6 0x18961808624843b 0x1022203c3e9080d 0xf841ff440987d2) (w 0xff61f083fc87ff 0x82a162c1f90589 0x7dc112420b83ea 0x4a608f8128844b)))))) (q (q (q (q (q (w 0xec2104c1f50411 0x47c09543b187ca 0x5ae1f4816a8257 0x1b720e6c1e50399) (w 0x47c24f46dd87c2 0x12062408002893f 0xa23cc4790005 0x12a40a6400388fe)) (q (w 0x12a6255814c88ff 0x9320a6c4af0299 0x134c12644ab89a2 0x134626b824c895f) (w 0x932269c4d90499 0x137c162424d89b6 0xec627683b0858b 0x10fa26bc4fd087d))) (q (q (w 0x13dc23f443f89f6 0x12ae27b84aa88ff 0x12821d8c4f70761 0x13e423c44a189f2) (w 0x12a627c84a888f3 0x128a257c4f9095d 0x13d426644a389ea 0x131e27984c6899b)) (q (w 0x532001c4f30005 0x13cc268414d89e6 0x1236274848c89a3 0x132224ec4e90939) (w 0x13a426e44c989d2 0x1206274848089b3 0x12fa269c4e909a5 0x130425344bf8982)))) (q (q (q (w 0x13062d8800a894f 0x2a12bc2570015 0x16bc00541fd83fa 0x7ce0f9800a89b7) (w 0x2a0ffc1ff0015 0x974005425184a2 0x13762a9800a84bb 0x2a26fc5a70015)) (q (w 0x160c00544e98b36 0x13ce2de800a89db 0x2a27ac5b50015 0x16ac00544f78b3e) (w 0x13ee292800a89f3 0x2a27ec5a30015 0x141c00545258ada 0x1e00382608017))) (q (q (w 0xec2004c00904c1 0x7d436e42618242 0x1c00485b88763 0xdfc00445078c12) (w 0x5b422a455386ea 0x7822c1c4070adb 0xf742ba459b831e 0xf742fe459f8afa)) (q (w 0x160c22845a387b2 0x7b40e681f08b07 0x169e2618208839b 0x16ae1dd84270891) (w 0x16be15f82bd0ce1 0x6660cf819902a9 0x67e14f82a30499 0x10922d8c3f1083d))))) (q (q (q (q (w 0x19ea2dac3a10cae 0xc24945bd870e 0x13c41ff46578152 0x1c403f43ff89a6) (w 0x7240a684ba8cf7 0x12ee1c6845e8393 0x89c30f46dd88d2 0x19161af86448dd7)) (q (w 0x1bb6003800909d9 0x20a377c05d0105 0x1bce02e86f1809a 0x1b8a37ac46908bd) (w 0xcc416746e38082 0x1be61f6841e8def 0x1e237dc2ad0105 0xe8237ec06d00c6))) (q (q (w 0xeec2a146ff8546 0x107a090c11f0242 0xfbc1dc4701851a 0x1c1619d83a08e07) (w 0xf841f3844b0c15 0x11fc25c81c68e0f 0xcec2d541c78366 0xf9c0e344b987de)) (q (w 0x11220e3c44f0892 0x10f4226470987ce 0x1bcc37185b88e17 0x7e40fa82cc8e1b) (w 0x1c4608181ee8e1f 0x5c10484850995 0xbf417a471383ea 0x1c261f087088e2b)))) (q (q (q (w 0x121a38bc15b089d 0x1c2a1fcc3f90406 0xb41e644878376 0x1c6e0bb86d48e33) (w 0x16ba38ec3af0775 0x1c3c16782d30406 0xa2414683c88e3f 0x1c8e13282088e43)) (q (w 0xd12392c3af0771 0x134423d84e3011a 0x11a42c9472789aa 0xf52395c6110e53) (w 0xebc38c472d845a 0xfec0ad844a8e33 0x110c1d9842c82b7 0x110e34d844a8767))) (q (q (w 0x56a011c02303f9 0x137a0adc3fb0cf2 0x1c5a1fdc0070012 0x11cc22f469b82ba) (w 0x1bb62c886ec8e2f 0x9a613282690c35 0x13c626984f107f9 0x1764003800909ed)) (q (w 0x186e080870c89ef 0x8a386c4bd03a9 0xcec1ce40238012 0x1cc615283a08e5f) (w 0x1cce302800909e9 0x112239ac2650771 0x7411d47378876 0x1b403c47398486))))))) (q (q (q (q (q (q (w 0x1cf614e83a08e77 0x118a38dc71b03c1 0x1c841cf473f871a 0xa1c14183c88e43) (w 0x13b2390c721050f 0x204041806d00ba 0xfc02584ec8e83 0xbc61c282f08e87)) (q (w 0x11723a2c1c10895 0x11ac21a4747882e 0x1d2e02284dc8e93 0x10d23a6c3ef0885) (w 0x7043a6474f88da 0x7041f7844e8ea3 0x156c1ee85628ea7 0x73623481cc8eab))) (q (q (w 0xcc0c083d30285 0xf4e234845c8067 0x10923abc06f01d5 0x1b7c3684759854e) (w 0x1d6e15383a08dbf 0x82a3aec29d047d 0x118a3afc4750986 0xf6c2b1476180e6)) (q (w 0x7a23b2c55d0ec7 0x12405b47678396 0x46428047698136 0x73c1b186348ed7) (w 0x1dbe04a82ce8edb 0x1b423b8c307086d 0x40c0f6846102fa 0x6640f447738d0e)))) (q (q (q (w 0x84c16a4775821a 0x3c23bcc30d0eef 0x63c211477b8062 0xebc1eb83ba8efb) (w 0x70c34d81e28eff 0xc7c19182ce8387 0x7e404a82d08647 0x8416b478183ea)) (q (w 0x3ec057402185aa 0x104411483d48f07 0xde415583a48f0b 0x1e1e10982d886f3) (w 0x2ea22cc1cf08b1 0x1ba42d447898212 0x1e3610983c28f17 0x1560838055016d))) (q (q (w 0xeaa3c7c46508bd 0x4141d34791821e 0x1e5610983be8f27 0x18523cbc0f90d11) (w 0xc0417b479987da 0xac41d2479b86fa 0x10260b784088f3b 0x11821c0c3810749)) (q (w 0x1e423cfc2910526 0xd2c19747918706 0x10d61838434865f 0x20a3d0c1c10351) (w 0x19a41d047a380ca 0x48c1e14669816a 0x1e9e19d82cc8f4b 0x7ca3d4c38705e9))))) (q (q (q (q (w 0x1eae01783c50036 0x2f41e280890d01 0x1092340c56b0f56 0x15423d5c45707da) (w 0xda437347ad8272 0x7dc17383c90f5f 0x16ca3d8c1fb03f2 0xc242ce87b107b6)) (q (w 0x1ec63d685a90d02 0x1a043d883190b6d 0x1e2e09c878a8d03 0x1aec2db83dd0aa2) (w 0x16cc34085a503ee 0xf643d685a88d03 0x1ec602d862a8f5b 0x16942a881f70f15))) (q (q (w 0x16923c5c6810426 0xc4c2db82130f5a 0x2da2d2c78b0d02 0x3fc34080bb0472) (w 0x7d40fc82d10112 0x2fa11cc5a50b32 0x1a0618b85a580b6 0x772098c1690261)) (q (w 0x1c27441698382 0x13a23c5c5c90012 0x65432a47ad8136 0x1ece15d82ea8cab) (w 0x1ed6137831f0499 0x121214dc2ad0535 0x1a7a3dbc08f012e 0x2427d469f8676)))) (q (q (q (w 0x223dcc533000e 0x1cca3ddc2ab0562 0x2da399c605000e 0xb2c0d547bd80ae) (w 0x60c14c84168f7f 0x11bc36f81ec8307 0x1b7e0a781d283db 0x1e823e0c2830449)) (q (w 0x134c21f47a1823e 0x20406d807c887f 0x36e262872280fb 0x1316231836905d1) (w 0xcc41f681b708ad 0x3f41d0842503c6 0xb12269c18f054e 0xc3c2a042c589a2))) (q (q (w 0x1f0e19d86228e47 0x2da329c05b0ca5 0x1e8429e47c58086 0x1f1e10982da8f43) (w 0x40c29d865503d1 0x47c2a281a9036e 0x14fe3d0853f0a7a 0xb3a2a2c6b10a79)) (q (w 0xc5c36046b18676 0x1e8602d80b68d83 0xce437f453b8a76 0x151429d851a8f93) (w 0x14f408f81ac8a77 0x146c07f853b0112 0xd8c22a451b8a8a 0x10dc28d87228a77)))))) (q (q (q (q (q (w 0x1c8e0cb86cc8a8b 0xd121d6c2910759 0xf7409047cb84ce 0xfb42a387c70a86) (w 0x2240db861506c6 0x150408f81ad0352 0x152429f854b0a36 0x6aa08fc53d0a8a)) (q (w 0x22405d41218382 0x46c15b86f28177 0x8e611c85228a37 0x1022130c1fb04c1) (w 0x1e0411c427d84fa 0x148e17e87768813 0x1b5229ec3d90dd1 0xf6438c453f87b2))) (q (q (w 0xde618083788a83 0x1c722a1c3e10f69 0xf841ff454587b2 0x7b608a81ec87ff) (w 0x56a2a3c3dd0e05 0x4043a0415b82b2 0xfe619f83f88a93 0x145a134c33f04d1)) (q (w 0x16e22a5c56500b2 0x932381c565008e 0x6b238cc3330672 0x47c3af471d824e) (w 0x1bde37b84508e83 0x11621fdc5f107f5 0x28c174475f88d2 0x28c11086708eef)))) (q (q (q (w 0x19c608f861905ce 0x1e0625784e706dd 0x1ed612683370599 0x1f3608f84850e82) (w 0x1f3e19f868d0599 0x47c23a848f0131 0x123e1f7877e8133 0x1b6a209c41308c5)) (q (w 0x2a33cc3ef0cf2 0x1f462898009000e 0x115a1d6c3ad074d 0x5741ff47d386ba) (w 0x12520aec41f0846 0xef41dd826d07e6 0x8b41b943ff823e 0xad4157800686e7))) (q (q (w 0xad6233845e855f 0x1f561cf82670739 0xa23ac11f08e9 0x47c23c4003823e) (w 0x16be08f85ae88f3 0x11ea242c11f0909 0x47c240447b823e 0x12c608f84b08903)) (q (w 0x12b2259c11f0965 0x47c23f44ad823e 0x12a608f84a888ff 0x1c7a0a6c11f0299) (w 0x47c0e3471f823e 0x195e08f8656838f 0x72224ac11f0929 0x47c39341c9823e))))) (q (q (q (q (w 0x1c4e08f87128e4f 0x16e208fc11f0f6d 0x134427147b78136 0x12223e5c7cb0faf) (w 0x10fa3ecc03b08ea 0x10fe216871f0642 0x1c7e1b583330739 0x179c003800909f9)) (q (w 0x1f76242824c8fb7 0x1f7e1b283510f71 0x38e07180e701c9 0x39e0b7816d01c9) (w 0xd0625584e10681 0x6a40d58015093d 0x124623c8490893f 0x135204cc0850131))) (q (q (w 0x5523f0c36d06d6 0xc4416e47e38266 0x1e5204fc215013e 0x1f9e2f887e587d2) (w 0x15823f4c0bf0a65 0x133411247eb8272 0xf6c302422589aa 0xfde1fb8494899b)) (q (w 0x191a389c08b0e25 0xfac1e947ed812a 0x1fc61f5845c8fdf 0x1724310809d016d) (w 0x118c1b4839b0676 0x11bc3ed82a707d6 0x97c12d87d10fe2 0x1a841cf462184aa)))) (q (q (q (w 0xa9c31087b901f2 0x7940f3846f0fb6 0x96c0d087d10fe2 0x1584302825504be) (w 0x1fbc30641e787d6 0xa9c21141e783ce 0x97e238843884b7 0x2da21cc6150c19)) (q (w 0xcc41d044718136 0x90c15b81a48c43 0x1a861f586a08fdf 0x44c05c809b03fd) (w 0x1fd61ab83a88fe7 0x10e2315c3170c55 0x10e61f481b70382 0x1034207832507fd))) (q (q (w 0xa741e4839b0c0a 0x16c1208245043e 0x25421685330612 0x16b41ef81a70592) (w 0x6e43f585fb075e 0x115c19884390b92 0x70430687d30bce 0x79c2c881b707d2)) (q (w 0x109430242c98402 0x19a21ffc185053a 0x91402d853301f6 0x1c842a085ae8cd3) (w 0xc2429980fb015e 0x6b41db83ff0cd2 0x81c10182c9059e 0xf642d683df0402)))))))) (q (q (q (q (q (q (q (w 0x17243f585fb075e 0x179c22b83310872 0xfa40e0860d0fa6 0xb260f38591036e) (w 0xb241de81a705a5 0xf641f484570662 0x1fac2fd85f1075e 0x17240e0860d036e)) (q (w 0xb260f385910872 0xeea1ffc38308c5 0x1f9a0b0c15f02c2 0x6fc259466987b2) (w 0xf0410e47d38372 0x78210ec3e904aa 0x3ec3f4425581f6 0x51c0a147e781ea))) (q (q (w 0x5141e04143805e 0x87c3f7414787d2 0x79c0a8830d0a7a 0x1fac2fd81530286) (w 0x1fa62b081470be2 0x3ec0f184390af5 0x16440c283110a66 0xb84216443983ce)) (q (w 0x77c27381b506e2 0xc7c0db84af092a 0xf7c1d0839f0b6a 0x103c14581850b5a) (w 0xfcc121829d0daa 0x151c30683b907e2 0x50c21c82410402 0x179c29e821f02a6)))) (q (q (q (w 0x19a40f385910fd2 0x51c2f883af0c0a 0x1f9c3f585fb0ac2 0x16443f485e70872) (w 0x54c3f5814303ce 0x90e0a283c283bf 0xc5c2ec87ed0a65 0xdc62e482010602)) (q (w 0x17c40a3c1470ac1 0x79c0a887ee8873 0x14f410f81530286 0x872257c7eb0bf6) (w 0xfa40a28243042e 0x54c0a881a303be 0xdc42bd414583ce 0x87c0d282b7047e))) (q (q (w 0x5440a285f10a7a 0x1fac2fd81530286 0x5160f385e703be 0x10e40a284af0bcd) (w 0x5462078494828b 0x14cc09b87690981 0x3d407e80fb0a26 0x16440a2818503c6)) (q (w 0x1f841cd41a583ce 0x23c11f847b053a 0xb3c10082070406 0xaec1118331059a) (w 0xb2430685d908ae 0xf7c0d281b70382 0x54c0a185ad07d2 0x14f410f81df0b92))))) (q (q (q (q (w 0x17c40f38591028a 0x15843f585fb028e 0xc2c21b41438af6 0x50c21b8608828b) (w 0x50c3048319028f 0x50c183860882a7 0x14cc3b7857a834b 0x6942ec82bb02a6)) (q (w 0x115c0db81e2834b 0x694198833b0c1a 0x164407d818507d2 0x54e0a9853303ce) (w 0x18240a9830f0b91 0x1b5c2f341538286 0x51c0a1860902a6 0x51e23684328287))) (q (q (w 0x6ac04486c30ac1 0x18340a385910382 0x17220a9c57b0cc2 0x16442bd86930d6a) (w 0x14cc330860d028e 0xc04363415382a6 0x77e1f583fe834b 0x79e21d831f0891)) (q (w 0x87630c80ad0c45 0xe741cf8335033d 0x28c05284848487 0x10f40de844a8593) (w 0xdc61db81a88617 0xffe1ed81390bf5 0x18220efc1df0bcd 0x1584302815307fe)))) (q (q (q (w 0x8f4100864687ff 0x29423d821f0126 0xc6c26a82e70146 0xb1c19982bb0c32) (w 0x77c1c885ad07be 0x10e62ec853302a6 0x106c3f286d50be1 0x172422b81b703c6)) (q (w 0xcc43ea83e90872 0x16414f829d073a 0xe7c2b082a70a26 0x77c302853301f6) (w 0x164409c85fb071a 0x15841f5846307a6 0x1cba1f4c60d07fe 0x131221cc33b043a))) (q (q (w 0x15ec21481ab015a 0x3d40f481b70896 0xfa4299814307d6 0x1c8419a80da8287) (w 0x50c1ce839f0faa 0x151c00c87f108e6 0x17c41f783af0efe 0x17ec21c85c90fca)) (q (w 0x16b41ef85d90fd6 0x77c29984410722 0x54c30483e90c0a 0x50e07d816881b7) (w 0xffc1f5873f01b5 0x1344271834281b7 0xf7e18683a482d3 0x36a17dc2fb05e9)))))) (q (q (q (q (q (w 0x99c21240db8d42 0xfa61f7841e84cf 0x107a1f5c1b70355 0x1eca1ffc19f07ea) (w 0xaec3e744398a82 0x144c04d80548893 0x158409b84c109a6 0x77c302859101b6)) (q (w 0xe443f8815308e6 0x13c23841df83be 0x158409b84c1095f 0x36e06d81df0212) (w 0xf2a0efc33d0e61 0x13342fd44c182f2 0x54c30480db0272 0xa1421140db8ac2))) (q (q (w 0x3dc2cd4153851a 0x139e0368500899b 0xad2289c02d0131 0x88c17545338706) (w 0x109229ec2c9090a 0x1ed2134c26907ea 0x10e2265c4cb0416 0x13941a144398446)) (q (w 0xbac17382c90646 0xb3c168826b03ea 0x10ec22644e58576 0xccc26a4561866e) (w 0xb9c3ea839d0506 0x16222bdc2bb073e 0x1eec03945918a66 0xea423080c9056e)))) (q (q (q (w 0xe0c237866501da 0x12aa2d6c0db0222 0xd0c27284e10512 0xb3c168826b0646) (w 0xb2438c43238576 0xe541b680af09c3 0x112a272c2bb059e 0x9ac3a0444b887a)) (q (w 0x172600987408b6b 0xe542ecc0130169 0xaec16882cf09ca 0x1604299857289cb) (w 0x29405187408bcf 0x3ec1d045f183ee 0x14cc09085668bf7 0x18162a680950a9e))) (q (q (w 0x25416783310b59 0x181415d85ad8a9a 0x6435446058ab2 0x1836237845e8c13) (w 0x3ec2bd46698ab2 0xfb420f85628af7 0xa2c2bd854f0ebe 0x19c426787190f82)) (q (w 0xcc410382c908f6 0xb9c19982d104d6 0xaec167833b0ace 0x139430c80a50146) (w 0x157c2a680950c0a 0x18242f8457b8aa2 0x139430c82e70af6 0xb3c168826b0c0a))))) (q (q (q (q (w 0x15342a8855f012a 0x6ec225457b8576 0x125c00080a68377 0x9ac11c87190cee) (w 0xf94216444b8666 0x14cc2f0449787ce 0x138c263820a8be3 0x9821a1c26b0686)) (q (w 0x82c33b84c30442 0x9ac1a18445085a 0xcfc19b84d484c3 0x130e0de81a88687) (w 0x131e16785b505a1 0x6ce19081b309ad 0xb3417380170a25 0x135e11c82bb0c32))) (q (q (w 0x138e22f84670bd1 0x99e0b4826f04cd 0x99a00fc01f0261 0x1622098c153063e) (w 0xbaa133c46908ce 0x9342498289014e 0x8e415d811f0006 0x117a047c08f012e)) (q (w 0xdb42f680a784ce 0x1324252449386d2 0x1bd42b4420b8416 0x55606d8154894b) (w 0x19fa289c0db0d1d 0x36c33945b581b6 0x182606d86d08c0b 0x662003c0db000d)))) (q (q (q (w 0x36c004419981b6 0x154e06d85528013 0x1dd20e6c0db0399 0x36c3b9467381b6) (w 0x7b606d81ec8cff 0x1eea32ac0db0ca9 0x36c157468f81b6 0x8e06d8022855f)) (q (w 0x4d2350c0db0fc5 0x21424840db81b6 0x44429541358472 0x6140f446c38212) (w 0x1b4600385248d8f 0x1472252c4a50b01 0x57c094457b8af6 0x4a61f784b9089e))) (q (q (w 0x113a0afc46f0bd1 0x1cc625c83ef034e 0x14e428f87c30a6a 0x1d7e04a857c8e7f) (w 0x1da63e185bb09c9 0x80c3f084a30251 0x1d7c2b585810f4e 0x1cfc3b480950126)) (q (w 0x183429541298576 0x25430685728e7f 0x18361b4873f0c46 0x1dbc29041298252) (w 0xaec094873f8ad2 0x22408487a08253 0x153439885628213 0x188c09481090ace))))))) (q (q (q (q (q (q (w 0x57e0af867e8213 0x79c3c082850e01 0x1b042f641e787de 0x8e4166820303ce) (w 0xaec334815f0156 0x2ac08486c306d2 0x42631180890252 0x4a43e180890ca5)) (q (w 0x164a0afc5970a9e 0x2ac11c83f903ce 0x4a4084859702be 0x7d43e486768213) (w 0x1a6c0bb81c68253 0x19dc1d88269083e 0x4a41cb801703ea 0x57e32a81e88253))) (q (q (w 0x9b41fb41c78206 0x11342278173087a 0x15ea1cbc1b70c12 0x1e9c29a8397038e) (w 0x71e15d82390a72 0x16043d381290af9 0xdac0e38093012a 0x42430682bb06da)) (q (w 0x71e00486d08253 0xe5e0db8561072d 0x19da094c1290c45 0x1b1c00b823904d2) (w 0x8e41b6836b072e 0x9a615d82cf059a 0x158c13481ed0ab1 0x2ac0848567022a)))) (q (q (q (w 0x4540af41098252 0x72e0e586a082bf 0x4a4084815f82be 0x4a615d873e8213) (w 0xe4438b42698212 0x3c21cbc369085e 0x1563e280550ec2 0x22433186c10b11)) (q (w 0x9a408483970a9e 0x91c124836e8213 0x1bd40848622848f 0x1c26e410986d2) (w 0xdbe32a81f084d3 0x4a21cbc0590481 0x3fc02a41298212 0x188c2a780890763))) (q (q (w 0x426094810906d2 0x14f2094c4390a5d 0xaec28f8577011a 0xe44217847287f3) (w 0x113a21cc10903ae 0xac17545618382 0x23416480b3090a 0x117a306c2bb01f6)) (q (w 0x10e621c865386d2 0x11f629c847d0a3d 0x17ec30682650499 0xaec16680170e1e) (w 0x42c36042658c46 0x1c00484f28bf7 0x6e40df84b08cd3 0x14ac04a85728d37))))) (q (q (q (q (w 0x15840e083708d87 0x15f2363c51f06e3 0x1e04142828d07d2 0x10e410186c7012a) (w 0x42431182cd0e1e 0x1e940d442038576 0x15840e083e987da 0x80428f852d0d8f)) (q (w 0x80c15d8109059a 0xbac05287408da3 0x1b4404687810512 0xb3400b870f0872) (w 0x23610186230576 0x4e41fc84eb048d 0x10e4046826d0ac2 0xaec16680170e1e))) (q (q (w 0x2362bd81090c46 0x10e438781e70af9 0xc9423e80950492 0x80e0848623011a) (w 0xaec09c83f90995 0xc9423e80950406 0x15ec046824b0492 0xaec16680170e1e)) (q (w 0x1532046c1090c46 0x17ec2b9420386e2 0x156a101c20306e2 0x80c100854d0d8e) (w 0x22415d82cd011a 0x80e08484390c46 0x91e04483690761 0x23604682030c46)))) (q (q (q (w 0x25429c811700a9 0x17b42c082cf0112 0xaec21c808d0ace 0xdac132408d86d2) (w 0xebc1de420386da 0x92e0c180f08493 0x101a132c75f0a69 0x39422b806300ca)) (q (w 0xe8415384fe8513 0x1ee2175c0f50202 0x384064815500d6 0x10442da87df01ca) (w 0xbac12583258826 0x2241b4846304ca 0x1542b1424b8c46 0x2241b480ff04cb))) (q (q (w 0xbae101824b0c46 0x41c07a875b0a05 0x1ca083c54d00aa 0x98c04740738f7a) (w 0x32403980270012 0x3c423182990112 0x3fc1b5836901da 0x22412582eb020e)) (q (w 0x23e1b482030c46 0x41e31182b50d85 0x2241b483b10ab1 0x23c08386230a66) (w 0x236046810906d2 0x1372047c0930c19 0x2e4347809380a2 0x18aa083c317074a)))))) (q (q (q (q (q (w 0xcfc3c041098086 0xdba101c31f0676 0x1bc03c424b88de 0xdc618f878085d7) (w 0x3c41fcc1390305 0x108c0c785030202 0x1294231857d0816 0x2341b4833b0726)) (q (w 0xdc05944138a9a 0xdc61b8808c8873 0x149402582af0ddd 0x3b407880c900da) (w 0x54c0c2818f0a06 0x15f4125856906e2 0x15342b58369020a 0x23419f84130ae6))) (q (q (w 0x6aa1b8c4130bce 0xa342f4841f088e 0xdc43618203050a 0x80e046833b0b42) (w 0x4dc209c09b09f9 0xcec2ac82030762 0x1df2101c08d06d2 0x118c23ec5350816)) (q (w 0x40408184ff0a42 0x11f427f44cb812a 0x1394290810108c6 0xe4c1b484cb0206) (w 0x11f61b8808d0812 0x102c192812902b9 0x47c29c84630a6a 0xe4c1b48089012a)))) (q (q (q (w 0xc7c19c836d0e32 0x11f41b8808d0812 0x107c1db81ac8253 0x118c205853502ba) (w 0xda415d82d109ca 0xce4094840906da 0xdc4046831f0726 0x138c0ed81308253)) (q (w 0x6424980b5035e 0xda419181690026 0xb4413585ed063e 0x14ac36185a10576) (w 0x80c1b8808d0252 0x4c602a85668253 0x4c40e680550a9d 0x5e40ea405581fe))) (q (q (w 0x166c0f184230362 0x6e421f415d831e 0xb4410383af0356 0x394031815482d3) (w 0x4dc27943258b6a 0x4dc276443f8ace 0x10fc0e6847d8a9e 0x15602a80ff0136)) (q (w 0x4c409b809b09e5 0x1ca098c56701fe 0x3c4231815d09ce 0xe4c1d880ff04ca) (w 0x1c6402a84bf072a 0x234055823906da 0x1ce1b482030252 0x158c036815d0a01))))) (q (q (q (q (w 0x57607f84dd01e2 0x3fc07883f908c5 0x1cc04d815d04cb 0x15425f83950726) (w 0x2ac11c836d0e32 0xda41018129011a 0x4a41b4826480ab 0x92a02ac0550ab2)) (q (w 0x4a62908073820a 0xfb422387a5035d 0x164c0f3841f0b16 0x1e0414682850496) (w 0x8040828391063e 0xaec094809505a2 0xcfc2bd805506e2 0xabc041415d811a))) (q (q (w 0x13ec3dc806b0096 0x324036806f02aa 0x3c4076818509fe 0xda429a8153031e) (w 0x70430e81050502 0xdc418f878102ba 0xcfc2bd80550722 0x1ae1b88409011a)) (q (w 0xc8c16880190359 0xe441b882bb012a 0x14cc29c415380aa 0x574204815282bb) (w 0x1ae02a837100d6 0x11bc33283f908c1 0x29e1c880a70b2e 0x13b20a9c1ed0a9d)))) (q (q (q (w 0xec40f3c1370136 0x80e07f81530496 0x80a125c6490b49 0x80e02a806b06d2) (w 0xcc41b48089020d 0x41c3df82d0820f 0x41e1b480ed0192 0xaec08382470355)) (q (w 0x23402a806b01fe 0x23610183710382 0xda404685330261 0x6aa02ac05500d6) (w 0x14cc2b3406b8112 0x41e02d864e811b 0x5c016821d0921 0xb3438782e7073a))) (q (q (w 0xaec30c8623010a 0x16040e78634810b 0x21419d83310ad2 0xb242ec82d08263) (w 0x1c62047c2bb011e 0x23e047839f0506 0xb9c0fb851f01f6 0xaec04281310c32)) (q (w 0x66c3b3408580aa 0x1cbc07a81318d42 0x19540f542038af6 0x14e410ec469039e) (w 0x1cfc101876f048f 0x1482101c57b0576 0x1f041cf4247848e 0x4c1648671099e))))))))) (q (q (q (q (q (q (q (q (w 0xb9c05280f5016a 0x64338428d8576 0x4c409c86a90b1a 0x29420482d1051a) (w 0xaec12380950c32 0xce419d83330af6 0x80e02a80850406 0x188c04bc0970269)) (q (w 0x186415d82e7005a 0x191c100823a826b 0xa741418719023e 0x10bc16f831b073e) (w 0x87c2048391058e 0xe5a08fc2bb05ce 0x13fc04b86470402 0x15ec09a811f01fa))) (q (q (w 0xb1c21782df0636 0xb9c016821f0722 0x21410186190576 0x23c3b7411f80aa) (w 0x1024173811f01f6 0xaec04282030c32 0x135c167408580aa 0x105414d408f8576)) (q (w 0xbc049411f871e 0x224049c115016e 0x80e15d854f059e 0x2241ce80f50f41) (w 0x732101c2030c46 0x7362a78567022a 0xa9c282415f82be 0x91e07a8113073e)))) (q (q (q (w 0x91c02d81e7016d 0xcec0e6815f0b26 0x57e02a80850406 0x12141da81b30859) (w 0xe241c786ec8367 0x6ac38e81b2839b 0x23a0d9c2d1035a 0x4dc292408f826a)) (q (w 0x153407f87a10136 0x1d1a0f3c085026b 0x80e22f8139071e 0x22123c0fd0d11) (w 0x17426e8155023e 0x394064806300ca 0xacc004411f81c2 0xe24069838f00f6))) (q (q (w 0x1374036865101e2 0x1efc0db811f0136 0x2ac07f809705a2 0x91c28080570662) (w 0xb9c016821f0ac6 0x2ac04786190576 0x21402a815f03ce 0xb9c0168096823f)) (q (w 0x1d741cf42478576 0xb4410082e7043e 0x4dc27a428d8576 0xa3407a87a10136) (w 0xabe055824700b6 0x20c07281970b69 0x1862191c2b300ca 0x21402a81e7055e))))) (q (q (q (q (w 0x5a422542af823e 0x76c211828b044a 0xb411c83990f7e 0xb4419c833b0666) (w 0x5a402d828c82d3 0xaec1738619048e 0x214055808f03ce 0x1540af82af023e)) (q (w 0x23e13a823e810b 0xf2c3e684270891 0x102c00682210a7e 0x4e423185250aee) (w 0x179c1738383026e 0x15cc30c80a50146 0x15415d856b0a3e 0x149208fc57b010a))) (q (q (w 0x13e05b804f0086 0x13c04d81090a49 0x47c2a68573022e 0xd0c314404f810a) (w 0x6431a81e908f6 0x6ac0d68221036e 0x1a8409c819b0bc6 0xcc42ac85a10b12)) (q (w 0x42615d82d10ede 0x6b40d98019098d 0x2d407b850c823f 0x804120803500b2) (w 0xb9c10f810905a2 0x1b0c30c80a50146 0xb7c163831b0a56 0x13c02a842f0576)))) (q (q (q (w 0x1e82084c0850ab2 0x162409b81150826 0x2ac04b415f8ab2 0xb40e081ab02d3) (w 0x1f6c20284568367 0x1efc1c4838f036e 0x79e19886a104ca 0x47e168811f059d)) (q (w 0x5a416781e705a1 0xb9c01681b30bda 0x57c30c85590576 0x15402780850212) (w 0x49609281a88213 0x4a20afc3890fb5 0xed42164129812a 0x5a60d581ad088a))) (q (q (w 0x6b40b4801904c1 0x21419b81f70356 0x4a415d82d1059e 0x4a602781090af6) (w 0x15ec0948383014d 0x15415d82e70212 0x1a4c04b81aa814f 0x25a094c02d0382)) (q (w 0xaec173802d012a 0x25e02780550c32 0xb9c094815d0211 0x29c15d80550c32) (w 0x102408f415d809e 0xb9c094802d0576 0x57430c80a30576 0x15402780a7012e)))))) (q (q (q (q (q (w 0x11bc0cd81f0812f 0x45c0a986a10496 0x21604b8109010a 0x232053c00904d1) (w 0x186415d82e70366 0x42404b808500aa 0x25c07f8681009e 0x4e427c404f8212)) (q (w 0x21607d80b480ab 0x10b204bc0950a69 0x13c1f282bb07ce 0x15fc235845e809f) (w 0x102c36a4109809e 0xf0c13e8024823f 0x54e0c7825a8253 0x4e40c186750a06))) (q (q (w 0x15cc231840b0afa 0x1cba0aec3690212 0xe0c084416981f6 0x13c35d857e8213) (w 0x119439785808367 0x6cc28f80fb0866 0x5742bf81090ae6 0x40c1b74109809e)) (q (w 0x15a40d9c46d02bb 0x42602781090afe 0x1aaa0f3c18301dd 0x9d41d441f1825a) (w 0x119c1c1858308a2 0x91e1c48506844b 0xfe0ce803f0df9 0x92e1b6822105d9)))) (q (q (q (w 0x9212dc3f507ed 0x1054231406780ce 0x9961ae879284c3 0x1ec2123c38f048d) (w 0x14da134c3910c66 0x4240e082690c3a 0x1a4c0844269809e 0x13c13486128517)) (q (w 0x60c231426988d6 0x75c239428d81e2 0xc6408342af84d2 0x14aa157c2af0637) (w 0xa2e15782690516 0x42434987530a69 0xa2c349852d0676 0x2d2145c109055e))) (q (q (w 0x47c2314337806a 0x19c219fc369023f 0x29409b84f3001a 0x16ec19c833f015e) (w 0x42415d80950e3e 0x4e430082cf01f6 0x42404a85f70576 0xa2c2f682af0a72)) (q (w 0x85c27d426984d2 0x1a840968137078a 0x4241348693055e 0xf1410b84f28517) (w 0xabe350812d026e 0x1652134c28b04d2 0x9a4235804f00e6 0x4c608181308517))))) (q (q (q (q (w 0xa2e134828b0b12 0xb3a1a1c76f0a6d 0x45415d87a10112 0xa2c29b86130676) (w 0xdbe02782690b2a 0xaec309833b0edd 0x13c084828b06de 0xdbc18d852086df)) (q (w 0x11dc084431b84d2 0xc6c14585970676 0x3e43ad426984d2 0x9a609882688517) (w 0x9a4350814f0405 0x88c11087dc8407 0xc6e09b85b884d3 0x13c1b7c0ff095e))) (q (q (w 0x131c00c82d086e3 0x3f42cd4397835a 0x419c86768753 0xe5e1cb82d1059e) (w 0xdc602783710a6d 0x6ac0d681bf0255 0xed622086428763 0x13c10184670bd5)) (q (w 0xfe604a80ae87ef 0x81c270440581f6 0x81e15d82d1059e 0x42404a85b7080a) (w 0xfdc1da837106da 0x422209c04f0406 0xed41b880fb07f2 0xed6027820307ee)))) (q (q (q (w 0x42404a82bb072d 0xed4052836b06da 0x13c2db83f70826 0x254103439786e2) (w 0xed6027860e840f 0x3ec103829f073d 0xed4209c0af040f 0x25402785b701f6)) (q (w 0xdc41fb83970212 0x87610e8594876b 0xed60278203076a 0x2d405280a30b91) (w 0xb44167826b0b6e 0x108e15d809501f6 0xed410e84278c32 0x4241b8839707ee))) (q (q (w 0x1d6210ec04f0406 0xd941914397831e 0x17ac29982028647 0xe416443b5809e) (w 0x1e0c103860e87ef 0x8742db845f06d2 0xed40848371012a 0x108c2024207809e)) (q (w 0xdc40278207076a 0x5742ca42078212 0x876027821d040e 0x1482101c20308ca) (w 0x10cc10e43718d76 0x88c36542038406 0x16d422a43b5814a 0x108e2018154880b))))))) (q (q (q (q (q (q (w 0xa5e22e829708bd 0x10fe22086390865 0x11c2224c3190a39 0xf742f0444b80a2) (w 0x4bc1e244618bd2 0x4e42af446b842e 0x5f60be841688e3 0x17ba20bc1cf0d15)) (q (w 0x105a23bc5f307b6 0xf742c9441788d2 0x124621f8595009e 0x1242249c20f0cf9) (w 0xaec1664491882e 0x16340f880da895f 0x162c2c983db0a9e 0x105c2ca804f0922))) (q (q (w 0xd4422b4417887e 0x117c1b48412887f 0x105c2a8855f01f6 0x112421844138ac6) (w 0x104e2ad84130923 0xd641d68377014d 0xc541ae810504ca 0x1242132c4130ab2)) (q (w 0x68a132c265012a 0x5ee041807b02f6 0x9921aec2a1073d 0x100437b426588ca) (w 0x104e2118456875b 0xa5c211c389014d 0x2541d684650f1e 0xaec23284310892)))) (q (q (q (w 0x44c05f426584ca 0x996132854c8227 0x104a1d6c1870d35 0x10340a844138b6a) (w 0xacc032827e82a3 0xd96200820f06ca 0x78a218c5330bd5 0x9942b2449181fa)) (q (w 0x12fe04e87ac84cb 0xbe21b9c30106e5 0x11bc36944c7870a 0x133e0fc85ae8997) (w 0x96a04cc2390131 0x7dc134425b87c2 0x5461f1815084d3 0xfa191c0590645))) (q (q (w 0x1054283403f8202 0x32422b84130802 0x118c07880f301a2 0x109c1b484630306) (w 0x4e42ff83d70bea 0x183c3038207036e 0x19d226bc661082e 0x63c23185170306)) (q (w 0xf5c21381e306d2 0x183c26b81390bfe 0x105c30380fb040e 0x198429b85eb0cc2) (w 0x81c1c88430840f 0x81e330857f04ca 0x81c132866106dd 0x9963708154840f))))) (q (q (q (q (w 0xdbe15882ab000d 0xa6e1c784110535 0x98220bc0c901d9 0x8a414d4261871e) (w 0xefc21f80228453 0x16d428984030d56 0x1d542498785027e 0x81c02787630aba)) (q (w 0x4fe15583808047 0x4e414dc5a308ed 0x81e103804f0046 0xe062be83db0aed) (w 0x8c10381f10d41 0x7c61ed85e88047 0x81e0a581b9093d 0x1592213c0230aa9))) (q (q (w 0x29a213c4270d6a 0xe72218c34d06be 0x15b4228443f8ca6 0x10fe289843f0662) (w 0x153c1b181cf08a9 0x3ec011855508ab 0xd8c2aa443f887e 0x5e40f044778046)) (q (w 0x120425881870842 0x6e42b1875507da 0x6ac20984570022 0x53c2af8551035a) (w 0x153c28981d102ae 0x2bc01480a308ee 0x11a4213854d016a 0x66403f414f887e)))) (q (q (q (w 0x5e6234854e82af 0x14740a780fb087e 0x7741d681e0829f 0x1104046855883a3) (w 0x3920a7c14f075b 0x3c2213c05d0142 0xa44040443f80e2 0x1c3223bc07101e2)) (q (w 0xd7c283414d829a 0x4bc10d434d869a 0x53e09c814e8437 0x6aa26bc0e900f5) (w 0x7640d544e18d36 0x138e00983bc83b3 0x76e0db81db0f55 0x552272c3550ef1))) (q (q (w 0x78a273c19d032e 0x6be0df81af02b2 0x78a202c3630809 0x7f2275c0f7031e) (w 0x3ec0ee44fd842a 0x7dc0fc82e68a7f 0x15ee1b186a28adb 0xb6a2cdc62f086d)) (q (w 0x2241b1814109fa 0x8c337414f829e 0xb04174414f829e 0x168e080832489fb) (w 0x222d7c06d00f5 0x164a2e4c2710526 0xc4432245d98eda 0x82613682088bcf)))))) (q (q (q (q (q (w 0xb5a136c38f0845 0x147404e84238622 0x2741b184228bdf 0x17ee0e7854e8847) (w 0x19ea306c0f503dd 0xa741538501021a 0x5940b7860d0742 0x9ec1988431080e)) (q (w 0x153c2b184530c6a 0x1c4c1dc416f8bf6 0x18b411183af0356 0x179c28e814f0aba) (w 0x153420e841b0b06 0x78c011855b0ac6 0x194c3aa839f0faa 0x17ba13dc16f036e))) (q (q (w 0xd8c0b7827b01f6 0x3ec211851c82df 0x5be0b7853a84f7 0xa5c053831d0f95) (w 0xcc414f84510802 0x11041ce839f0faa 0x194c2af85510046 0x115413d856302de)) (q (w 0xee6188878682df 0xe440bc816f0ab1 0x1bcc37184dc82df 0x4f40d141798202) (w 0x1854213816509ba 0x5e40c281e3036e 0xd8c1cf829d0202 0xa320b2c0fb03ae)))) (q (q (q (w 0x5941b48101029e 0x134c28084230a3a 0x68e0b787550ac6 0x18b21a2c7d70689) (w 0xb7220dc40d0442 0xab4053441d813a 0xd8c20e44318566 0x157220ec2130622)) (q (w 0x10740d14451829e 0x14740b28500883b 0x158c153841d02de 0x10fc0534165873e) (w 0x4041b4857b06ca 0x68c2b184d30a02 0x5bc13d816502de 0x10743b1845082cb))) (q (q (w 0xc442d2416582ca 0x14820b7c16501fe 0x9bc1a241a38eda 0x22c242427b883e) (w 0x34c2d1441d8122 0x1ee391807b01de 0x68a069c27b0741 0x4cc2da40ef82de)) (q (w 0x9ee109823e8347 0x14b4228c3af0859 0xc84173821f04f6 0x13fc02c87cb0582) (w 0x110429a84d3053e 0x14c411c81650046 0x1f540b7814f0a5e 0x3bc1ce839f053a))))) (q (q (q (q (w 0x10ac17083c88473 0xa7437c83be88a7 0x1b54296827b0426 0x13fc02c83cf043e) (w 0x5940a7852f09a6 0x14d4231840b01de 0x8e60b7823906d2 0x19405085af09f5)) (q (w 0xe3c3dc82b30646 0x59402c828d0712 0x8e407e84ff01ea 0x3be077816f029e) (w 0x2cc16180910fb1 0x88c2b682e9015e 0x139c2a4423985da 0xc8e3b685050e86))) (q (q (w 0xc8a22ac42b0799 0xe7c14e85d9054e 0x244393432382ca 0x15b417480af0582) (w 0x163229dc7d5073a 0xac29d45838eda 0x8e405982ed0542 0x14c27a453b873e)) (q (w 0x11442f945a5808e 0x1f2c19085a504f6 0xa7410f822105c6 0x1c843e545a58c06) (w 0x1694173842b0582 0x1f542b686030a76 0x594077839f073a 0x1f2a29dc4410046)))) (q (q (q (w 0x137a2d2c2e70582 0x4040d18427026e 0x14c005450f8a1e 0x143c13d804700b2) (w 0xb8c3e5832108a2 0x5940118441043e 0xa7c2698331053a 0xa7c3ea856d0b4a)) (q (w 0xe7c1ce84d30472 0x8e6220802301de 0x8e41f183e50795 0x1e8a11cc3230a76) (w 0xa341c781c709ce 0x15b43e58101063a 0xa7c1ce829d0faa 0x134c2818059073e))) (q (q (w 0x110401185790afa 0x5bc0a781650472 0x49c27142398646 0x1b402a429f8d6e) (w 0x168c273842700fa 0x16408087230b6a 0x5942fe82a70a22 0xe74198839f053a)) (q (w 0x1f60b7814f0472 0x6b211cc7290ca5 0x2d416483218022 0xdb41a24323815e) (w 0xdb4069445186d6 0x22c29e44e386d6 0x138a287c3230122 0x114c287836b033e)))))))) (q (q (q (q (q (q (q (w 0x15b637a858e8a77 0x14ec0fb81fb0791 0x8e4231840b0ada 0x3bc1b480230882) (w 0x1f41b48441094a 0x104c39285f28473 0x118c2bd8733082a 0x1144131826b04de)) (q (w 0xda401184410662 0xb841e6445180fa 0xb86126850f0856 0x164080818300f5) (w 0xa9428a846306c6 0x11441d0829d05c2 0xda40b7814f02ca 0x3bc03e836b06da))) (q (q (w 0x14ea03dc6030b66 0x3bc03e807b0f5e 0x125a03dc4410046 0x1f403d83e308a6) (w 0x7ec37383c880f7 0x139c04042a583ee 0xb8614e80590202 0x15f4269850309c6)) (q (w 0x15e4231840b0306 0x110411c82a500f6 0x5bc0a781650046 0x34a03dc07d06d2) (w 0x17f4269851105c2 0x160c231840b0306 0xdac03d85f90b52 0x53c03e836906da)))) (q (q (q (w 0x5bc0b280230882 0x1bb40e6857a80f7 0x1db439182610566 0xfc203407d80b2) (w 0x139c276854904ea 0x104c2da80a10c2a 0x141402c807d064a 0x3d40b283630eda)) (q (w 0x3bc03d80f901f6 0x14bc1ed8534807f 0x16341ec858a80f7 0x164c1ed858c80fb) (w 0xa6c20186a081a7 0xa6a077c165007e 0x4e401f80ef0f2a 0x4442a7403f82ca))) (q (q (w 0x236220808c81df 0x57a088c03f0759 0x4420afc41304c2 0x59601f826702ba) (w 0x5960b2803f0b21 0x5be01f84230a55 0x7361aa81050449 0x28c262416f82de)) (q (w 0x6d421642258586 0x12f426a81d50582 0xbb2001c00308f6 0xa0eac0a50446) (w 0xe2411287db04c6 0x17942d0845b071e 0x89616187768007 0xebc2608003023d))))) (q (q (q (q (w 0xa7c04881d88007 0xebc20d81d50006 0x102c22e846306d2 0xe01f85730daa) (w 0x22407a81a30511 0x120434d84e103ba 0x14342f285a1044a 0x47e19f85e9099a)) (q (w 0x81426c82a903b5 0x2441de84e10356 0xebc08f8127053e 0x17a4266841b0bca) (w 0x47c19f81d4823f 0x16d43cc8420823f 0x47c0b98187081e 0x15cc01f85e906c6))) (q (q (w 0x73401f85e90006 0x5bc08881650536 0xc01f85f08007 0x57c2bd87da8007) (w 0x104c1df82610802 0x139401f83630426 0x7342f140038006 0x178a088c03f0006)) (q (w 0xc088803f09ca 0xfe0d086b28007 0xe0018423029d 0x17e201ec03d0e75) (w 0xf6c301411188e2 0x4441f283e30796 0x1a4c3a7858e823f 0x171c183863f0c16)))) (q (q (q (w 0xc0c3a4415f85fe 0x181c0af857882cb 0x47e29885d7023e 0xf8c179821f07a1) (w 0x47c184838d07ca 0x163a088c5d70222 0x1cba08fc5790e8a 0xa14320415f86d2)) (q (w 0xd243c9416f850e 0x7360c784248347 0x15c20ecc3db0b95 0x15520edc56f0046) (w 0x8e601182058006 0x99e001802309d1 0x155a11cc2390aad 0x1e2a143c5550046))) (q (q (w 0x1a92144c4f70046 0x8cc1ea42a5869e 0x3c05742338822 0x121c256400f8166) (w 0xdec15a41c38386 0xb8619a824c8553 0xb3c0148013099d 0x4e05780b505a6)) (q (w 0x1504059802b0799 0xc0e10787548057 0x16c2192c04f0b0d 0x41c2aa433f8546) (w 0x54420f41078c62 0x7600e816a8693 0xeb601180030b81 0xef61c58385038d)))))) (q (q (q (q (q (w 0xf262b8800303b5 0xedc16e8331089d 0xd6c3ce43b78402 0x3c414c846287a3) (w 0xf5615f82ce8533 0x6421f1c3530db1 0x107c0bb84a9096e 0xf961f781bd084a)) (q (w 0x6aa203c3350e6d 0xd5c16e4423888a 0x1146165844e888b 0x15222dc38d05f1) (w 0x7fc22d405587b6 0x121e037860888e3 0x125e1ee860507f5 0x181418782670b71))) (q (q (w 0xcdc11f44a585aa 0xcde00582b901f2 0x12dc0c8814d0285 0x10940ad81770952) (w 0x16411f829d083e 0x7f426d833700ea 0xc2c3ed84dd03fe 0x99c27983ef07ba)) (q (w 0x94412b847109ee 0x125203ac5b904ba 0x6240c6833786da 0x77c212839f066a) (w 0x62607c82a70516 0x5dc19e8335066d 0x107c21283a1073e 0x7fc0fe875c82ef)))) (q (q (q (w 0xc2c0c4800b00b2 0xf7413384f307de 0x136c0f9847109ee 0x1374128825704ba) (w 0x10940ad8176831b 0xc2c0f984db031a 0x99c27983ef07ba 0x94412b847109ee)) (q (w 0x714092415b84ba 0xe641f281a8824b 0x49609283ef0b56 0x108c1ca80ad05d1) (w 0xfbc36d844f0852 0x5dc0d3807482ef 0x6240ad80fb024a 0xf7427983ef0616))) (q (q (w 0x16e43ed84fb04ce 0x136c187830d0622 0x97423884f703e6 0xb5403ac25104ae) (w 0x13dc0fe84a509be 0x94412b825d08e2 0x90402c82b8824b 0x7fc0fe815b8476)) (q (w 0xd5c26e825104ae 0x99c3024125824a 0xc3c03a85b907f6 0x11c427b81fd024a) (w 0x1d6128825704ba 0x136c2dc84970439 0xa2427484f703fa 0x95c128825d08e2))))) (q (q (q (q (w 0x1a4c0d986ec824b 0x1374092831909f6 0x1d414484f309d2 0x95c128825d08e2) (w 0x13dc02a804e824b 0x94412b825d08e2 0x15603a84e909ba 0x13b40bbc1c109d5)) (q (w 0x16412f84fb0016 0x141c120815b00b6 0xa24279812500aa 0x7fc0fe84dd00ea) (w 0x94412b825d08e2 0x119c0d1400b8a4a 0x1d6045847880ab 0x4961d784c10e35))) (q (q (w 0x56e39980070015 0x16ba0c4c2b10d1e 0x49424a418d8082 0x6ce19e83a08347) (w 0xd3c00381190df5 0xd3c003411986c2 0x5d40a641df86c2 0x7f60e980e483e7)) (q (w 0x14920ffc35707bd 0x89c003421d808a 0x4ec29240078cb2 0x153409dc38108d6) (w 0x9cc0e3423b8b3e 0xd0212bc3290522 0x1dc40ed425d84d6 0x10bc2cd8581058e)))) (q (q (q (w 0xf1413c801c83b7 0x1c9200ec12f0782 0x7aa12fc3ef07ae 0x1a2a0bec45d02fa) (w 0x15320f5c57f08da 0x7ac3048687032a 0xbd20cac57f08da 0xc2417941eb877a)) (q (w 0x140c31080f90a3e 0xa7415582ad0ae6 0x99e14783c904ae 0x9cc1338351038d) (w 0x9e608180ec84cf 0x262144c3310e79 0xb9c30c8017005a 0x52409680da805b))) (q (q (w 0x167c38b80590342 0x96415c854d0702 0x10bc139825706ce 0xd2c0e3409984ce) (w 0x26413980db8556 0x68615581c68133 0x167c147c2130c09 0x26613382730132)) (q (w 0x15cc1d080f501e1 0xa740e382950556 0xd3c12b82730662 0x95c11682f884cf) (w 0x99c2b7804f0ae2 0xc240f542918132 0x79c23141eb84e6 0xab40e3832b03cf))))))) (q (q (q (q (q (q (w 0xe8414580f50a06 0x9cc12b8331053a 0xa442be81eb0a3e 0x7ac06d857283d7) (w 0x99c2b740db84e6 0x26406d8571009e 0x6841a585728133 0xa2206dc57304e6)) (q (w 0x6542b480db01f6 0xc4c1b341958132 0x76c220827304b2 0x65428f80db0722) (w 0x44a0d0c0990afe 0x9cc15c831900ae 0x2642bf80db0722 0x2660ca851f0342))) (q (q (w 0x73206dc30f0f0d 0xadc2ba850307de 0xf6c04c829d0ef2 0x15fc2de83c88133) (w 0x15fa089c44103b6 0x65622081db0476 0x15a40d0c469052d 0x44e2498113038e)) (q (w 0x76c2bf82f30791 0x131c0e341cd8882 0x8b439684110926 0x11040ed857f0792) (w 0xf3c10f82f883d7 0xef40f58577032a 0x76c2bf83c90926 0xef423141eb8882)))) (q (q (q (w 0x102c269850306ca 0xf24180857303d6 0x15fc2be8113032a 0x71a0f5c44103b6) (w 0x134c281835106ca 0x1bac0ca857d0226 0x11040ed857f0792 0x1a94003423b83d6)) (q (w 0x76c2bf83c90476 0x7ac1de81cd0882 0x11040ed857f0792 0x44c269850306ca) (w 0x15ca089c1950afa 0x15fc1e481130552 0x1e42089c44103b6 0x15cc1808467056e))) (q (q (w 0xf2407d80f70a06 0x73622081db0afe 0xebc205872d0aed 0x5861f981610842) (w 0x15fc1e4822d08b5 0x7220f5c44103b6 0x5840f58577024a 0x15e40f081e30362)) (q (w 0x65408983c90aea 0x58622081db0afe 0x87c11686e90aed 0x15d40ca83bd05f2) (w 0x76c2bf83c90226 0x19435341138882 0x153408982b300b2 0x5840c2818f0a06))))) (q (q (q (q (w 0x586184865a8227 0xf2408981cd0a3e 0x44e22081db0afe 0xf2408986dd0ad1) (w 0x15f422081db0afe 0x65607d81e28227 0x9ea0d8c10104c9 0xbf432541c98456)) (q (w 0x7860898580839b 0x14920f5c65f0cb9 0x149211dc1cd0142 0x8ec16c81cd042a) (w 0xbbc23141cd85fa 0x1d604880748477 0x6320b7c28302dd 0x18413f418d8566))) (q (q (w 0x2c27a40618432 0x155c027855484af 0x15fc027857084cb 0x8c2ee42678ade) (w 0xd4c05342838b9a 0x151c2c04289868e 0x20a148c5750afa 0xdf417d42958332)) (q (w 0x1561ba8054852f 0x6b214cc38f0531 0x1c240e141ad8116 0xae1ec802a8387) (w 0x116028804504ad 0x1472028c3db0c01 0xaec0f680730b5a 0x8c34a856683db)))) (q (q (q (w 0xfa42b042b18a9e 0xb2e0e082010596 0x7c0fe816701c9 0x9f407381fc803f) (w 0x8de11b80b881cf 0x8dc1d2855304ad 0x39c1e18303042e 0xb2c1668331003e)) (q (w 0x153408b81210112 0x153c158851d062e 0x13c15d87550ace 0x1b0400fc02303da) (w 0x1460288610846f 0x8c406983810242 0x191c12b82010482 0x13c11b80890136))) (q (q (w 0x16c18b802303da 0x14202dc10b003e 0x26e011804f0272 0x1ea11bc139003d) (w 0x13c11b80d30d26 0x7b400f805b0136 0x26e027859f00b7 0x16c00f813b009d)) (q (w 0xf8408f401f8136 0x26e064815a80b7 0x47e21d831f0899 0x7f407281670049) (w 0x161a09dc27304e2 0x59e2ca8585003e 0x6320f6c2170789 0xadc3e8418d80ca)))))) (q (q (q (q (q (w 0xa941c181ff07a2 0x8de1ab830d027e 0x9c601180030b89 0x159a139c10507a1) (w 0x4e43004205840a 0xac6064832e84fb 0x1112166c3470ef1 0x3e428c42d98112)) (q (w 0xabe15785f685d3 0x117a0f3c0c903cd 0xabc2b342ef8712 0x80c1eb827c855f) (w 0x159c3058611055e 0xe2413b86688407 0x11dc03c80f10102 0x83c04783be80f3))) (q (q (w 0x83e1ec8724811f 0x6ca019c0330475 0xdb41b5824d033e 0x12ac2d341b38486) (w 0x90e07d87048477 0x1fca13bc2750785 0x15e179822f00ae 0x966127825906cd)) (q (w 0x149213ec33b095d 0xf5c2ba8137003a 0x153408484410afa 0x15c4217862f03b6) (w 0x15da00ec437060e 0x15a00ec01d0d5e 0x1b429240578612 0x117c18084728213)))) (q (q (q (w 0x784220838d05ea 0x1abc163838104ce 0x76e0eb801d0afe 0x8720f0c10503fd) (w 0x15bc18881eb0cda 0x147c0f5c1db01fe 0x8761c6871483ff 0x740eb81130e2d)) (q (w 0x4040c6852484cf 0xa9c2428503001a 0xe7c0e3857d0366 0xe3c1c4822503aa) (w 0x15ac2bc826706d2 0x15dc089858101f6 0x15cc0ff821d0ae2 0x7fe0ed856f0d5e))) (q (q (w 0x99e0ed856f06ae 0xebc2a3820105a9 0x99c3bc85750afa 0xda415a8581061a) (w 0x15dc0ed856f03fe 0x99e00e857f0d5e 0x7fc0ed82970add 0x10ac1c083cc855f)) (q (w 0x15fc357857705ce 0xd5c3bc42b5803a 0x3d407b823685ab 0x3dc16c80b481ef) (w 0x87c186823d006a 0xabc1338571056a 0x76c2b781ff0a3e 0x74148857e81ef))))) (q (q (w 0x15f210fc575075e 0x87c10080f70132 0x7fc0ed856f05aa 0x15dc15783c90b02) (w 0x7ac00e857f0d5e 0x740818568803b 0x3a4357828c8133 0x57c07640e98132)) (q (w 0x160404c81cd0ade 0x42428140f78226 0xe7c24282a7001a 0x3b41b481d5044a) (w 0x3a407b85710366 0x160404c856b0af2 0x1abc2bb857d0226 0x1d3))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,139102516093015),(3,119861197504711),(4,119860593524871),(5,8993669233),(7,17593863946245),(9,262471096758649569834780794900),(14,532532),(15,123703179010133),(16,120960776315013),(17,16979255381),(21,36573806527539157284364295),(22,232759024658543935502294384661),(25,119311441649832),(30,6493974574008512905351),(31,106115489931409),(34,1253513),(39,66527433515093),(40,1135033558257049705),(42,139103322202328),(43,122060220342417),(45,105561505874027),(48,71334740884036637108084869),(51,7231902889799566033029),(53,9999712309),(57,15101075625),(58,14499438108649850052614),(60,76168820610291248271523964),(61,1035911485299957784),(62,8486529200182671515712),(66,436884899660726280),(70,16980385960),(71,125907840319624),(73,106114147623060),(75,684608721716158485),(76,1318964),(77,113263389139078),(79,120960574496901),(83,119860593524904),(93,118757994471445),(105,1035933475532513344),(109,136904567333012),(113,1004423675800354956),(115,9298226487220466090132),(116,644068076517851161),(119,123706333732928),(131,954847241695821848),(136,876630),(140,547233879785268486219259510917),(143,68725852823612),(144,68723839246356),(146,3837386693622905561120),(148,76170776127303093832450181),(149,1315106069726666756),(152,1581225),(154,1253428),(157,5111684741021174761420978465603717),(159,1013430876934627488),(161,4612122903329531928601),(162,16711868569),(163,2040001),(166,477416199010238508),(167,139103724306519),(168,279808000370424893023302664236),(169,4169459613798484156433),(170,1425580),(171,7674714817361918148748),(173,119860593524870),(174,17181450409),(176,1761433),(178,16711950551),(179,9150598488138068787264),(180,4612122919273994133529),(181,1135037411916849288),(183,468430991934496847),(187,4612194960922965647377),(188,114361021825169),(189,515041091128496350622567727240),(190,1153047962270048444),(191,14899601568),(193,16040902799),(196,123709689569486),(198,112710680453255),(202,436884902009765913),(204,12953460881),(207,123314603042287727034376258),(208,16980238529),(209,1182081070102621328855738443689696616910258208),(210,1013430876867526816),(214,29139474259987),(215,292763115857379348),(216,14899576977),(217,1010196855158174857030407831584),(221,68726725025851),(225,14610384306913283522592),(227,119860593524788),(228,8449568166842706493575),(229,12953559209),(232,122105677222655503794348064),(234,463922444504342535),(236,954829648503300180),(239,121510330744965),(240,123709958037712),(243,126458737156256),(246,15369273477),(248,1008872844031746144),(249,477416199010263084),(254,76170444067899767402954892),(257,138546787311701),(258,756672915240050772),(259,30225580753349873957486598),(260,1459226208289464324),(261,1319609671501783044),(262,990910679573176468),(263,544994935452770372),(269,125908376952965),(270,1761493),(274,51682885181459),(276,15503843473),(281,15503909071),(282,1035945575865442438),(284,139102583586937),(285,262470492258846274375257702404),(289,4612122914325856264217),(291,136354408792184),(292,468430992873914404),(293,463924093772226582),(294,15053020595190753755202),(296,13758414980),(298,436884902143983641),(299,1097860),(300,1135030266232471759),(301,309519165997544756919495245870),(302,262472305979671137239970652226),(303,563012082741321796),(304,1695919),(306,963886879765110888),(308,262474421489161483201370275844),(310,14966948008),(312,1139537157682937943),(313,123709958062285),(315,1031439227391869092),(316,14899749018),(317,1031441426616467592),(318,563003285574426692),(321,1139547059529613432),(323,139102583947432),(324,1013431426489106600),(325,508960090381033489),(326,15436857504),(327,138553834774732),(330,7674714817361918132360),(331,15101255893),(332,1695904),(333,126459139006569),(335,31435797993665150559920133),(338,1794261),(340,16980386007),(344,15101313243),(354,2150158273189152981948456065581074),(356,15089828501747556081668),(357,69215615241799853479993365),(358,125909182669013),(362,15369773269),(368,1010196854899879905402200621122),(372,9297807599672186118169),(373,6494042131851214160008),(375,2097371),(376,120411020517574),(379,122060287959175),(383,16711868629),(389,68726724976693),(397,136350784323704),(400,29138400387077),(401,123615875086331373187964948),(402,7896071221203576725568),(415,4169459613798752854093),(417,74959009166787955059736629),(418,307041169708493863709275947074),(420,18777536198221792417160497933645725740),(422,9335169515514951745656),(428,9445872500154570481824),(430,436900846203306001),(434,139103590523025),(439,123709689569413),(440,136902083084312),(441,127008694296791),(444,1013430876867518624),(459,4169450606599229415441),(468,508960088569397265),(470,1139533859148005463),(472,10773348934746800029700),(473,4612176966318350286885),(474,4058752127208035393543),(475,534854477731978009061391564837),(476,125908376821908),(488,1013431976446238880),(489,16980492481),(490,50583239294995),(497,9445746394417000456352),(501,12684009492),(507,123615875086315979421130761),(508,382835107532316694),(510,13429734148748914294828),(511,67793163366038864226610669230240669762),(514,140754468642990),(515,68726725288027),(516,5704802357),(521,139103590645934),(523,14899962016),(525,4169432591651232735311),(526,15089733919008555704326),(531,8117526762517664243845),(536,119860794556561),(538,17181909207),(540,144128933447737351),(543,122059683528849),(545,4612172464368527114300),(548,136903761657880),(549,10738671749),(552,4612172453921019101205),(553,4058752127208572772435),(554,57181517537350),(556,1153060608667254977),(557,1761478),(560,1026943868463816800),(570,1751936540138848260),(571,932341890627543176),(573,1787965337157812228),(574,12885983296),(575,1751958533056086060),(576,1823994134176776196),(577,3318039),(578,1842008532686258180),(579,106115556843663),(582,3318025),(583,563012082741321764),(584,436884902009765905),(585,16980418765),(590,3318043),(591,30225580730828576681771014),(592,3219749),(593,3252517),(595,3350821),(600,1819512527466643500),(601,1842030525603495980),(604,37783101295547713162223652),(605,2097367),(607,84122639843412),(609,68723436593188),(611,14698602694),(612,3318085),(613,1843393),(614,508942496181723153),(616,14794766178158820032578),(617,9334561465236040720401),(618,14610298737421724516418),(619,67405289009711401925705864),(622,11275387012),(629,508942496047505425),(632,2271899778577775274351287710793772),(635,981902380337037398),(636,126452830863462),(638,51683154124822),(643,1117012568181407864),(649,1892524),(653,123706870472837),(657,125908847091925),(665,2072801),(670,1012666085185398941849200246788),(671,436884902144081945),(673,15053034108739421585474),(674,544994935452770340),(677,136348636741648),(688,563009333223759925),(721,1139531663681945745),(727,7674566190327542120583),(732,136348435513464),(734,16980336855),(740,1076480171736342663),(770,138553834700996),(772,12953559214),(779,139104060350525),(781,1117007068609519736),(782,46733271146521),(783,118761685901510),(786,15101255887),(787,139104932954332),(790,495453140528439366),(795,1116981226327769152),(797,32040039506532928642973762),(798,123709823844545),(801,141295566651456),(805,14497276039),(806,139103322210492),(807,14496768136),(809,2097247),(811,3173137230899041058820),(812,14430036100),(816,2072825),(817,88520954478656),(819,118761551667348),(821,1157562007659642944),(822,118757994471557),(825,12953550993),(828,4612194982366663901220),(831,17181688001),(833,562985691106377760),(834,136903761657940),(837,17181450428),(838,563017029805252677),(840,92367366234213),(841,562996687028002841),(843,864783495821172761),(844,563009333223923732),(845,14905446628856040955950),(846,68725651431484),(847,563003285440069692),(852,46732801245209),(854,4612122915425703338009),(856,563003285440184340),(858,2040021),(860,7674638263316085088398),(861,2039961),(862,14496768148),(863,563017031214735452),(865,1008889885857849365),(866,136903761657952),(868,495453140528291910),(869,4058752127208035762198),(870,7674638264415596716168),(871,15101255873),(875,2040033),(877,563017031214735420),(878,16980304065),(879,138551351550127),(882,1040450275138142343),(883,1818735),(884,57181517684806),(885,14497276111),(888,7674638256168252833925),(890,16980361409),(895,508960090381459488),(897,136348636840056),(899,16912310332),(901,68725651243067),(904,140750441906352),(906,14899929301),(907,1135043460573413568),(910,55528894136325),(912,3837386691975785865248),(914,486445941273698372),(917,141295566585920),(918,15973802199),(919,563003286044188704),(922,3984965149814424215629),(924,118761216065669),(930,563017030878896181),(932,16711950552),(933,92369245511812),(934,4612194982366663966780),(935,16711876801),(936,37783101295547711215902773),(937,4612194980716792520757),(938,125355600846953),(939,96218006110353),(946,126455112474729),(949,106114147688464),(950,16980287681),(952,2040023),(957,14899478663),(961,436884899660742676),(962,1892559),(964,118760209064084),(965,981901280825409620),(966,129757741752484),(967,16980582622),(970,15839568085),(971,508960090515251217),(973,15101255815),(975,17181581519),(978,129757741613093),(980,14698610903),(983,909407),(987,1116976830227726456),(993,563003285574426644),(995,125908847075476),(996,508960089911697440),(1001,15089914069593136472110),(1002,53332622811168),(1004,2435051291319650533380),(1005,1008926177124515936),(1008,119687567288493311217205314),(1018,9445746397715535364256)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2569911,get4 s2569911 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2569911 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x140c0e3806502ad 0xa741538389071e 0x742b48369073e 0x3a4078857d0132) (w 0x72c01f40998132 0x140c2a6801d0ad2 0x147a01fc09901f2 0x15ca01fc03f026a)) (q (w 0x742b4803f00e6 0xb8c216401d8a9a 0x2661c181e0807f 0x13da074c26b0d19) (w 0x8ea07bc37506fe 0x6641754017802e 0x1d5c30441098c12 0x173a06bc10101ae))) (q (q (w 0x95a089c5df0406 0x4c42b141358142 0x55e1bb82b08263 0x8320afc357074d) (w 0x1d9402741c786a6 0x9343f0835c8397 0x13402e8108839b 0x78600f855483b7)) (q (w 0x7ae293801f0a51 0x7fe1f682010f49 0x83627b801f0f15 0xbe20e3c30d038d) (w 0x9c42ea421f800e 0x8f61d685d0846f 0x127a126c1b90c39 0x172a133c1ab0116)))) (q (q (q (w 0x9c629a86110d26 0x10da148c389082d 0x109c00542af8d8a 0x2e010800a8563) (w 0x53a15ac4850365 0x147216cc5570d76 0x1ad42aa86ad0d76 0x4e42ab82d90ace)) (q (w 0x1b5c2ac801d0ee2 0x1f0c10142d98272 0xdac27e42e38046 0xbce0c7849085d7) (w 0xfbc22183b70cf1 0xc0e01786e485f7 0xc4e1cf831f0689 0x90218fc36f0e71))) (q (q (w 0x56a017c231005e 0x8c2c340098012 0x1a4c2df415b8b0a 0x110c22881aa8653) (w 0xcae1eb81c107de 0x29a197c7490ab1 0xcc422c433780ca 0x18740db868a8683)) (q (w 0x1a142368449003a 0x6dc30e801c868f 0xd1e1a3874e86a3 0xa1a1a9c18502f1) (w 0x7ba1aec76d0dba 0x107c0c282a70ed6 0xa2c28041ef8842 0x2e4336874a86cf))))) (q (q (q (q (w 0x137205cc09d0622 0x1c421b7c00d0ef6 0x35c03f43778332 0x40c30481e500de) (w 0x1fc1c7833680df 0xac403680f10332 0x1be152810300de 0x10040e7875503dd)) (q (w 0xe14053834107da 0x158c23483470aca 0x1bd41e9840b0472 0x35e1a385650342) (w 0x3841f781b70885 0x84c196855b0eaa 0x199c16e80a70402 0x6640bc40e18ac6))) (q (q (w 0xcec2aa82a50862 0x3820f2c0d70ace 0x147407a8311013a 0x14041538797073e) (w 0x158c19d855503ca 0xcc406b856706d2 0x3861c783470aca 0x147403687970a01)) (q (w 0x40c05c80f109ba 0xcec2aa80e10ac6 0x21a0f2c0d70ace 0x121416482c30116) (w 0xdbc28e80c3004e 0x40c05c80ed09ba 0x15440f283950366 0x155c2b1801d0abe)))) (q (q (q (w 0xcec2aa80e10e2a 0xa5205cc0d70ace 0x140421880c380ba 0xd40458485006e) (w 0x40c15280b3015e 0x15441ca81b30592 0x27c28e800d0abe 0xde19d85550662)) (q (w 0xa94218804d0185 0xdc3cb85010206 0x155c05c809f0a3a 0x742b180e10e2a) (w 0x35c2b3833b0aaa 0x8426e40378662 0x116a04fc2fd0c96 0x30e26e80b9845e))) (q (q (w 0x147408a83090cd9 0x9fc159836681af 0x158c04d821100d2 0x40c1c682790532) (w 0x35c04a869907da 0x15540618005003a 0x140204fc037013e 0x48c1458025009a)) (q (w 0x26c26e82110d52 0x35406c8563003a 0x155412c851d0172 0x8740b0838d04f2) (w 0xdc04f84410722 0x27c1ae8566813f 0x2e63b68286813f 0x7435680930a39)))))) (q (q (q (q (q (w 0x159c2ab82e30112 0x24a04fc09f0172 0x27c2aa851d013a 0x2e61c7843e8127) (w 0x1bc03f848706ed 0xd8403281990206 0x2e4053406f8566 0x158c145850100de)) (q (w 0x15540498103054a 0xeaa01bc037013e 0x1564237837b0602 0xe0c2ac406f806e) (w 0x155423787f5006e 0x15640378557003e 0x1be1a38565006e 0x156400f86cf0aad))) (q (q (w 0x1fe1a38565006e 0x155401b830d0ab1 0xa2431e409380fe 0xdc2ac846f0f3e) (w 0x1fc2aa809300de 0xdc2ac81d701de 0x16f41b280a6806f 0x4e04a801280df)) (q (w 0xc5418681e10ac9 0x1574348820e80ff 0x70400e40938ab6 0x6ac07f80ba813f) (w 0x10c40bc40bb8382 0x154423d80390a02 0x19408085ae8073 0xe7c14e80770a02)))) (q (q (q (w 0x15440c280390fc2 0x9c12982630abe 0x1af201cc0350146 0x147203bc0ab0892) (w 0x1de1a380770d2e 0x153c2b381210039 0x29a061c089068e 0x3c206ac6eb070e)) (q (w 0x187a065c0f30196 0x1e3d480a7000e 0xb5a06bc3f5089d 0xcd41ce40d9861e) (w 0x155419880d881c3 0x3662b380c30676 0x1de2b380c300ed 0x155406d87530ab5))) (q (q (w 0x1dc1a3854f0ac6 0x742b380d90186 0x18403684dc80ef 0x74c0b1816d0d72) (w 0x19407285a30c12 0x182c00185c68187 0x78c0ac81a881b3 0x4435440db837e)) (q (w 0x173416c85c481df 0x1ce0398556822b 0x5661a783610011 0x45608a80230ba9) (w 0x9420bcc2ab0311 0x2e4078850700da 0xcf406b418983ce 0x6a601085b881af))))) (q (q (q (q (w 0x164a0e9c2fd0dd5 0x8c10141e18262 0x1d1413783fc8047 0x17420f2c1c1089a) (w 0x1a7a0f7c33b00e6 0x80e09081c10596 0x8f2107c09d0771 0xba429c421186aa)) (q (w 0x2660bc8098843b 0x3ec11cc2d50bd5 0x94610785370b2a 0x94e15681990c35) (w 0x63400480c901d5 0x3e428b80f500da 0x3ae10785370472 0x76e12b81db0561))) (q (q (w 0x10407582ad0391 0x94407a860f03b6 0x14dc11c80f90a2e 0x94c0ac4041841e) (w 0x3e428b82510082 0x10610785370472 0x1592002c0050e05 0x1600285b900a6)) (q (w 0x902075c361051d 0x43414a41c9844e 0x95c10d856483b7 0x84c302808f0462) (w 0x1b24173408f800a 0x86e1b6840d0442 0x93c13a823504f5 0x1410983bf02d6)))) (q (q (q (w 0x159404780eb0a46 0xad2047c565026e 0x3ae0ea800f801e 0x5ae2b2800d0635) (w 0x148c17e81c90699 0x1604780050426 0x104a0e4c363011d 0x72423181818302)) (q (w 0xec05a41c9811e 0x1f1c30b808905e6 0x1654123835f0802 0x11d4244860f0082) (w 0x7542db816b044a 0xda4047814f0bfe 0x8e400285dd0392 0x23c3b6820f0a6e))) (q (q (w 0x153c1a98682800b 0x80416d40418ace 0x95c050801d0ea2 0x158c3aa80f10062) (w 0xe0c01b854f0ab6 0x14cc2b3810506ae 0x1c5a018c2d50aca 0xc42b285570006)) (q (w 0xe426e40f1806e 0x28405a80af0d06 0x81407d8089003a 0x5c0d54039858e) (w 0x1f1c28080930542 0x15442af81c10082 0xe7419a836104c6 0xe7c14e82c7040a))))))) (q (q (q (q (q (q (w 0x9b4001803901f6 0x155c1b480370a9e 0xc42ac8565071a 0x144a020c51d003a) (w 0x864071827f02da 0x1040a084dd00d2 0xd841cf829d0072 0xda41c6826d0aae)) (q (w 0x156428e80fb0aca 0xe601b854f0062 0xc2020c0230409 0xe40784031885e) (w 0xe621780ab05be 0x147400480ff0171 0x12409d40698a02 0xf426e404980ca))) (q (q (w 0x1b7c0b180c30092 0xd8403280e503fa 0x3fc04e850100d2 0xdc15280390a3a) (w 0x3f434140398006 0x153c2b18039031e 0xc42ac8041006e 0xcc17a4031803a)) (q (w 0x155c019c38d05f2 0x1b5c2b240318062 0x101201ec0310073 0xd8c0058465027a) (w 0x158c0188565061e 0x1dc01e85588017 0x2e00580310aca 0x15a018c1b90355)))) (q (q (q (w 0x153c07e8501071a 0xf1c0e58557006e 0x1a01ec00b0aaa 0x35402b40078612) (w 0x159c28083650612 0xe741cf833b054e 0x72c2ab8563007a 0xf60058555078e)) (q (w 0x174026810102f5 0x29c1c5821e8083 0x102024c22f098e 0xd4422b84dd0806) (w 0xa742b383650092 0x1e5c1cf872f0a02 0x155c01e851d01f6 0x2c2aa85630396))) (q (q (w 0xf601b854f078e 0xe2c1c28401014d 0x1dc3c782870c4e 0xf6005803d0aca) (w 0x15641bd830104e5 0x46c0d24041807a 0x158c2a784eb0a02 0x153c2758501056e)) (q (w 0x159c2a7809f0ac6 0x1c28e4049811a 0x156401b80410092 0x7c01c4007807a) (w 0x156400380398aae 0x1e0058555007a 0xf600581690aa9 0x80c13e802d0d61))))) (q (q (q (q (w 0xaec00f8559007a 0xb642b285570046 0xb62a7800b0aaa 0xdc01681810e59) (w 0x1372020c0070aba 0xc040bc831f0606 0xae2024c22d06e6 0x10c4149801b04ee)) (q (w 0x6e10b87390482 0x137401785c90605 0x124116872d0036 0xf402085668037) (w 0x153c00d83090a3a 0xdc01680490ab2 0x8b426380070aba 0x1c2ae8037005a))) (q (q (w 0xb611684c6800f 0xb42498233014d 0x159c01b8696805f 0x6c184851d005e) (w 0x6e0058555005a 0x9e2016c30505e9 0x1402017c3d10136 0x3f401ec51d00ae)) (q (w 0xda417a404181f6 0xa040374049800e 0x1d9426985010c76 0xccc19c85670ac6) (w 0x15442af83a10486 0x6c005855505be 0x147401b854f01f6 0xc042ac83070aca)))) (q (q (q (w 0x6e00380490612 0x158c3e480130039 0x157c00d82850726 0x153c07d800b0aaa) (w 0xc042ac851d006e 0x1e00380490612 0x153c00dc2030039 0x8c00f8559006e)) (q (w 0x2c2aa80070aae 0x159403b82ae8093 0x2c00382870092 0xa9c009803c800f) (w 0xa142af85630f92 0x1c19883a1073a 0x2c2aa838d0082 0x6c0114013803a))) (q (q (w 0x2c2aa80130aae 0x4c01b854e8027 0x159403f832e8027 0x15640058555003e) (w 0xd2c053401b8026 0x4c2ac800706b6 0x156400d85570c4a 0x5e40d240078026)) (q (w 0x155401980388027 0x1d54132401b8016 0x6c2ac80770aca 0x2c0038033050e) (w 0x2e3b68282800f 0x1a00dc4010011 0x10ec12e4033825a 0xe609c8006806f)))))) (q (q (q (q (q (w 0xea01ec33b0d31 0x1a000c0a90002 0x10c00340418292 0x12600285f48087) (w 0x1a02bc3db009d 0x4dc003406982ba 0x38203bc25700df 0x8c06c407f823e)) (q (w 0x24e1bd80f6811b 0x106a04dc2370229 0xf9c02d409f87ae 0x29e080818c80b7) (w 0xf8a054c6ad0045 0xf8427840ab861a 0x3560fa823a8187 0x46200bc1f5002d))) (q (q (w 0xe240f340d980ba 0x38e086810881c3 0x1a015c3af0055 0x67400340e58336) (w 0x3de0cb800681e3 0x1a02cc059000d 0x11c003404b8096 0x4260998006808f)) (q (w 0x1a086c12f000d 0x424304400780a6 0x73208ac1e900a7 0x12dc0e18193067a) (w 0x22c03a847b090a 0x70403f81ab0122 0x1d60a1817501f6 0x1fe04883210161)))) (q (q (q (w 0x45208cc7210345 0x12841d8411b8332 0x17c07886f0823f 0x2f403787b680bf) (w 0x4a205ec0450612 0x6a2096c10d042e 0x4be1b182fd0c96 0x4ce29c80030a4d)) (q (w 0x8200ac0150255 0x1964178413783be 0x1f6a09bc1d3026e 0x1d3209bc13703a6) (w 0x4e62f085e908c2 0x17a2060c6630181 0x3040e0846105f6 0x83c2f0809d008a))) (q (q (w 0x199c09b823d0bda 0x4240aa409d813a 0x74188809c8183 0x6f40d5409d8b82) (w 0x1aec0f885ea826f 0x27209dc0390bc6 0x1aec2f5813b009e 0x4ee0728154813b)) (q (w 0x2209ec30d02bd 0x2ac09e837f06ea 0x18c07881708157 0xe34146413d8066) (w 0x57619285848293 0x13ba04ec09d0ba1 0x22095c12b0946 0xb4a0afc2990522))))) (q (q (q (q (w 0x254354803d03fe 0xe0c146403d8676 0xb61bd802c82c7 0x792085c10b02c5) (w 0x112c12b412b8256 0x73c0be416380de 0xa320b4c4690342 0xd220b5c38d0206)) (q (w 0x5b619a833d088e 0x5342458125023d 0x6bc07780290076 0x25412683f9016a) (w 0x3d4080815309fe 0x444231840b0292 0x52208fc38d05be 0xea0b8c4ff0202))) (q (q (w 0x2d424680ef0052 0x3ec04a83f903a2 0xb7c08883a902e2 0x524080851082e3) (w 0x47c231840b02a6 0x1da08fc38d02e2 0x48c1688201004a 0x195c06681ad057e)) (q (w 0x3bc01480cb01e6 0x2d40a48183006a 0x25c07d83f908c6 0x102416f811f0a6a) (w 0x9423e4097871a 0xb4410080cb019a 0x195c0d682bf0246 0x3cc01a80ef0052)))) (q (q (q (w 0x3d40c183f9016a 0x2541c6814908c6 0x102416f80970a42 0x104c2f0402582c2) (w 0x13340a68173024a 0x3cc08080d10a1a 0x118c07a8183035e 0xe3425d84730292)) (q (w 0x14ac36185e9049a 0x10bc01285e30b12 0x960b082df0222 0xce400c820b0761) (w 0x6a00cc2cf05a2 0x33c2098457082a 0xe3423185bd01a2 0x118c00dc18301e6))) (q (q (w 0x1a4c028838d0292 0x94069807b0536 0xf440af402582c2 0x25e180837b020a) (w 0xcc408281570025 0x9604b80248027 0x142404bc40b02a5 0x5241c6810108c6)) (q (w 0x17042e285cb07b6 0x130a065c0250b0a 0x2440a6843d0256 0x6540ee81750242) (w 0x3360e080fb01b6 0x17e07a805f0361 0x17c0f181850a35 0xadc18082f704ae)))))))) (q (q (q (q (q (q (q (w 0x149c1bd84eb0a12 0x161406585cb005a 0xaa42e7402d804a 0x942c2802d0382) (w 0x1ac05b40258196 0x7ca016c04501fe 0x93429f8195035e 0xb429480fb012a)) (q (w 0x58a016c04f0bae 0xebc08c405f81fe 0xafc1ea80190666 0x3bc0148657035a) (w 0x2541fc80b50f92 0x6e402f852901f6 0x17542eb802d037e 0x102402785d10bb6))) (q (q (w 0x176c10180228033 0x80c300402d8bd2 0xb41ed85e30136 0x6601280190536) (w 0xc5c08b8045017d 0x1a4c2998112805b 0x6400f802d0a52 0xf42904019804a)) (q (w 0x162403e811300be 0x640b3815d02b6 0x4f200cc025085e 0x1bc25f402d8806) (w 0xf602280ff016e 0xe5c1cf85430741 0xf2035c0fd054e 0xe3c373407d8032)))) (q (q (q (w 0x3841338009076a 0x16640ca818b0202 0x26e28485cb0b8a 0x24016826102a9) (w 0x40404d80e1036e 0x172c269850906ca 0xfc374402d8b86 0xfe3ec81b50166)) (q (w 0x6ac0c5808b029a 0x49429f819509d6 0x3ec1d7829f0056 0xec04580b48137) (w 0x1f4c246848100d6 0xac092809b0d36 0x3ec1d78721053e 0x17142cc802d0b96))) (q (q (w 0xed2016c5bf0b8e 0x70406682670832 0x5d406d814d0376 0xee0a180fb0d06) (w 0xec1f7802b00e9 0x5d406d814d0376 0x173c0a180fb0d06 0x170403e8527005a)) (q (w 0x16fc2e285990b8e 0xb601280190b0a 0x1c4106403b8216 0x43c041808100ca) (w 0x3c407b815480d7 0x16408780e100d6 0x7042758509056e 0x149c2e585330b9e))))) (q (q (q (q (w 0x9400c85850076 0x642e281d9005a 0x96003812c8033 0xb619d869d0d61) (w 0x7201dc00d01a9 0x15c2e840198032 0x5441e5406b8bc6 0x10a421582bd01d2)) (q (w 0xb4c35881bd038a 0x19ca016c33b005a 0x5ac00c405380a6 0x6841f5817c80e3) (w 0x224016407588d2 0x5a412b8113025a 0x1ac204804500de 0x13c2ea80190262))) (q (q (w 0x1d4089407d80e2 0x1f42948095005a 0x64098806b0812 0xb6038804f0baa) (w 0x113c21481a7059d 0x7bc35f83ef0972 0x5a40894075809e 0x13c01685d300ea)) (q (w 0x64098807100d6 0x13e07280c0805b 0x1bc27c810d0082 0x2a403d4045808a) (w 0xf6c14d85d5008a 0x64098806b005a 0x7c039402d80e2 0x7400c8071005a)))) (q (q (q (w 0x2bc1fb80b4805b 0xb2421c800e808b 0x6cc02280910116 0x16fc01e852701f2) (w 0x14c2e7850900e2 0x4c42cc85c702d2 0x132c00c802d0b82 0x14aa007c01d0032)) (q (w 0xe40074019813a 0x11c0038256801f 0x18c0788082805b 0xfbc00a403d8202) (w 0x12cc0dd84c3026e 0x6cc06d8187094e 0x560e080fb032a 0xeaa023c03d0361))) (q (q (w 0x1541ac81790126 0xcf437f406388ce 0x1be0de870a80d7 0x3a038c3130741) (w 0x30c18540738e2a 0xe3403940758296 0xce019804080e7 0xe3408080390519)) (q (w 0x118c04b85168083 0x1063b8838d0082 0x10602087710c1d 0xf5c2fa801b0291) (w 0xe34231860f0bfe 0x6e3b880410072 0x1062ff83d70091 0xbf4010864b04ad)))))) (q (q (q (q (q (w 0x184c19d85cd0662 0x7b200dc7710036 0x4c2f54021821a 0x165a009c01b0ee2) (w 0x6e2c285890676 0x4c22086430869 0x6e17f801a8093 0x6c236838d0cfd)) (q (w 0x4ea00dc0130092 0xda4081811502fe 0xa9c02985168093 0x145a03ec60f073e) (w 0x1f407a80f90236 0x4c2ca85eb0092 0x38a00dc01b0a6e 0x40c213805d0096))) (q (q (w 0x12e08181148093 0xc043cd8379005d 0x4c2ca811d0662 0x59400d837d0036) (w 0xbe184801b8036 0x193c3c480430f6d 0x4c2ca801b005e 0x12a009c01b028a)) (q (w 0x1d4c2fa401b809e 0x4c09780050c26 0x11a017c5950c1e 0xa2c1d08517053a) (w 0x4c1c680b5006a 0x183c01785cd012a 0x14dc00d859501f6 0x6c2ca40138bd6)))) (q (q (q (w 0x10e0868128805f 0x4a025c1570011 0x484309407d8552 0x173404a802f00fa) (w 0x2f429b8013052e 0x1a4c30040138ee2 0xe42ff402f8b8a 0x20626585ea80fb)) (q (w 0x2e2ca800b0c25 0x17ac23786370155 0x256153839a8107 0x17ac237811d0155) (w 0x26e1f78724812f 0x26c00b871d01a9 0xb1c303836d013b 0x110404785f50082))) (q (q (w 0xcf419a860f0bba 0x4c03e83c70016 0x2ae0248076811f 0x23c05587970a2d) (w 0x14dc198860f0b2a 0x2bc04580ea811f 0x165404780828167 0x173419d80808107)) (q (w 0x4c2ca800b0106 0x26c01d81888103 0x181c05780f90a2e 0xdb41b58369078e) (w 0xee30780130bba 0xab4026805d03b5 0xe8407c85170312 0xec13182a30a0e))))) (q (q (q (q (w 0x183c0818369078e 0x181c00b809a8077 0xdac1e38041058e 0x183c00985dd06da) (w 0x3e405c8516802f 0x5c131850700d6 0xf1c02082c70076 0x142fa82a50206)) (q (w 0xb941e640178c1e 0x165400b803b875e 0xf1c00580410102 0x14dc00285f500fa) (w 0x2e30780130bba 0x2ac0cc847702b1 0xe7428b80f50a96 0x2c2ca860f012a))) (q (q (w 0x2e2ca80970102 0x173415d80810685 0x2e00985dd0016 0x95c07382b300c1) (w 0x8a40a081010a0e 0x145c0a08135054a 0x7040eb833105e6 0x184c29b86930b9a)) (q (w 0x2c00985dd029e 0xfbc22785ff0c1e 0x1a4c2e680050bea 0x17fc0a786130382) (w 0x2c00985dd0c1e 0x9a431640178a6e 0x181c05780910116 0x183c02080130bba)))) (q (q (q (w 0xcfc00285f5078e 0xda41b584630816 0xf1c00285f50082 0x4c2ee860f01f6) (w 0x92c175834480bb 0x1743ea80fb073a 0x177407d86070b6e 0x135a02ec2c70026)) (q (w 0x4d412b80df009a 0xa3428380a700ca 0xa7428b81010172 0xc74307839f0f2e) (w 0x181c2db8331068a 0xf1c020821b058e 0x4c2ee860f01f6 0x107a026c0fb073a))) (q (q (w 0xfc415182470dce 0x17401d804d04c6 0x183c02080130bba 0xee1e380050bea) (w 0x181c2db86530165 0x10607d80130bba 0x49c02082c90365 0xec220848f08e6)) (q (w 0x181c2db80050bea 0x17741c881d70c1e 0x8a002c0fb0026 0x5c00285cd0d26) (w 0x2c29b80130bba 0x5e1528098800b 0x145a01dc0050bd6 0x5e40168177008e))))))) (q (q (q (q (q (q (w 0xe0c08280ed0192 0x14dc00285eb0c1e 0xec2e680230016 0x10e2002c0130bba) (w 0xd8c2d1400b81f2 0x1602f80048077 0x10635a86610b9d 0x11e35a866b0865)) (q (w 0x22026c6610bbd 0x1ad4002405d855a 0x134011804080c3 0x362020c013000a) (w 0x1dc0cc804900b2 0x13611581588093 0xcec029828b0a15 0x4c03085bf0082))) (q (q (w 0x14e00985d10b0e 0x11a010c02100ed 0x11e02980050152 0xcf41ca822504d1) (w 0x11c0a3858880a7 0x51c1b84047800a 0x170a023c047000a 0x3c40088033091e)) (q (w 0x55417985090fb2 0x28c05280350212 0x1a4c2cc8783010a 0x4602081c100c2) (w 0x942e183d70139 0x70406b836d00ee 0xbc2e380110112 0x4c19482d90882)))) (q (q (q (w 0x14023869300c2 0x3aa019c041066a 0x3ec01981b30592 0x1664008808b0122) (w 0xb64220802f0b8e 0x1a4c03080130652 0xce0028041008e 0x1d4c2e1802500ed)) (q (w 0xbc01980110112 0xca400282d90882 0x11c34980610026 0x842f040118082) (w 0xbc00885c10656 0x184220800505b2 0x149a008c041008e 0x11a010c061020e))) (q (q (w 0x14b2017c0410242 0x110403b80250ea6 0x10401780890676 0x4400980190042) (w 0xc6435e4011808e 0x1401780890022 0x2ea009c1e10023 0x4c13880050632)) (q (w 0x4403080410882 0x4436b80048023 0x16340248510800b 0x4e11b86008023) (w 0x175200cc1c50355 0x1cc2ef402180e6 0xce16283b2805f 0x174201ac0730b0d))))) (q (q (q (q (w 0xcc03a404180e6 0x130c185806f066a 0x11e039859c8067 0x2d2030c19f0849) (w 0x107a014c0af0052 0x2035c3f10e6a 0xea405780b50052 0x12c4241848d029a)) (q (w 0x1cc2e9400181f6 0x1401c802080eb 0x1f603980048043 0x8416f80390025) (w 0xacc02e4013800a 0x1400d803480bb 0x6c001800e8037 0x2342eb4035800a))) (q (q (w 0x49420980748103 0x6bc07d800102e6 0xc1b180fb0062 0x3dc3664001800a) (w 0xa94080803b00ba 0x142c000808900b2 0xf6c002800309a6 0x1404080030bb6)) (q (w 0x4c002807d001e 0x8241dd4001806a 0x1a6c0d384c90492 0x3740e34035875e) (w 0x18c0bc83a30126 0xc34326805508ce 0x3c11e80030422 0x6000800500e6)))) (q (q (q (w 0x1c4135826f0e49 0x146410e82a70516 0x94024821b0bee 0x1dc03480a10e56) (w 0x8c30585bb0b2e 0xbc1e3800f00a2 0xe00080050026 0x40403c806d04ad)) (q (w 0x12040c28519001a 0x5342588255099a 0x6bc018860b0b76 0x3ec05780a30052) (w 0x1e52014c005005e 0x49421085f707da 0xa4018c40f030e 0xb407d83c700a2))) (q (q (w 0xa63088005001e 0x9c24082070961 0x16ec2fb802504ae 0xfc25840278c16) (w 0xd4240853f09d6 0x16ec01383af0056 0x182c07d80050046 0x9e04580910112)) (q (w 0xae0df818b0329 0x1440158031004d 0x184407d8005078e 0xbc00780030052) (w 0xe00280130002 0x3c00180170bd9 0x1072000c0050002 0x6cc16480450016)))))) (q (q (q (q (q (w 0x340f0801101f2 0x17e42d485c500ee 0x401080390152 0x16a400a85fc8007) (w 0x22005c1d700b6 0x2a004c785054a 0x401080030072 0xfbc39080328007)) (q (w 0x1e3403a83d9075e 0x22c19e812307da 0x4dc03784c30616 0x534002800f008e) (w 0x16c0ca80db02ea 0x70407d86930286 0xc000801b03ae 0x4619181b28017))) (q (q (w 0x312009c33d05c1 0xb0421d8327044a 0x96c030401b86d6 0x12d40c880130036) (w 0x12cc258847f093a 0xe640b681aa8043 0x9e002813707b6 0x1fc05880870fb1)) (q (w 0x3e422983cf05ca 0x141ed840f076a 0x11ec00680768053 0x31c0148225001b) (w 0x86c26884d50936 0x141ed840f076a 0x89400684988053 0xed4014836b0036)))) (q (q (q (w 0x3e40108027081e 0x441ed821b026e 0xa8c20f400d800a 0x84207800d07ea) (w 0x1409b83db0436 0xc005801101f2 0x3600080190002 0x107429e822308a9)) (q (w 0x24400283db0366 0x14c17640118116 0x9a200cc2eb072a 0xed4365841d07fe) (w 0xbac045809107b6 0x6e0028011015a 0x8412d81c5089d 0x64037801b081e))) (q (q (w 0x4407c80ad05d6 0x86c000800d0122 0x14001800b07b6 0x7dc0fd83cc801b) (w 0xc00283db001a 0xdb40b7839e801b 0x9a422a853c8023 0x24419e83350026)) (q (w 0x782008c0110116 0x13c0f4400d801a 0x16c38381b70206 0x360008441001a) (w 0x5400883d90199 0x140eb805b01f6 0x7e40fd842c8023 0x4dc037843d0022))))) (q (q (q (q (w 0x65406d8175029a 0x70407d814300b6 0xc005800d03ae 0x4fc02540038002) (w 0x4141ab830d038e 0x3601c85e28017 0x34008c017001d 0x302006c003000a)) (q (w 0xfbc2a2812300ce 0x85405080250bc2 0x3c2208077000e 0x140078017000a) (w 0xc000800d03c2 0x4e0448120801b 0x2e002800f0016 0x4d4080806503f9))) (q (q (w 0x174004803d02b2 0xbbc02c82290282 0x178c239850d001e 0x75c220842f0016) (w 0x260e0800509d6 0x8fc3e3804d04ad 0x1582005c213004a 0x27c1f786db006e)) (q (w 0x17400585e10272 0x168428682a500b2 0x3c0908089002e 0x16c220800900ae) (w 0x70400284eb03ae 0x17a400880048013 0x4001800d0012 0x400880408003)))) (q (q (q (w 0x14a2000c0050006 0xe000800500e6 0x260e0801305f5 0xb340bc802d0489) (w 0x14d4004852d0426 0x4cc16f81eb061a 0x140018001003e 0x2426585208013)) (q (w 0x4002803900f6 0xe6a004c0010a56 0xcf4151806b0f5e 0xeec203812701aa) (w 0x14c41d783ef04be 0x284021400b8002 0x14b41098077000e 0x1ec10d84410016))) (q (w 0xe429780570a4e 0xc29a8009000a 0x8c09940078002 0x140008003000e) (w 0x1d00be 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h20 h28 h44 h58 h59 h64 h75 h78 h79 h81 h91 h92 h100 h116 h120 h127 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u95 := (R u127 (R u91 (R u79 Z1598 79) 91) 127)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u121 (R u91 Z3038 91) 121) 127)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R (R (R (R u91 (R Z1390 u75 75) 91) u92 92) u95 95) u123 123)
  have u83 := (R (R (R (R u91 (R Z1392 u75 75) 91) u92 92) u95 95) u123 123)
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u19 := (R u83 Z936 83)
  have u25 := (R u89 Z1235 89)
  have u90 := (R u121 (R u91 (R u89 Z1265 89) 91) 121)
  have u93 := (R u121 (R u91 (R u89 Z1274 89) 91) 121)
  have u73 := (R u121 (R u91 (R u89 Z1277 89) 91) 121)
  have good : Claims4 f s2569911 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1712,Z2796,Z4152⟩,⟨Z404,Z1958,Z3325,Z404⟩,⟨(R u79 (R u78 Z805 78) 79),(R u100 Z2254 100),(R Z3900 u20 20),(R u79 (R u78 Z805 78) 79)⟩,⟨(R u85 (R u83 Z1168 83) 85),(R u79 Z2417 79),(R Z4048 u90 90),(R u85 (R u83 Z1168 83) 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1782,(R (R Z2881 u64 64) u184 184),(R u65 Z70 65)⟩,⟨(R u78 Z503 78),Z2020,Z3489,(R u78 Z503 78)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z2284 37),Z3925,(R u21 (R u1 Z849 1) 21)⟩,⟨Z1225,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4085,Z1225⟩⟩,⟨⟨(R u100 Z174 100),(R (R u100 Z1868 100) u116 116),Z3158,(R u100 Z174 100)⟩,⟨(R Z617 u92 92),(R u57 Z2076 57),Z3613,(R Z617 u92 92)⟩,⟨(R u91 (R u83 Z982 83) 91),(R Z2351 u14 14),Z3995,(R u91 (R u83 Z982 83) 91)⟩,⟨Z1513,(R (R (R Z2589 u113 113) u116 116) u122 122),Z4115,Z1513⟩⟩,⟨⟨Z286,(R u101 (R Z1904 u69 69) 101),(R u127 (R (R Z3261 u95 95) u125 125) 127),Z286⟩,⟨(R u78 Z720 78),Z2181,Z3742,(R u78 Z720 78)⟩,⟨(R u21 Z1085 21),(R u78 Z2373 78),(R Z4029 u20 20),(R u21 Z1085 21)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),(R u37 (R u21 Z2710 21) 37),Z4133,(R (R (R Z1631 u28 28) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1734 u36 36),(R Z2803 u120 120),Z4157⟩,⟨Z459,(R u37 Z1969 37),Z3351,Z459⟩,⟨(R u79 Z809 79),(R u100 Z2258 100),Z3907,(R u79 Z809 79)⟩,⟨Z1192,(R u127 (R u79 Z2424 79) 127),Z4070,Z1192⟩⟩,⟨⟨(R u1 Z90 1),(R u100 Z1797 100),(R u57 Z2924 57),(R u1 Z90 1)⟩,⟨(R (R Z538 u15 15) u27 27),(R Z2033 u36 36),Z3517,(R (R Z538 u15 15) u27 27)⟩,⟨(R Z904 u20 20),(R u101 Z2304 101),Z3930,(R Z904 u20 20)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),Z2485,Z4089,(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z178,(R u37 Z1875 37),(R (R (R Z3179 u58 58) u64 64) u190 190),Z178⟩,⟨(R u79 (R u78 Z648 78) 79),Z2126,Z3639,(R u79 (R u78 Z648 78) 79)⟩,⟨(R (R Z1041 u92 92) u116 116),Z2358,Z4011,(R (R Z1041 u92 92) u116 116)⟩,⟨(R Z1525 u14 14),(R (R Z2615 u59 59) u179 179),Z4119,(R Z1525 u14 14)⟩⟩,⟨⟨(R u78 Z291 78),(R u37 Z1908 37),(R u127 Z3294 127),(R u78 Z291 78)⟩,⟨(R u79 Z765 79),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3756,(R u79 Z765 79)⟩,⟨(R u85 Z1108 85),Z2382,(R Z4035 u90 90),(R u85 Z1108 85)⟩,⟨(R (R Z1653 u92 92) u95 95),(R u101 (R u85 Z2736 85) 101),(R Z4137 u120 120),(R (R Z1653 u92 92) u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u100 Z1751 100),(R u127 Z2849 127),(R Z4163 u120 120)⟩,⟨Z473,(R u101 Z1986 101),Z3424,Z473⟩,⟨(R u79 Z813 79),(R u100 Z2264 100),Z3911,(R u79 Z813 79)⟩,⟨(R Z1203 u20 20),Z2435,Z4074,(R Z1203 u20 20)⟩⟩,⟨⟨(R u83 (R u65 Z126 65) 83),(R u100 Z1801 100),(R (R (R Z3099 u116 116) u122 122) u123 123),(R u83 (R u65 Z126 65) 83)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u100 Z2048 100),Z3524,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R (R Z930 u81 81) u90 90),Z2329,Z3934,(R (R Z930 u81 81) u90 90)⟩,⟨(R u21 Z1449 21),Z2511,Z4094,(R u21 Z1449 21)⟩⟩,⟨⟨(R u100 Z182 100),(R u101 Z1890 101),(R (R Z3205 u122 122) u125 125),(R u100 Z182 100)⟩,⟨(R u78 Z701 78),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3661,(R u78 Z701 78)⟩,⟨(R u85 Z1064 85),(R u78 Z2365 78),(R Z4020 u20 20),(R u85 Z1064 85)⟩,⟨(R u78 Z1546 78),(R (R (R Z2620 u19 19) u59 59) u179 179),Z4124,(R u78 Z1546 78)⟩⟩,⟨⟨(R u79 Z335 79),(R u101 Z1932 101),Z3309,(R u79 Z335 79)⟩,⟨(R (R u79 (R Z775 u75 75) 79) u95 95),(R (R Z2217 u105 105) u123 123),Z3816,(R (R u79 (R Z775 u75 75) 79) u95 95)⟩,⟨Z1128,(R (R Z2408 u15 15) u63 63),(R Z4040 u90 90),Z1128⟩,⟨(R (R Z1657 u92 92) u95 95),Z2765,Z4143,(R (R Z1657 u92 92) u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1756,Z2863,(R u1 Z45 1)⟩,⟨(R Z480 u14 14),(R u101 Z2000 101),Z3445,(R Z480 u14 14)⟩,⟨(R u78 Z817 78),(R u100 Z2269 100),Z3916,(R u78 Z817 78)⟩,⟨Z1216,Z2450,Z4081,Z1216⟩⟩,⟨⟨Z152,(R u100 Z1859 100),(R (R (R Z3104 u92 92) u116 116) u122 122),Z152⟩,⟨(R Z613 u75 75),(R Z2061 u120 120),Z3598,(R Z613 u75 75)⟩,⟨(R u91 (R u83 Z971 83) 91),Z2340,Z3938,(R u91 (R u83 Z971 83) 91)⟩,⟨Z1501,(R (R Z2562 u58 58) u178 178),Z4098,Z1501⟩⟩,⟨⟨(R u100 Z186 100),(R u101 Z1895 101),(R Z3210 u122 122),(R u100 Z186 100)⟩,⟨(R u78 Z706 78),(R (R Z2167 u105 105) u122 122),Z3668,(R u78 Z706 78)⟩,⟨(R u21 Z1077 21),Z2369,(R Z4025 u20 20),(R u21 Z1077 21)⟩,⟨Z1609,Z2649,Z4128,Z1609⟩⟩,⟨⟨Z400,(R u101 Z1937 101),Z3319,Z400⟩,⟨Z795,(R (R (R Z2222 u75 75) u105 105) u123 123),Z3868,Z795⟩,⟨(R u21 Z1144 21),Z2413,(R Z4044 u90 90),(R u21 Z1144 21)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z2770,Z4148,(R u37 (R u1 Z1677 1) 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1729,Z2797,(R Z4154 u120 120)⟩,⟨Z405,(R u37 Z1959 37),Z3326,Z405⟩,⟨(R u79 (R u78 Z806 78) 79),Z2255,(R Z3901 u90 90),(R u79 (R u78 Z806 78) 79)⟩,⟨(R u85 Z1171 85),(R u127 (R u79 Z2418 79) 127),Z4066,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1785,(R (R Z2884 u64 64) u184 184),(R u65 Z71 65)⟩,⟨Z516,Z2025,Z3491,Z516⟩,⟨Z883,(R u37 Z2287 37),Z3926,Z883⟩,⟨(R Z1230 u120 120),Z2482,Z4086,(R Z1230 u120 120)⟩⟩,⟨⟨Z175,(R (R u100 Z1869 100) u116 116),Z3166,Z175⟩,⟨Z618,(R u57 Z2080 57),Z3632,Z618⟩,⟨(R u83 (R Z985 u81 81) 83),(R Z2353 u14 14),Z4001,(R u83 (R Z985 u81 81) 83)⟩,⟨Z1515,(R (R Z2590 u113 113) u116 116),Z4116,Z1515⟩⟩,⟨⟨(R u78 Z287 78),Z1905,(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127),(R u78 Z287 78)⟩,⟨(R u78 Z722 78),Z2185,Z3746,(R u78 Z722 78)⟩,⟨(R u85 Z1104 85),(R u78 Z2374 78),(R (R Z4030 u20 20) u120 120),(R u85 Z1104 85)⟩,⟨(R (R (R Z1632 u28 28) u64 64) u160 160),(R u37 (R u21 Z2716 21) 37),Z4134,(R (R (R Z1632 u28 28) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R Z1735 u36 36),Z2806,Z4158⟩,⟨Z462,(R u37 Z1970 37),Z3352,Z462⟩,⟨(R u79 Z810 79),Z2259,Z3908,(R u79 Z810 79)⟩,⟨Z1197,(R u127 Z2425 127),Z4071,Z1197⟩⟩,⟨⟨(R u1 Z92 1),(R u100 Z1798 100),(R u57 Z2926 57),(R u1 Z92 1)⟩,⟨Z565,(R u100 Z2042 100),Z3519,Z565⟩,⟨(R Z906 u20 20),(R u101 Z2311 101),Z3931,(R Z906 u20 20)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),Z2486,Z4090,(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z179,(R u37 Z1879 37),(R (R (R Z3180 u58 58) u64 64) u190 190),Z179⟩,⟨(R u78 Z698 78),Z2135,Z3641,(R u78 Z698 78)⟩,⟨(R u21 Z1046 21),(R u78 Z2359 78),Z4013,(R u21 Z1046 21)⟩,⟨(R u78 Z1540 78),(R (R (R Z2616 u19 19) u59 59) u179 179),(R Z4120 u120 120),(R u78 Z1540 78)⟩⟩,⟨⟨(R u78 Z293 78),(R u37 Z1910 37),(R u127 Z3296 127),(R u78 Z293 78)⟩,⟨(R (R u79 (R Z771 u75 75) 79) u95 95),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3757,(R (R u79 (R Z771 u75 75) 79) u95 95)⟩,⟨(R u85 Z1109 85),Z2383,(R Z4036 u90 90),(R u85 Z1109 85)⟩,⟨(R (R Z1654 u92 92) u95 95),(R u101 (R u85 Z2742 85) 101),Z4138,(R (R Z1654 u92 92) u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u100 Z1752 100),(R u127 Z2850 127),Z4165⟩,⟨Z474,(R u101 Z1987 101),Z3427,Z474⟩,⟨(R u78 Z814 78),Z2265,Z3913,(R u78 Z814 78)⟩,⟨(R Z1205 u20 20),Z2437,(R Z4075 u120 120),(R Z1205 u20 20)⟩⟩,⟨⟨(R u83 (R u65 Z130 65) 83),Z1808,(R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123),(R u83 (R u65 Z130 65) 83)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u100 Z2050 100),Z3525,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u91 (R u83 Z967 83) 91),Z2330,Z3935,(R u91 (R u83 Z967 83) 91)⟩,⟨(R u21 Z1456 21),Z2548,(R Z4095 u120 120),(R u21 Z1456 21)⟩⟩,⟨⟨(R u100 Z183 100),(R u101 Z1891 101),(R (R Z3206 u122 122) u125 125),(R u100 Z183 100)⟩,⟨(R u78 Z702 78),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3663,(R u78 Z702 78)⟩,⟨(R u85 Z1068 85),Z2366,(R Z4021 u20 20),(R u85 Z1068 85)⟩,⟨(R (R Z1548 u90 90) u93 93),(R u83 Z2639 83),Z4125,(R (R Z1548 u90 90) u93 93)⟩⟩,⟨⟨(R Z349 u69 69),(R u101 Z1933 101),(R Z3316 u120 120),(R Z349 u69 69)⟩,⟨(R (R u79 (R Z776 u75 75) 79) u95 95),(R (R Z2218 u75 75) u105 105),Z3823,(R (R u79 (R Z776 u75 75) 79) u95 95)⟩,⟨Z1129,Z2409,(R Z4041 u90 90),Z1129⟩,⟨Z1659,Z2766,(R Z4144 u120 120),Z1659⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1758,Z2869,(R u65 Z64 65)⟩,⟨(R u78 Z496 78),Z2009,Z3446,(R u78 Z496 78)⟩,⟨(R u78 Z818 78),Z2272,Z3920,(R u78 Z818 78)⟩,⟨Z1219,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4082,Z1219⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R (R u100 Z1865 100) u116 116),(R u57 Z3111 57),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z614 u75 75) u92 92),(R u57 Z2067 57),Z3602,(R (R Z614 u75 75) u92 92)⟩,⟨(R u83 Z972 83),Z2341,(R Z3981 u20 20),(R u83 Z972 83)⟩,⟨Z1504,(R (R Z2563 u58 58) u178 178),Z4099,Z1504⟩⟩,⟨⟨(R u100 Z187 100),(R u101 Z1896 101),(R u127 Z3245 127),(R u100 Z187 100)⟩,⟨(R u78 Z708 78),(R (R Z2168 u105 105) u122 122),Z3670,(R u78 Z708 78)⟩,⟨(R u21 Z1078 21),(R u78 Z2370 78),(R Z4026 u20 20),(R u21 Z1078 21)⟩,⟨Z1620,Z2652,(R Z4129 u120 120),Z1620⟩⟩,⟨⟨Z401,(R u101 Z1939 101),Z3321,Z401⟩,⟨Z796,Z2250,Z3871,Z796⟩,⟨(R u85 Z1158 85),(R u127 Z2414 127),(R Z4045 u90 90),(R u85 Z1158 85)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z2771,Z4149,(R u37 (R u1 Z1678 1) 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1731,Z2799,(R Z4155 u120 120)⟩,⟨(R u1 Z408 1),(R u37 Z1960 37),Z3327,(R u1 Z408 1)⟩,⟨(R u79 (R u78 Z807 78) 79),Z2256,Z3903,(R u79 (R u78 Z807 78) 79)⟩,⟨Z1182,(R u127 Z2420 127),Z4068,Z1182⟩⟩,⟨⟨Z87,(R Z1788 u36 36),(R (R Z2885 u64 64) u184 184),Z87⟩,⟨Z521,Z2026,Z3495,Z521⟩,⟨Z901,(R u37 Z2290 37),Z3927,Z901⟩,⟨(R Z1232 u120 120),Z2483,Z4087,(R Z1232 u120 120)⟩⟩,⟨⟨(R u100 Z176 100),(R (R u100 Z1870 100) u116 116),Z3168,(R u100 Z176 100)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z2086,Z3635,(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨(R u83 Z1016 83),(R Z2354 u14 14),Z4006,(R u83 Z1016 83)⟩,⟨Z1518,(R (R (R Z2591 u113 113) u116 116) u122 122),Z4117,Z1518⟩⟩,⟨⟨(R u78 Z288 78),(R u37 Z1906 37),(R u127 Z3291 127),(R u78 Z288 78)⟩,⟨(R u78 Z723 78),Z2188,Z3749,(R u78 Z723 78)⟩,⟨(R u85 Z1106 85),(R u78 Z2375 78),(R Z4031 u20 20),(R u85 Z1106 85)⟩,⟨Z1647,(R u37 (R u21 Z2719 21) 37),Z4135,Z1647⟩⟩⟩,⟨⟨⟨Z35,(R u100 Z1749 100),Z2812,Z4159⟩,⟨Z463,(R u37 Z1972 37),Z3357,Z463⟩,⟨(R u79 Z811 79),(R u100 Z2260 100),Z3909,(R u79 Z811 79)⟩,⟨Z1198,(R u127 (R u79 Z2427 79) 127),Z4072,Z1198⟩⟩,⟨⟨(R u1 Z103 1),(R u100 Z1799 100),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u185 185),(R u1 Z103 1)⟩,⟨Z566,(R u100 Z2044 100),Z3521,Z566⟩,⟨Z922,(R u101 Z2317 101),Z3932,Z922⟩,⟨(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),Z2487,Z4092,(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u100 Z180 100),(R u37 (R Z1888 u5 5) 37),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u100 Z180 100)⟩,⟨(R u78 Z699 78),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3645,(R u78 Z699 78)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2361,(R (R Z4017 u20 20) u90 90),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1541,(R (R (R Z2618 u19 19) u59 59) u179 179),Z4121,Z1541⟩⟩,⟨⟨(R u79 Z331 79),(R u37 Z1911 37),(R u127 Z3297 127),(R u79 Z331 79)⟩,⟨(R (R u79 (R Z773 u75 75) 79) u95 95),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3765,(R (R u79 (R Z773 u75 75) 79) u95 95)⟩,⟨(R u85 Z1111 85),Z2387,(R Z4037 u90 90),(R u85 Z1111 85)⟩,⟨(R (R Z1655 u92 92) u95 95),Z2753,Z4139,(R (R Z1655 u92 92) u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u100 Z1753 100),(R u127 Z2852 127),(R u1 Z43 1)⟩,⟨Z475,(R u101 Z1988 101),Z3428,Z475⟩,⟨(R u78 Z815 78),(R u100 Z2266 100),(R Z3914 u120 120),(R u78 Z815 78)⟩,⟨Z1213,Z2439,Z4076,Z1213⟩⟩,⟨⟨Z141,Z1817,(R (R (R Z3101 u92 92) u122 122) u123 123),Z141⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z2052,Z3545,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R u83 Z969 83),Z2332,(R Z3936 u120 120),(R u83 Z969 83)⟩,⟨(R u21 Z1462 21),Z2551,(R Z4096 u120 120),(R u21 Z1462 21)⟩⟩,⟨⟨Z184,(R u101 Z1892 101),(R (R Z3207 u122 122) u125 125),Z184⟩,⟨(R u78 Z704 78),(R (R Z2164 u105 105) u122 122),Z3665,(R u78 Z704 78)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u93 93),Z2367,(R Z4023 u20 20),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u93 93)⟩,⟨(R (R (R Z1579 u15 15) u27 27) u63 63),(R (R (R Z2641 u113 113) u116 116) u123 123),Z4126,(R (R (R Z1579 u15 15) u27 27) u63 63)⟩⟩,⟨⟨Z353,(R u101 Z1934 101),Z3317,Z353⟩,⟨Z777,(R (R (R Z2219 u75 75) u105 105) u123 123),Z3854,Z777⟩,⟨(R u21 Z1131 21),(R u127 Z2411 127),(R Z4042 u90 90),(R u21 Z1131 21)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z2767,Z4145,(R u37 (R u1 Z1666 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1763,Z2875,(R u65 Z65 65)⟩,⟨(R u78 Z498 78),Z2011,Z3447,(R u78 Z498 78)⟩,⟨(R u78 Z819 78),Z2276,(R Z3922 u20 20),(R u78 Z819 78)⟩,⟨Z1220,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4083,Z1220⟩⟩,⟨⟨Z172,(R u100 Z1866 100),(R u57 Z3112 57),Z172⟩,⟨(R (R Z615 u75 75) u92 92),(R u57 Z2070 57),Z3610,(R (R Z615 u75 75) u92 92)⟩,⟨(R u91 (R u83 Z979 83) 91),Z2343,(R Z3983 u90 90),(R u91 (R u83 Z979 83) 91)⟩,⟨Z1507,(R (R Z2565 u58 58) u178 178),Z4100,Z1507⟩⟩,⟨⟨(R u78 Z284 78),(R u101 Z1898 101),(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127),(R u78 Z284 78)⟩,⟨(R u78 Z709 78),(R Z2169 u122 122),Z3694,(R u78 Z709 78)⟩,⟨(R u21 Z1080 21),(R u78 Z2371 78),(R Z4027 u20 20),(R u21 Z1080 21)⟩,⟨(R (R (R Z1629 u28 28) u64 64) u160 160),Z2658,Z4130,(R (R (R Z1629 u28 28) u64 64) u160 160)⟩⟩,⟨⟨Z402,(R u101 Z1941 101),Z3322,Z402⟩,⟨Z797,(R u100 Z2251 100),Z3872,Z797⟩,⟨(R u85 Z1159 85),(R u79 Z2415 79),(R (R Z4046 u90 90) u120 120),(R u85 Z1159 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z2776,(R Z4150 u120 120),(R u101 (R u65 Z1692 65) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1732,(R Z2802 u120 120),Z4156⟩,⟨(R (R Z429 u25 25) u137 137),(R u37 Z1961 37),Z3328,(R (R Z429 u25 25) u137 137)⟩,⟨(R u79 Z808 79),(R u100 Z2257 100),Z3905,(R u79 Z808 79)⟩,⟨Z1191,(R u79 Z2421 79),Z4069,Z1191⟩⟩,⟨⟨Z88,(R u100 Z1796 100),(R u57 Z2923 57),Z88⟩,⟨(R (R Z533 u15 15) u27 27),Z2031,Z3496,(R (R Z533 u15 15) u27 27)⟩,⟨Z903,(R Z2299 u173 173),Z3929,Z903⟩,⟨Z1305,Z2484,Z4088,Z1305⟩⟩,⟨⟨(R u100 Z177 100),(R u37 Z1873 37),Z3178,(R u100 Z177 100)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z2117,Z3637,(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨(R u83 Z1021 83),Z2356,(R Z4009 u120 120),(R u83 Z1021 83)⟩,⟨(R Z1521 u14 14),Z2594,Z4118,(R Z1521 u14 14)⟩⟩,⟨⟨(R u78 Z290 78),(R u37 Z1907 37),(R u127 Z3293 127),(R u78 Z290 78)⟩,⟨(R u79 Z754 79),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3752,(R u79 Z754 79)⟩,⟨(R u85 Z1107 85),Z2376,(R Z4032 u20 20),(R u85 Z1107 85)⟩,⟨Z1652,(R u37 (R u21 Z2720 21) 37),Z4136,Z1652⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u100 Z1750 100),Z2813,(R Z4162 u120 120)⟩,⟨Z469,(R u101 Z1985 101),Z3412,Z469⟩,⟨(R u79 Z812 79),(R u100 Z2263 100),Z3910,(R u79 Z812 79)⟩,⟨Z1202,(R u127 (R u79 Z2428 79) 127),Z4073,Z1202⟩⟩,⟨⟨(R u83 (R u65 Z117 65) 83),(R u100 Z1800 100),Z3052,(R u83 (R u65 Z117 65) 83)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z2046,Z3522,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z925,(R (R Z2325 u105 105) u125 125),Z3933,Z925⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u57 Z2490 57),Z4093,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z181,(R u101 Z1889 101),(R (R (R Z3184 u58 58) u64 64) u190 190),Z181⟩,⟨(R u78 Z700 78),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3651,(R u78 Z700 78)⟩,⟨(R u85 Z1060 85),(R u78 Z2362 78),(R Z4019 u20 20),(R u85 Z1060 85)⟩,⟨(R u78 Z1542 78),(R (R (R Z2619 u19 19) u59 59) u179 179),Z4122,(R u78 Z1542 78)⟩⟩,⟨⟨(R u79 Z334 79),(R u37 Z1913 37),(R u127 Z3300 127),(R u79 Z334 79)⟩,⟨(R (R u79 Z774 79) u95 95),Z2201,Z3813,(R (R u79 Z774 79) u95 95)⟩,⟨(R u85 Z1112 85),(R (R Z2406 u15 15) u63 63),(R Z4039 u90 90),(R u85 Z1112 85)⟩,⟨(R Z1656 u95 95),Z2764,Z4141,(R Z1656 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u100 Z1754 100),(R Z2855 u120 120),(R u1 Z44 1)⟩,⟨Z479,(R u101 Z1998 101),Z3430,Z479⟩,⟨(R u78 Z816 78),(R u100 Z2267 100),Z3915,(R u78 Z816 78)⟩,⟨Z1214,Z2444,Z4077,Z1214⟩⟩,⟨⟨Z146,(R u100 Z1857 100),(R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123),Z146⟩,⟨(R (R Z612 u75 75) u92 92),(R u100 Z2055 100),Z3546,(R (R Z612 u75 75) u92 92)⟩,⟨(R u91 (R u83 Z970 83) 91),Z2335,Z3937,(R u91 (R u83 Z970 83) 91)⟩,⟨Z1500,Z2560,Z4097,Z1500⟩⟩,⟨⟨(R u100 Z185 100),(R u101 Z1894 101),(R (R Z3209 u122 122) u125 125),(R u100 Z185 100)⟩,⟨(R u78 Z705 78),(R (R Z2166 u105 105) u122 122),Z3666,(R u78 Z705 78)⟩,⟨Z1076,(R u78 Z2368 78),(R Z4024 u20 20),Z1076⟩,⟨Z1606,Z2648,Z4127,Z1606⟩⟩,⟨⟨Z372,(R u101 Z1935 101),Z3318,Z372⟩,⟨Z794,(R (R Z2221 u75 75) u123 123),Z3866,Z794⟩,⟨(R u21 Z1133 21),(R u79 Z2412 79),(R Z4043 u90 90),(R u21 Z1133 21)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z2768,Z4146,(R u37 (R u1 Z1672 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1765,(R (R Z2880 u64 64) u184 184),(R u65 Z67 65)⟩,⟨Z500,Z2019,Z3488,Z500⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z2278 37),(R Z3923 u90 90),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1222,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4084,Z1222⟩⟩,⟨⟨Z173,(R (R u100 Z1867 100) u116 116),(R Z3129 u63 63),Z173⟩,⟨(R (R Z616 u75 75) u92 92),(R u57 Z2074 57),Z3612,(R (R Z616 u75 75) u92 92)⟩,⟨(R u91 (R u83 Z980 83) 91),Z2346,Z3987,(R u91 (R u83 Z980 83) 91)⟩,⟨Z1511,(R (R (R Z2588 u113 113) u116 116) u122 122),Z4114,Z1511⟩⟩,⟨⟨Z285,(R u101 Z1901 101),(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127),Z285⟩,⟨(R u78 Z719 78),Z2170,Z3703,(R u78 Z719 78)⟩,⟨(R u21 Z1081 21),Z2372,(R Z4028 u20 20),(R u21 Z1081 21)⟩,⟨(R (R Z1630 u64 64) u160 160),Z2700,Z4131,(R (R Z1630 u64 64) u160 160)⟩⟩,⟨⟨Z403,Z1957,Z3323,Z403⟩,⟨(R u79 (R u78 Z804 78) 79),Z2252,Z3895,(R u79 (R u78 Z804 78) 79)⟩,⟨(R u85 (R u83 Z1167 83) 85),(R u127 Z2416 127),(R Z4047 u90 90),(R u85 (R u83 Z1167 83) 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z2778,Z4151,(R u101 (R u65 Z1698 65) 101)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
