import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2743052 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178845) (lf 57349) (lf 57349)) (lf 26940786647049) (lf 11953940561512599404548) (lf 62129856897071)) (node (node (lf 684626317392527492) (lf 16644177936) (lf 684626317392527492) (lf 684626317392527492)) (lf 8781505959783715618958) (lf 5302181903) (lf 16712130775)) (node (node (lf 12147957909) (lf 876611) (lf 12147957909) (lf 12147957909)) (lf 417831) (lf 1794139) (lf 141304224751857)) (node (lf 10805813393) (lf 139101174472877) (lf 61029808136231) (lf 3260715))) (node (node (node (lf 4630585349) (lf 3457381) (lf 4630585349) (lf 4630585349)) (lf 483373) (lf 127007486173319) (lf 140203773452463)) (node (node (lf 112711552966797) (lf 16644243480) (lf 112711552966797) (lf 112711552966797)) (lf 91880723694654925561987088) (lf 7583965263) (lf 17114833147)) (node (node (lf 12416393365) (lf 126459138850916) (lf 12416393365) (lf 12416393365)) (lf 1116994424494424216) (lf 16980353243) (lf 3252619)) (node (lf 1368227) (lf 8523341871) (lf 128108608659625) (lf 3408183))) (node (node (node (lf 73735) (lf 3342703) (lf 73735) (lf 73735)) (lf 7315234853) (lf 1695949) (lf 141303419363565)) (node (node (lf 7674638247921714299016) (lf 14362001443) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132504104607913) (lf 1728595) (lf 141304224653533)) (node (node (lf 14698373275) (lf 139654889193596) (lf 14698373275) (lf 14698373275)) (lf 16845856923) (lf 140202699579599) (lf 3178773)) (node (lf 95119098552453) (lf 175926223011888) (lf 1007723) (lf 3506497))) (node (node (node (lf 1140924421) (lf 3416479) (lf 1140924421) (lf 1140924421)) (lf 7449485359) (lf 7315628109) (lf 811059)) (node (node (lf 29138736029701) (lf 131953475846196) (lf 29138736029701) (lf 29138736029701)) (lf 11363464594523139899412) (lf 14832672917) (lf 140204578824415)) (node (lf 8117414155484147122316) (lf 68723570810925) (lf 8634112179769926238370) (lf 3522845)) (node (lf 2751782919) (lf 9445602264933595545760) (lf 110016824868412175078228012) (lf 3162443)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (lf 1333091880732491784) (lf 1026932878448541828) (lf 69826438291503)) (node (node (lf 756688309946753156) (lf 92369177608216) (lf 756688309946753156) (lf 756688309946753156)) (lf 62125695688745) (lf 14966989007) (lf 17249018103)) (node (node (lf 12147925125) (lf 125358687682646) (lf 12147925125) (lf 12147925125)) (lf 106115288703129) (lf 14967087323) (lf 141303956250817)) (node (lf 12953329809) (lf 139100905971869) (lf 1612349146650951718) (lf 3506479))) (node (node (node (lf 4630814725) (lf 3424615) (lf 4630814725) (lf 4630814725)) (lf 1532077) (lf 1035941177349128326) (lf 9372026984762365821102)) (node (node (lf 11745239183) (lf 98966515908636) (lf 11745239183) (lf 11745239183)) (lf 97318524493969) (lf 62128917192781) (lf 17114816699)) (node (node (lf 828750302635262088) (lf 15435915366) (lf 828750302635262088) (lf 828750302635262088)) (lf 4094124083) (lf 16980353229) (lf 3326211)) (node (lf 29140078370853) (lf 12953575599) (lf 136905372803301) (lf 3522871))) (node (node (node (lf 9597689991) (lf 3457393) (lf 9597689991) (lf 9597689991)) (lf 11879686285) (lf 1695939) (lf 141303419314385)) (node (node (lf 172051) (lf 2031779) (lf 172051) (lf 172051)) (lf 8855234388183685070992) (lf 1761491) (lf 1153060609606910140)) (node (lf 51131384569877) (lf 35738222026781) (lf 9371954918371161194702) (lf 3375385)) (node (lf 125905424130181) (lf 106115691389105) (lf 2056427) (lf 3227973))) (node (node (node (lf 22541666230281) (lf 3539325) (lf 22541666230281) (lf 22541666230281)) (lf 4228243471) (lf 14027432077) (lf 2023651)) (node (node (lf 10182836931262867980292) (lf 117660629778496) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1387141674136010772) (lf 188022327492678) (lf 9445881521099197104318)) (node (lf 14966595739) (lf 95509714830349899919622172) (lf 1603340847750594628) (lf 3326245)) (node (lf 6912532487) (lf 565315) (lf 139104396091597) (lf 3293515)))) (node (node (node (node (lf 1597575) (lf 3473761) (lf 1597575) (lf 1597575)) (lf 101716168335497) (lf 5302181895) (lf 110621361574202983892762670)) (node (node (lf 86321394720901) (lf 13087473688) (lf 86321394720901) (lf 86321394720901)) (lf 26941055115281) (lf 16040714439) (lf 16712016057)) (node (node (lf 204807) (lf 131955757547606) (lf 204807) (lf 204807)) (lf 136901614280857) (lf 9224371956933029675162) (lf 9482770506746634698944)) (node (lf 106113677893777) (lf 9298023808194401632412) (lf 9076870068535266394310) (lf 3309873))) (node (node (node (lf 11074084997) (lf 3178861) (lf 11074084997) (lf 11074084997)) (lf 1532067) (lf 5436399625) (lf 62129856716849)) (node (node (lf 113811198697607) (lf 126454307012636) (lf 113811198697607) (lf 113811198697607)) (lf 132503030849681) (lf 62128917192721) (lf 68727732019293)) (node (node (lf 1270064574820999186) (lf 139653412798566) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 94905178124558541550665754) (lf 9298167940976811278492) (lf 3449251)) (node (lf 55528894308389) (lf 17114325167) (lf 1117024664621465828) (lf 3178813))) (node (node (node (lf 13355835527) (lf 3359091) (lf 13355835527) (lf 13355835527)) (lf 15906218149) (lf 1925339) (lf 8892402629997261095088)) (node (node (lf 14161240211) (lf 117659019165736) (lf 14161240211) (lf 14161240211)) (lf 3557187603) (lf 14430134419) (lf 2089087)) (node (lf 10478164998020038557708) (lf 68723570860061) (lf 23623114844) (lf 3490073)) (node (lf 6641602578041397330052) (lf 141300197728441) (lf 62129722662957) (lf 3293511))) (node (node (node (lf 79790579942186610048679940) (lf 3441023) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12819243183) (lf 15906611405) (lf 2056403)) (node (node (lf 99516339626131) (lf 12885778496) (lf 99516339626131) (lf 99516339626131)) (lf 103916265447589) (lf 1843415) (lf 141304359002353)) (node (lf 14966841499) (lf 139101174472891) (lf 130307766132933) (lf 3408169)) (node (lf 127004935774343) (lf 1614019) (lf 139104127590573) (lf 3342675)))) (node (node (node (node (lf 1089541) (lf 3309923) (lf 1089541) (lf 1089541)) (lf 8560081976655523119240) (lf 56630687948871) (lf 140203907735759)) (node (node (lf 112710479126669) (lf 126454038577176) (lf 112710479126669) (lf 112710479126669)) (lf 35737416572945) (lf 16040714383) (lf 8389615707)) (node (node (lf 712711) (lf 126458870415456) (lf 712711) (lf 712711)) (lf 136901614182553) (lf 68725987057741) (lf 3187075)) (node (lf 303139) (lf 4362592303) (lf 9076870068535266164902) (lf 3473717))) (node (node (node (lf 11074183301) (lf 3211631) (lf 11074183301) (lf 11074183301)) (lf 4094042157) (lf 180325276237832) (lf 13577312605488510795824)) (node (node (lf 10035389090457605734408) (lf 11275624488) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 106114751766673) (lf 1080987069898670284) (lf 1711436586065559612)) (node (node (lf 14698127515) (lf 138554572243056) (lf 14698127515) (lf 14698127515)) (lf 16845873339) (lf 17114603743) (lf 3383707)) (node (lf 88253503491431971867082756) (lf 1441187619047702576) (lf 1117024664621449384) (lf 3375425))) (node (node (node (lf 22541666164743) (lf 3187075) (lf 22541666164743) (lf 22541666164743)) (lf 8707709976289488437388) (lf 6241787981) (lf 1007715)) (node (node (lf 29138736029715) (lf 138549740404776) (lf 29138736029715) (lf 29138736029715)) (lf 12550824083) (lf 1728661) (lf 210015244730430)) (node (lf 6936696433977169445004) (lf 35738221912093) (lf 1859683) (lf 3293467)) (node (lf 8412526040113556504708) (lf 141300197695665) (lf 68726792429645) (lf 3424585))) (node (node (node (lf 84122371432581) (lf 83572547584016) (lf 84122371432581) (lf 84122371432581)) (lf 16040452263) (lf 1695823) (lf 1728691)) (node (node (lf 99516339658901) (lf 139650862661696) (lf 99516339658901) (lf 99516339658901)) (lf 846777897163571348) (lf 1843353) (lf 141304358969537)) (node (lf 999903581619568782) (lf 106115557138605) (lf 1044961022799544484) (lf 3522857)) (node (lf 1035923583015338118) (lf 1613893) (lf 9298226494919463764140) (lf 3490135))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3277149) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1333091880732508196) (lf 15369609413) (lf 69826572574799)) (node (node (lf 756683911430455428) (lf 85772107743256) (lf 756683911430455428) (lf 756683911430455428)) (lf 1450033) (lf 7449731087) (lf 17114783975)) (node (node (lf 99516339626117) (lf 2031683) (lf 99516339626117) (lf 99516339626117)) (lf 516135) (lf 6241869851) (lf 141304224751841)) (node (lf 12953329821) (lf 139101174472861) (lf 1612349146651181126) (lf 3309867))) (node (node (node (lf 2483134469) (lf 3506533) (lf 2483134469) (lf 2483134469)) (lf 483375) (lf 127008023044231) (lf 131407143362735)) (node (node (lf 918828891648401540) (lf 138548666662936) (lf 918828891648401540) (lf 918828891648401540)) (lf 91882494582086001678942224) (lf 62128917192783) (lf 16980599003)) (node (node (lf 10805780617) (lf 16644866148) (lf 10805780617) (lf 10805780617)) (lf 1116998273120665752) (lf 14832853149) (lf 3260675)) (node (lf 1466531) (lf 11732696719620923932718) (lf 136905372803303) (lf 3424567))) (node (node (node (lf 4764803079) (lf 3375473) (lf 4764803079) (lf 4764803079)) (lf 7315365933) (lf 1679555) (lf 132507192107185)) (node (node (lf 7674638256168252850316) (lf 14362632278) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030800529) (lf 6107619411) (lf 141304224653501)) (node (lf 981886983818403986) (lf 9224227824150620029082) (lf 14967038159) (lf 3227925)) (node (lf 125905692598437) (lf 106115691421881) (lf 1941739) (lf 3522881))) (node (node (node (lf 22541666164741) (lf 3441021) (lf 22541666164741) (lf 22541666164741)) (lf 4228243495) (lf 14027432133) (lf 679987)) (node (node (lf 29139004465157) (lf 16644472884) (lf 29139004465157) (lf 29139004465157)) (lf 1387141674136125476) (lf 120960373522580) (lf 9445881521099734106334)) (node (lf 8117414157133615890572) (lf 68723570810909) (lf 1876069) (lf 3178789)) (node (lf 6912548903) (lf 9445602264933595480224) (lf 139104396091621) (lf 3195211)))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 1597573) (lf 1597573)) (lf 101716168335525) (lf 1630279) (lf 69826438094895)) (node (node (lf 15944059559941) (lf 98966247473176) (lf 15944059559941) (lf 15944059559941)) (lf 35737416622097) (lf 16040730831) (lf 16712130745)) (node (node (lf 6641530511650192507012) (lf 126458199326806) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 136902151184565) (lf 14832853203) (lf 141303956119745)) (node (lf 15101075617) (lf 139100905906333) (lf 128108608413863) (lf 3178801))) (node (node (node (lf 78582687194285503361908741) (lf 3457383) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1433763) (lf 1035945575395639430) (lf 9372022478413690945710)) (node (node (lf 13892722831) (lf 105563585773596) (lf 13892722831) (lf 13892722831)) (lf 132503030849705) (lf 7584096337) (lf 16846119099)) (node (node (lf 1269787) (lf 131956831289446) (lf 1269787) (lf 1269787)) (lf 8254890043) (lf 14832738461) (lf 3350935)) (node (lf 24741763391493) (lf 140200686117039) (lf 132506789388457) (lf 3359035))) (node (node (node (lf 11208302727) (lf 3482023) (lf 11208302727) (lf 11208302727)) (lf 15906250925) (lf 1794255) (lf 141303419314353)) (node (node (lf 221203) (lf 98967321215016) (lf 221203) (lf 221203)) (lf 1466419) (lf 1794259) (lf 1153060609606779068)) (node (lf 10478020865789331144716) (lf 68723839311931) (lf 1843297) (lf 3408153)) (node (lf 99517413499013) (lf 141300197744825) (lf 1941613) (lf 3342661))) (node (node (node (lf 1677860873) (lf 3359103) (lf 1677860873) (lf 1677860873)) (lf 7449600047) (lf 14832738501) (lf 2023635)) (node (node (lf 86321931657363) (lf 123158187999296) (lf 86321931657363) (lf 86321931657363)) (lf 103916265447603) (lf 14967038151) (lf 9445881518900173848766)) (node (lf 14966595727) (lf 95509714816837451367415836) (lf 1603340847750594596) (lf 3211559)) (node (lf 88859811084653856798556166) (lf 581699) (lf 139104396091565) (lf 3342667)))) (node (node (node (node (lf 1335443) (lf 3490145) (lf 1335443) (lf 1335443)) (lf 128104447385737) (lf 6912925767) (lf 140203907735783)) (node (node (lf 95117487743109) (lf 117657945423896) (lf 95117487743109) (lf 95117487743109)) (lf 62125695672361) (lf 13893165199) (lf 1153058410315186360)) (node (node (lf 5838675975) (lf 16644751446) (lf 5838675975) (lf 5838675975)) (lf 106115288604825) (lf 1810525) (lf 9482770504547611443392)) (node (lf 106113677861009) (lf 1564735) (lf 9076870068535266394278) (lf 3375413))) (node (node (node (lf 13221568645) (lf 3244397) (lf 13221568645) (lf 13221568645)) (lf 1053944579064430754) (lf 180325276237892) (lf 62129722499121)) (node (node (lf 13892968591) (lf 131951865233436) (lf 13892968591) (lf 13892968591)) (lf 106114751766697) (lf 132505178595473) (lf 68726792364093)) (node (node (lf 1270064576834265106) (lf 2031723) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 12819341499) (lf 140202833862875) (lf 3514795)) (node (lf 55528088969221) (lf 1144019871287689390) (lf 1080992019110461608) (lf 3277117))) (node (node (node (lf 13356032135) (lf 3391859) (lf 13356032135) (lf 13356032135)) (lf 12684992653) (lf 1053962173398220994) (lf 9445818464107209818288)) (node (node (lf 945853788618653843) (lf 126455112319016) (lf 945853788618653843) (lf 945853788618653843)) (lf 483379) (lf 14698569875) (lf 69827243663423)) (node (lf 88521223397525) (lf 35738221977645) (lf 193520556802128) (lf 3522841)) (node (lf 8412526040113757855906) (lf 106115557105825) (lf 68727060930637) (lf 3342663))) (node (node (node (lf 84122371432583) (lf 3473791) (lf 84122371432583) (lf 84122371432583)) (lf 16040468655) (lf 14832738445) (lf 2056371)) (node (node (lf 10537312403) (lf 131954281152576) (lf 10537312403) (lf 10537312403)) (lf 103916265447573) (lf 2040023) (lf 141304359002305)) (node (lf 104464343318670) (lf 103916399665309) (lf 130307497435301) (lf 3424553)) (node (lf 127005338427527) (lf 1630403) (lf 130307497500845) (lf 3359063)))) (node (node (node (node (lf 872488965) (lf 3375461) (lf 872488965) (lf 872488965)) (lf 8560118005452542083208) (lf 98531217821735768159698950) (lf 140203907735727)) (node (node (lf 112711552868493) (lf 10201423896) (lf 112711552868493) (lf 112711552868493)) (lf 62126769446953) (lf 8781650092566125265038) (lf 8389615675)) (node (node (lf 1253401) (lf 131956428636256) (lf 1253401) (lf 1253401)) (lf 864792845361676440) (lf 53332555702301) (lf 3195139)) (node (lf 319523) (lf 8523358271) (lf 9076870067985174806694) (lf 3506485))) (node (node (node (lf 13221798021) (lf 3244399) (lf 13221798021) (lf 13221798021)) (lf 3288702989) (lf 180325276221448) (lf 1657386792661942320)) (node (node (lf 97316511015053) (lf 12080930868) (lf 97316511015053) (lf 97316511015053)) (lf 132504104607917) (lf 1008921229322190992) (lf 14020088513050138345532)) (node (node (lf 120407060603027) (lf 139654083887216) (lf 120407060603027) (lf 120407060603027)) (lf 12819325083) (lf 140202699612375) (lf 3211529)) (node (lf 88255274378863047984037892) (lf 175926223028284) (lf 893035) (lf 3408193))) (node (node (node (lf 1677795335) (lf 3219847) (lf 1677795335) (lf 1677795335)) (lf 1433647) (lf 7315529805) (lf 1007699)) (node (node (lf 29139004465171) (lf 139649252048936) (lf 29139004465171) (lf 29139004465171)) (lf 837768498751226002) (lf 1810629) (lf 210015244632126)) (node (lf 8117288054694580748428) (lf 68723839311917) (lf 6913040483) (lf 3326235)) (node (lf 1368103) (lf 141300197695649) (lf 68726792429613) (lf 3457353))) (node (node (node (lf 92918464454789) (lf 92368640737296) (lf 92918464454789) (lf 92918464454789)) (lf 12819226767) (lf 5436465223) (lf 1126035161941164210)) (node (node (lf 10537345173) (lf 14362001475) (lf 10537345173) (lf 10537345173)) (lf 828761849185206420) (lf 2039961) (lf 141304358904033)) (node (lf 122058542678158) (lf 106115557138589) (lf 1062975421309026468) (lf 3162411)) (node (lf 1384489) (lf 6778626117) (lf 1957999) (lf 3539287))))) (node (node (node (node (node (lf 1106053) (lf 3293533) (lf 1106053) (lf 1106053)) (lf 1333088032240467976) (lf 13758931077) (lf 69826572574767)) (node (node (lf 756688309476966532) (lf 10200834072) (lf 756688309476966532) (lf 756688309476966532)) (lf 35737416622121) (lf 12322920481182758518798) (lf 17114783959)) (node (node (lf 10537312389) (lf 2031811) (lf 10537312389) (lf 10537312389)) (lf 170428463464486) (lf 8255135771) (lf 141304224751809)) (node (lf 10805780625) (lf 103915996946589) (lf 1612349146651181094) (lf 3326251))) (node (node (node (lf 2483200005) (lf 3539301) (lf 2483200005) (lf 2483200005)) (lf 10994736881380318609442) (lf 1035945575865442498) (lf 140203773255855)) (node (node (lf 918828892453707908) (lf 139648178307096) (lf 918828892453707908) (lf 918828892453707908)) (lf 91882494649641645491191824) (lf 6510223437) (lf 16980598971)) (node (node (lf 12416458905) (lf 138553766936676) (lf 12416458905) (lf 12416458905)) (lf 1531963) (lf 139103053766813) (lf 3293443)) (node (lf 1859747) (lf 12953575611) (lf 132506789404841) (lf 3473719))) (node (node (node (lf 319495) (lf 3408241) (lf 319495) (lf 319495)) (lf 11879686309) (lf 1794253) (lf 141303419363561)) (node (node (lf 7674638256168252850312) (lf 1925283) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132504104607889) (lf 5839151123) (lf 139104127525053)) (node (lf 1286173) (lf 1548349) (lf 17114587351) (lf 3277077)) (node (lf 99517145063557) (lf 106115691421857) (lf 1958123) (lf 3547567))) (node (node (node (lf 1677795333) (lf 3473789) (lf 1677795333) (lf 1677795333)) (lf 3154436111) (lf 14832771277) (lf 1666398938913718322)) (node (node (lf 10182728842672787832836) (lf 139650057355316) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1387141674136125460) (lf 1761367) (lf 9445881521099734106302)) (node (lf 10805797007) (lf 68723570745373) (lf 55531981545509) (lf 3227941)) (node (lf 56627600613383) (lf 9445602264933327044768) (lf 132507057823949) (lf 3244363)))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 1204359) (lf 1204359)) (lf 92919941079177) (lf 5839118407) (lf 110620845065368920025317422)) (node (node (lf 9887797121270329483268) (lf 105563317338136) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 62126769446959) (lf 14027448463) (lf 17249018089)) (node (node (lf 204819) (lf 14362173526) (lf 204819) (lf 204819)) (lf 101716973658265) (lf 14832853147) (lf 9482770506747171700960)) (node (lf 88521223381137) (lf 7084401006900703232156) (lf 127008828350631) (lf 3211569))) (node (node (node (lf 9463472261) (lf 3506535) (lf 9463472261) (lf 9463472261)) (lf 1532079) (lf 5436399685) (lf 1974385)) (node (node (lf 11745222791) (lf 13087506460) (lf 11745222791) (lf 11745222791)) (lf 106114751783057) (lf 6510223377) (lf 9372081034554964132026)) (node (node (lf 50029725442067) (lf 16644882534) (lf 50029725442067) (lf 50029725442067)) (lf 4228341787) (lf 16980353181) (lf 3391749)) (node (lf 55528357437477) (lf 17114341567) (lf 136904835899561) (lf 3391803))) (node (node (node (lf 13355786375) (lf 3506545) (lf 13355786375) (lf 13355786375)) (lf 12684992677) (lf 1925327) (lf 9445818464107210014928)) (node (node (lf 12013707411) (lf 105564391079976) (lf 12013707411) (lf 12013707411)) (lf 434227) (lf 1728659) (lf 1139548160517701820)) (node (lf 10478164998020038606868) (lf 33539064504349) (lf 193520556802128) (lf 3424537)) (node (lf 125906229502117) (lf 106115557171377) (lf 68727060930661) (lf 3211591))) (node (node (node (lf 2751602697) (lf 3383707) (lf 2751602697) (lf 2751602697)) (lf 91277957943850287122137102) (lf 15906480325) (lf 2023603)) (node (node (lf 99516071190675) (lf 125357211287616) (lf 99516071190675) (lf 99516071190675)) (lf 101716973740197) (lf 16577650887) (lf 9408965512754617893054)) (node (lf 14966841505) (lf 106115557187765) (lf 1603336999258325028) (lf 3309863)) (node (lf 96218610196615) (lf 680003) (lf 132507057627309) (lf 3359055)))) (node (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (lf 6789194545579406164104) (lf 5839052807) (lf 132507192058063)) (node (node (lf 112709673787525) (lf 123155503644696) (lf 112709673787525) (lf 112709673787525)) (lf 35737416605713) (lf 16040845519) (lf 2056315)) (node (node (lf 712729) (lf 138552827412566) (lf 712729) (lf 712729)) (lf 136902151184553) (lf 68725987057755) (lf 9482761497348356702400)) (node (lf 123708011454617) (lf 4362592315) (lf 8781695141208057757862) (lf 3391797))) (node (node (node (lf 11074117765) (lf 3309933) (lf 11074117765) (lf 11074117765)) (lf 1417261) (lf 1477224662940811272) (lf 1657386792662171728)) (node (node (lf 1187857) (lf 16644276252) (lf 1187857) (lf 1187857)) (lf 97318390276241) (lf 132506252353741) (lf 1711436586065690716)) (node (node (lf 10537361555) (lf 2031851) (lf 10537361555) (lf 10537361555)) (lf 12685107379) (lf 140202833862871) (lf 3522821)) (node (lf 55528894341157) (lf 1581121) (lf 1117020816129425576) (lf 3277119))) (node (node (node (lf 891803995215036551) (lf 3252619) (lf 891803995215036551) (lf 891803995215036551)) (lf 15906349229) (lf 1679437) (lf 9445818464106941382832)) (node (node (lf 1220629) (lf 131952670539816) (lf 1220629) (lf 1220629)) (lf 12550840499) (lf 1810643) (lf 210015244730478)) (node (lf 103914386186381) (lf 35738221977629) (lf 23623114832) (lf 3244315)) (node (lf 8412490009117514285188) (lf 141300197728433) (lf 68727060930605) (lf 3375433))) (node (node (node (lf 92918464454791) (lf 3506559) (lf 92918464454791) (lf 92918464454791)) (lf 12819226791) (lf 15906480269) (lf 1859795)) (node (node (lf 12147925139) (lf 16644571200) (lf 12147925139) (lf 12147925139)) (lf 103915996881045) (lf 1761433) (lf 141304358969585)) (node (lf 122056529363086) (lf 139100906021045) (lf 1062977070778040516) (lf 3457321)) (node (lf 783718705347707014) (lf 1728707) (lf 8855504637150434525356) (lf 3424599)))) (node (node (node (node (lf 1409359877) (lf 3391845) (lf 1409359877) (lf 1409359877)) (lf 8560118009301034123400) (lf 127008023109831) (lf 132507191861423)) (node (node (lf 95118293049477) (lf 15771828248) (lf 95118293049477) (lf 95118293049477)) (lf 62125695639569) (lf 1712209) (lf 8523833435)) (node (node (lf 1677893641) (lf 16644833376) (lf 1677893641) (lf 1677893641)) (lf 1116998273120764072) (lf 68725987057693) (lf 3219847)) (node (lf 811043) (lf 69823350956079) (lf 132506789404901) (lf 3522869))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315267629) (lf 745551) (lf 1657386792527724592)) (node (node (lf 6493974569610265067656) (lf 548899) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030833297) (lf 1080987069898670224) (lf 1711436585126035516)) (node (node (lf 12550627475) (lf 16913465468) (lf 12550627475) (lf 12550627475)) (lf 16845889723) (lf 14967070935) (lf 3293453)) (node (lf 88255274414894044026257412) (lf 1441187619047702576) (lf 909419) (lf 3440961))) (node (node (node (lf 2751537159) (lf 3375485) (lf 2751537159) (lf 2751537159)) (lf 3288719399) (lf 6241755205) (lf 1007667)) (node (node (lf 15944596496389) (lf 117659824472116) (lf 15944596496389) (lf 15944596496389)) (lf 1482805) (lf 1810581) (lf 141304358985951)) (node (lf 8117414157133615939732) (lf 68723839311901) (lf 106993846205060452603936802) (lf 3391773)) (node (lf 3154452519) (lf 7121298999747529801888) (lf 110016382146554406048989228) (lf 3490121))) (node (node (node (lf 92919001325701) (lf 117657408552976) (lf 92919001325701) (lf 92919001325701)) (lf 16040583343) (lf 7449747535) (lf 17114800375)) (node (node (lf 99516071190661) (lf 14362894422) (lf 99516071190661) (lf 99516071190661)) (lf 846776247694688404) (lf 16711950489) (lf 141304358904001)) (node (lf 122058542629006) (lf 139101174472885) (lf 1062977070777794724) (lf 3195179)) (node (lf 26940786663461) (lf 5167947781) (lf 69826572574823) (lf 3359067))))) (node (node (node (node (node (lf 1204357) (lf 3342685) (lf 1204357) (lf 1204357)) (lf 1333091880732508168) (lf 15369543813) (lf 69826438291535)) (node (node (lf 756688309946753158) (lf 10939990040) (lf 756688309946753158) (lf 756688309946753158)) (lf 26941189333009) (lf 14027448519) (lf 16577781975)) (node (node (lf 12147990677) (lf 123159664394326) (lf 12147990677) (lf 12147990677)) (lf 106115288703145) (lf 12765696388745191374874) (lf 141304224686273)) (node (lf 12953329817) (lf 139100905971885) (lf 1612345298024710182) (lf 3457327))) (node (node (node (lf 4630683653) (lf 3359079) (lf 4630683653) (lf 4630683653)) (lf 1433773) (lf 963883583311200390) (lf 8855513644349823500462)) (node (node (lf 9731956871) (lf 10940022812) (lf 9731956871) (lf 9731956871)) (lf 106114751783081) (lf 7583965261) (lf 17114816731)) (node (node (lf 12416393353) (lf 139653278580836) (lf 12416393353) (lf 12416393353)) (lf 4228358203) (lf 16980386013) (lf 3318163)) (node (lf 1351717) (lf 140200686117051) (lf 136904835915945) (lf 3506487))) (node (node (node (lf 581639) (lf 3441009) (lf 581639) (lf 581639)) (lf 12685025453) (lf 1925325) (lf 132507192074417)) (node (node (lf 7674638256168252833928) (lf 2031651) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7084346957107568115856) (lf 12470404365078690807826) (lf 1153060609606910172)) (node (lf 33537050976269) (lf 35738222026805) (lf 17114587343) (lf 3293461)) (node (lf 125906229469349) (lf 141300197744829) (lf 1925347) (lf 3178821))) (node (node (node (lf 2751537157) (lf 3506557) (lf 2751537157) (lf 2751537157)) (lf 7449468967) (lf 15906513101) (lf 2056439)) (node (node (lf 10182836931263069331474) (lf 12885450816) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 1387137825643986964) (lf 5839151175) (lf 9445881521099733975230)) (node (lf 12819112091) (lf 95507501207548606221221916) (lf 59930162274341) (lf 3309861)) (node (lf 6912598055) (lf 9445602263833815416992) (lf 132507057823917) (lf 3260747)))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 1335431) (lf 1335431)) (lf 101716705222823) (lf 6912860231) (lf 110621361578709332567638062)) (node (node (lf 9887797121271134814221) (lf 10201096216) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 35737416605737) (lf 14966972615) (lf 17249018041)) (node (node (lf 5838675987) (lf 15772336214) (lf 5838675987) (lf 5838675987)) (lf 136901614280873) (lf 14967070875) (lf 9482770506747171569856)) (node (lf 106113677893785) (lf 9298023808194401697964) (lf 131407143297191) (lf 3244337))) (node (node (node (lf 10000343173) (lf 3539303) (lf 10000343173) (lf 10000343173)) (lf 1925295) (lf 4765294601) (lf 62129856946225)) (node (node (lf 13892706439) (lf 117658213859356) (lf 13892706439) (lf 13892706439)) (lf 132504104607919) (lf 7583965201) (lf 2072701)) (node (node (lf 1270046982634954770) (lf 138553901154406) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 8254873627) (lf 139103053652125) (lf 3416479)) (node (lf 29139809902597) (lf 17114325179) (lf 136905372803241) (lf 3440955))) (node (node (node (lf 11208351879) (lf 3539313) (lf 11208351879) (lf 11208351879)) (lf 11611185293) (lf 1794243) (lf 9445818464107210014896)) (node (node (lf 12013756563) (lf 13087604776) (lf 12013756563) (lf 12013756563)) (lf 3959857203) (lf 14698602707) (lf 1153060608667254972)) (node (lf 10478164998020038606860) (lf 68723570860085) (lf 193520556802128) (lf 3473689)) (node (lf 125906229436549) (lf 106115557171361) (lf 62129722662989) (lf 3227975))) (node (node (node (lf 2751668233) (lf 3408255) (lf 2751668233) (lf 2751668233)) (lf 11879702695) (lf 13758931085) (lf 2056419)) (node (node (lf 10268876947) (lf 126456722931776) (lf 10268876947) (lf 10268876947)) (lf 103915996995749) (lf 1108007568553951430) (lf 141304359002361)) (node (lf 12819062927) (lf 106115557187741) (lf 1603340847750348836) (lf 3375401)) (node (lf 127005338443943) (lf 811075) (lf 139104127590605) (lf 3277139)))) (node (node (node (node (lf 873787397950718084) (lf 3539297) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118009301034123428) (lf 6912794631) (lf 132507192058031)) (node (node (lf 95118293082253) (lf 125354526933016) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446957) (lf 14966972559) (lf 8523849851)) (node (node (lf 712723) (lf 139652339056726) (lf 712723) (lf 712723)) (lf 136902151184537) (lf 53332555816989) (lf 3162371)) (node (lf 8265006124671490523280) (lf 69823350956091) (lf 9076843046387410583718) (lf 3424565))) (node (node (node (lf 13221601413) (lf 3342701) (lf 13221601413) (lf 13221601413)) (lf 3288703013) (lf 180324605132808) (lf 1657386792662171696)) (node (node (lf 10035389090457605750792) (lf 139648446742556) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 132503030833321) (lf 132505178579089) (lf 1711436586065690684)) (node (node (lf 12550643867) (lf 16644964464) (lf 12550643867) (lf 12550643867)) (lf 12685107355) (lf 15101321423) (lf 3547567)) (node (lf 55528894275589) (lf 35738356260913) (lf 1117024664621465768) (lf 3350935))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (lf 15906218125) (lf 5436448837) (lf 9445818463007429755056)) (node (node (lf 15944596496403) (lf 16644374568) (lf 15944596496403) (lf 15944596496403)) (lf 12148170899) (lf 1728709) (lf 1720444884832075838)) (node (lf 121506572230797) (lf 68723839311925) (lf 193520556802128) (lf 3277083)) (node (lf 8412526037914533249156) (lf 141300197728417) (lf 62129722466349) (lf 3408201))) (node (node (node (lf 92919001325703) (lf 3539327) (lf 92919001325703) (lf 92919001325703)) (lf 11745419407) (lf 8707854109071898083468) (lf 1859763)) (node (node (lf 86321931657349) (lf 138551351017536) (lf 86321931657349) (lf 86321931657349)) (lf 846777897163571364) (lf 2040033) (lf 141304358969569)) (node (lf 122058542678170) (lf 139100906021021) (lf 1062977070778040484) (lf 3506473)) (node (lf 1035923583082487970) (lf 1859779) (lf 9298240007368015970476) (lf 3473751)))) (node (node (node (node (lf 2483101701) (lf 3424613) (lf 2483101701) (lf 2483101701)) (lf 8560118009301034107016) (lf 118211393151111) (lf 140203773452495)) (node (node (lf 112710479093893) (lf 131951596797976) (lf 112710479093893) (lf 112710479093893)) (lf 62126769446929) (lf 6510223439) (lf 8523833403)) (node (node (lf 153933305774088) (lf 139653010145376) (lf 153933305774088) (lf 153933305774088)) (lf 1116998273120764056) (lf 12839492372788972978204) (lf 3227907)) (node (lf 1351843) (lf 8523341883) (lf 136904835916005) (lf 3359031))) (node (node (node (lf 1105927) (lf 3309935) (lf 1105927) (lf 1105927)) (lf 4094009381) (lf 12175328519692063703106) (lf 132507192107241)) (node (node (lf 7674566190327676371080) (lf 1597603) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751733905) (lf 1080987069898653840) (lf 139105067180221)) (node (node (lf 14698111123) (lf 17047683198) (lf 14698111123) (lf 14698111123)) (lf 12550824091) (lf 17114587355) (lf 3490065)) (node (lf 99517413531813) (lf 175926223028272) (lf 876643) (lf 3473729))) (node (node (node (lf 22541129293829) (lf 3391869) (lf 22541129293829) (lf 22541129293829)) (lf 4228259887) (lf 7315497029) (lf 811091)) (node (node (lf 29139004497941) (lf 126455917625396) (lf 29139004497941) (lf 29139004497941)) (lf 33538661720085) (lf 1613973) (lf 141304358985919)) (node (lf 8117414157133615939724) (lf 33538661785629) (lf 15504023779) (lf 3490077)) (node (lf 56628003282983) (lf 9445602264933595545776) (lf 110016824881924623630434348) (lf 3539273))) (node (node (node (lf 92919001391241) (lf 131951059927056) (lf 92919001391241) (lf 92919001391241)) (lf 16040452239) (lf 7449731143) (lf 16712130791)) (node (node (lf 10268876933) (lf 15435874371) (lf 10268876933) (lf 10268876933)) (lf 846777897163456660) (lf 136354475983000) (lf 141304358772929)) (node (lf 10805813401) (lf 106115557073053) (lf 1892455) (lf 3244331)) (node (lf 26940786663433) (lf 6778560517) (lf 62129856897103) (lf 3391835))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa4a1c41309d1 0x22d24a2c1170232 0xd5436689478a5a 0x215c4074949868a) (w 0x15444a6c74d1297 0x40c0e282fe929f 0x254e34b86d892a3 0xe9e1d383ab0465)) (q (w 0x20724aac65b0db1 0x2566422895790c2 0xbe24adc46f0145 0x257e1bd895d8612) (w 0x1e7a4b0c86d0fe5 0x218442f496390da 0x1ad44b3c80d12cb 0x14644b5c55112d3))) (q (q (w 0x11ac0b0496d8bb2 0x18c001496f88de 0x774182497180b2 0x1dfc0dd82250742) (w 0x1c7c38c87210ec6 0x164a4b9c0030e2e 0x1b5a4bac66d0cee 0x19c437149778bfa)) (q (w 0x1a8436349798cd6 0x25f6436886a92f7 0x2594422497f90ba 0xb924c0c6350d6a) (w 0xc64466498381be 0x1bbc4bd498591ea 0x262633386c6930f 0x262e1d283a90465)))) (q (q (q (w 0x1d724c6c55b0b05 0x1bcc365475d90c2 0x21843dd498f8d42 0x264e18b89849323) (w 0x265637c86ef11ed 0x26544a0870511f1 0x265e42d87e2932b 0x26144c9831311ad)) (q (w 0x264e1d68172930b 0x263a4ccc6a10d95 0x21b4405499b86fa 0x15544cfc86b133b) (w 0x1ce442886649343 0xc3418888d690a3 0x1e5e42b87968623 0x268e2a283ad0dcd))) (q (q (w 0x24f449f86f311e9 0x212c3fb49a5932a 0x258c3c949a79056 0x26ae32f856c9353) (w 0x13a44cec99d0fe5 0x204e40a8812935b 0x26c62aa89af8f82 0x26443ca43bd877a)) (q (w 0x154e40985529367 0xcbe282832f0265 0x1416397879505cd 0x222444683151141) (w 0x196c36a49b5930a 0x61c4c949b789d2 0x232c18c88e29327 0x1a8436443118622))))) (q (q (q (q (w 0x26e61cd86d89197 0x1ee24ddc86d0f71 0x5fc0b949bd92c6 0x27060df8232937f) (w 0x4c2454c1011151 0x19b417c49c38a06 0x271e1598232938b 0x99613482650609)) (q (w 0xc12134c17f02e9 0x172c36649c98f3e 0xb3417049cb8a26 0x19f4340891685c3) (w 0x273643688428d03 0x40447149cf904e 0x274e2f186ce93a3 0xefa4eac6730d91))) (q (q (w 0x1ccc3af49d7937a 0x27664ac863c8ebf 0x1ce44edc80b0aa9 0x1e0c40487e893bb) (w 0xbe24efc225087e 0x278e07a89e185ae 0x26da4f2c0f5002d 0xbfa240c4810906)) (q (w 0xeb41f24483837e 0xd1436549b7830e 0x894395878493cf 0x27a64aa84e88f0b) (w 0x1b2a4f5c6610ad9 0x1a9411949ed8712 0x27c61c983be93df 0xefa454c0fb1151)))) (q (q (q (w 0x8ca4f9c555135e 0x21843ca49f5848a 0x2324482801693ef 0x14bc2f486ce920b) (w 0x26ee4dd886a93f3 0x1bbc34949fb877e 0xc3c34949fd8cfa 0x67c0d0821a93ff)) (q (w 0x280e2e586ce9403 0x1b62502c86d104d 0x1a8c2884a078d3a 0x282e0c381289413) (w 0x892506c1db00a9 0x8d439387838f06 0x27364e6886a8e4f 0x284636d8a0f8c76))) (q (q (w 0x284e15981bf043d 0xeea50ac51d02a1 0x1e5c43149bd937a 0xd8c35c82e5142f) (w 0x218a50cc0df0a3a 0x285c35c4a1b90ae 0x279608489e4943b 0xb9250fc51d0d71)) (q (w 0x31443e4a219366 0x28962bb89089447 0x19424bfc97f0d6d 0xe6c1824a278bf2) (w 0x28ae3dc83ba9453 0xe6c4dec9bd0609 0x17342bb8896945b 0x264442f4a2f8b96)))))) (q (q (q (q (q (w 0x1dc2518c3bb1323 0x80c519c79510c2 0x28d60d8829b05c6 0x28de3b988570f79) (w 0x123c51cc50f0a91 0x19ea51dc17b02e6 0x1cdc4344a3d8d56 0x147450e82e2947f)) (q (w 0x1fcc2744a4186c6 0x10fc4cb88389487 0x29161ce89978c1a 0x291e3ea83f90865) (w 0x1ccc43887f913d1 0xc143d187a70e62 0x215c3fa4a498736 0x292e27488710feb))) (q (q (w 0x292432e86631372 0x293642b87d89493 0x294621c8a4f901e 0x21e40368a538aaa) (w 0x295e0ed8a4894ab 0x28bc3d48a3f0d6d 0xd5c166889f060a 0x83c105888b0caa)) (q (w 0x9d445181f5061e 0x1bac34a86a10726 0x19fc52b88a50dc6 0x1b8a517c1db0342) (w 0x215c3d14a3f8d42 0x1b6418287a390e2 0x5ec0c48a5494af 0x9bc32a889f0956)))) (q (q (q (w 0x22340fd81f504ea 0x6843478a2f136a 0x29560368878945f 0xc3bf88550e3d) (w 0xfe42ba889694b3 0x1ad421985cb0b9a 0x1cbc398885f0fb2 0x220c406880f0a3a)) (q (w 0xe4c0bd81830aaa 0x1a5c255886b0db2 0x277644684ab13ba 0x15d42bc82510bed) (w 0x92c128821e94b7 0x27744514a5d8bee 0x28bc349888d0e0a 0x109c2498487091e))) (q (q (w 0x14c2c7858d07e6 0x224c2c5867f0816 0x137c17f49dd89e6 0x71c2bb85790d86) (w 0x29861c3823294bf 0x298e0ed840b1491 0x211c532c8570ee5 0x29a628984e294cf)) (q (w 0x2772530c37514c1 0x2776279889314c6 0x298e44788851289 0x1552535c45d0a99) (w 0x29244464a6d9026 0x76c4ee889f0e12 0x121c2478a2f0d26 0x224c1f984270926))))) (q (q (q (q (w 0x14c2c7858d09e6 0x27762c5867f0816 0x14644b4c9690a99 0x1ae2537c65b0ba6) (w 0xd74538c72f10be 0x1554441880d0a3a 0x29ce32d817d026a 0xb5c44583571379)) (q (w 0x29cc1c986df0cf6 0x1c7c5318019002e 0x29bc21f87e50e42 0x1304452888f1136) (w 0x1ae236fc4c30cc6 0x298e2ab89bd92ce 0x296a4e0c9c105f5 0xfcc36f4a6f880e))) (q (q (w 0x163402981db0342 0x12ac44688a31126 0xb3417146df913e 0x22745238a5a94e7) (w 0x290e39c8a42948f 0x102c44f84ab148e 0x1f92523c58d0b16 0x1c6c4a24a7590aa)) (q (w 0xa3430888390e3a 0x1ce4421863d0c6a 0x22141ff84e90fe6 0x1c76255888f1136) (w 0x198435b83b70609 0x211c2b4863d0cb2 0x1cc43cf881d10be 0x1f5c3ec87390e5e)))) (q (q (q (w 0x12ac38e84330faa 0x19642b5471d8b9a 0x1c760ed871c8e63 0x225a3f9c3450d6d) (w 0x227c36f8a470e3a 0x1be437a88a3111a 0x1a4c4ee88a50dde 0x124c243848f145e)) (q (w 0x224c213844108f2 0x15fc20583f309e6 0x163c2c580530cfe 0x149428846df8b1a) (w 0xb54119471d8272 0x25161cd83be903b 0xc124eec5ef0aed 0xe2c1194a2f859a))) (q (q (w 0x267c36c437786ee 0x5d419d83b2948f 0x258c3ea4a7782f6 0x1ca6395872894f3) (w 0x21d2395c2d701a5 0x20543fc4a7b8aa6 0x278607889e08ff3 0x28ba53ec1b10405)) (q (w 0x12ac2aa4a7f8736 0x2a0e4b385569503 0x1544542c9af0775 0x26b64d68550950f) (w 0xeea518ca310d71 0x2a2e1728a899366 0x114a546c4ab0aad 0x195432784870bda))))))) (q (q (q (q (q (q (w 0x26f42a84a8f87e6 0x1954125864c937b 0x2a4e27586ea9523 0x28962e585cd1449) (w 0x1eec397885f0d6e 0x82c46e83570776 0xeb40fa88e9061e 0x1bac34a839304ea)) (q (w 0x1a4c213848f0dc6 0x14c0d083f309e6 0x1ce43cf8a2e952b 0x2a5e1ab83bb0f72) (w 0x31254ac1151529 0x163454a4a998302 0x2a5633f858b0b1e 0x2a6e3268a910bf1))) (q (q (w 0x2a3c4798a9711c1 0x8cc349830f041e 0x7d40ed85c90d4e 0x109a470c0530342) (w 0x23843718a8f891e 0xe4c13a83ad075e 0x2386272805307e6 0x2a76137820f03e9)) (q (w 0x2384547ca8f0dd5 0x19fc272805307e6 0x1b7c54a858f0b16 0x2a7e354823291c3) (w 0x195454886e304de 0x24442138487091e 0x2a5447084f3121e 0x14c0d0867f07e6)))) (q (q (q (w 0x238636f858f0b16 0x28b254ac9910d6d 0x23a4550c2cd06ae 0x7d4187831511ba) (w 0x2372551c1db0342 0x15dc18589090362 0x81414d81a711d2 0x1f743998777040e)) (q (w 0x17dc03784ab0872 0x7bc32a88d11222 0x121c551822704de 0x245c48784270882) (w 0x14c0ed840b07e6 0x162c357858d0b1e 0x2a960378a529547 0x23ca553c40b0956))) (q (q (w 0x109c24386551492 0x2332554c40b07e6 0x9bc5548a49154e 0x76c0d0840b03ea) (w 0x45455148cd80a6 0x2a9e40a87dc9547 0x81c21c8aab8eee 0x2abe14d84ab155b)) (q (w 0x1d4a554caa91275 0x2ac608f87538e6e 0x238436f84f31545 0xf941bf898a91c3) (w 0x1552551c18307ce 0x23843494ab38962 0xa470c58b0cfe 0x272255ac7210e3e))))) (q (q (q (q (w 0x1d2c08f49c98e72 0x253e4a7811e956f 0x193c32a84670bf1 0x2aee0378aae9573) (w 0x28f255ec13702ed 0x1e144204abf899e 0x2b0e22f86b49583 0x1de23b9c94b0ee5)) (q (w 0x1cdc3d447798e6e 0x252e16b80168f53 0x8ca562c2f912a2 0xe4c36b4ac783de) (w 0xa0c31783dd1593 0x2b3625584389597 0x4dc0af4acf80de 0x1e7639b879c95a3))) (q (q (w 0x155a52cca590449 0x12ac2194ad3949e 0x1dfe3bf822495ab 0x15a256bc6610609) (w 0x1f9421f4ad98cb2 0x2b6e1b682328fcb 0x2b761c283730465 0x252a562c30f158a)) (q (w 0x252e17f82f9038a 0x270256fc9910d79 0xce62e486730672 0x2044424c84b1091) (w 0x155c570c63d1383 0x12ac5698acc95c7 0x1bbc37a893895cb 0x2504380893a95cf)))) (q (q (q (w 0x19cc17e494195ce 0x14fc09c851095cf 0x15c08f45118d4e 0x1e54430874a95d3) (w 0x2bb64ab87d695d7 0x812577c29b14f9 0x255c3b84af18ef2 0x18f439b884e95e7)) (q (w 0x93417c47378f86 0x1c1418a869295eb 0xe6c4eb8a2895ef 0x1f6e42587da95f3) (w 0x33c16d4afb8e9e 0x2bee57d811e819f 0x21ac514865d1371 0x202c435c7390f3e))) (q (q (w 0x2440b14afd8aaa 0x1bc035887a95ff 0x1bc57d8acc90f7 0x2c064a6855695f7) (w 0x1c7c4b84b03823e 0x17c42bb471f8e42 0x25c60d789728e43 0xa582c65d0db1)) (q (w 0x5da38bc7190e2e 0x6c44b84719826a 0x2c1e4b0879292e3 0x1d3c3bac84b0ee9) (w 0x2a7e2e48a9e9613 0x2c2e353853f0dd9 0x2b160d08ac503e9 0x1ef43a6c8570e99)))))) (q (q (q (q (q (w 0x2c3e35086e4961b 0x23a254ec1a11539 0x2c4647c84f3119a 0x2442589c3f3084d) (w 0x195458ac8d11576 0x2c5e2058487083a 0x2c5c58cc4f31625 0x162c2c7805303b6)) (q (w 0x2aec46d4b1b8dbe 0x13940ed840b119a 0x121c32a8aa9119b 0x2c4458d84e5084e) (w 0x9d413781ef161e 0x163c02981db07e6 0x2aa62c5867f0dbe 0x9ac30683971581))) (q (q (w 0xb9a55dc6d50db2 0x47a560c11f15d6 0x2c760708b1b80ca 0x14c58fc1a103e9) (w 0x195424384269643 0x45436f4b2387e6 0x21f454c88ae964b 0x2be4516829f06aa)) (q (w 0x123c1668a3f122e 0x2c4c46e8493090e 0x14c0ed84f311d2 0x83c1878b250b1e) (w 0x162c33f86930422 0x2a6659189108423 0x14c107821109e6 0x162c33f86930b1e)))) (q (q (q (w 0x68455481f5164a 0x45454c420f80a6 0xe7c14989708423 0x81c102810d0222) (w 0x1ccc3cf8777060a 0x2b343ea87dd0e72 0x237448b82cd00de 0x23ec460890d11a2)) (q (w 0x102c2798211022a 0x2a740fa8275161e 0x1a4c1078af70616 0x14c0ed81a10cfe) (w 0x83e36f858f0b16 0x23a2108c1490aa1 0x12ac4884733962a 0x102c5248afd12e3))) (q (q (w 0x2aa608a88e89533 0x1b7c0ed84f31532 0x2a6610787010e0a 0x1bbc08a84f3122d) (w 0x83e36f820f1532 0xb5c2718033002d 0x91c17d821f0cf2 0x2a664f2894b037e)) (q (w 0x19ec0e284cd002d 0x2a6440e89e505f6 0x112c2268ac50a62 0xce427984270882) (w 0x19fc0f7830f1296 0x14c4f2858d0b16 0x234219cc3f30342 0x1a3c375481d822a))))) (q (q (q (q (w 0x83c2c7867f0d5a 0xfcc213848f0896 0x101c2bc494b80a6 0x233646689389533) (w 0x1c4439988e11622 0x5c54c85f90ca2 0x252c33d86ed099a 0x102c18582eb05e2)) (q (w 0x163c2c581db0cfe 0xce40d086df0b1a 0x8b4113854b041e 0x121c220826f04ea) (w 0x8bc1f98427091e 0x50c0bc494b80a6 0x1944388837b07ae 0x5c54c8ac58bf2))) (q (q (w 0xbec33982d70dda 0x112c22089e50a96 0xfcc213848f090e 0x73c5624af78d26) (w 0x19ec37684cd002e 0x123c243844b0882 0xbbc34983f3084e 0x9d4137894b15ee)) (q (w 0x89c116822f04ee 0x163c2c6820f0a96 0x19fc0d080530b16 0x1bd408a8732958b) (w 0x1a4c56286ad0df2 0x76c33f840b1296 0x83c19c86df0b16 0x109c225822d0a96)))) (q (q (q (w 0x13cc029822f07e6 0x2c5c59188cc9297 0x1a3c47086eb1622 0x163c2c581db0cfe) (w 0xfcc213848f041e 0x289a466c6df00a6 0x1bb400b8711039e 0xbe417f867305ae)) (q (w 0x162c33f88cd0d26 0xce40d089e50b1e 0x9d4113854b041e 0x121c220894b04de) (w 0xfcc2798427091e 0x14c2466c053045e 0x5c01d84e30306 0xbe417f867905ae))) (q (q (w 0x112c466830b07ba 0x252c27984270882 0x14c4f2827504de 0x152c10783f30342) (w 0x6842a5833903ea 0x28c219cc20f00a6 0x47a213c6970736 0x6c410248cd81c2)) (q (w 0x289e08a89149297 0x28ea562c0531625 0x289257bc3050726 0x289617186b7034e) (w 0xa0c02b806b1445 0x288e2e6863d0872 0x5c588c13502b9 0x296c53784db09be)))))))) (q (q (q (q (q (q (q (w 0x28941a28a231212 0x1e4c3ea884310ba 0x12ac57b879f0e72 0x2b142208493090e) (w 0x22bc38481831222 0x2a8450c890f11d2 0x152c1f982cd022a 0x16342c580530342)) (q (w 0x13cc51386970da2 0x102c0ed86df041e 0x1ce604b80c28b1b 0x217c172865d0d71) (w 0x2b123cac72f0f2a 0x10744b84a2389e6 0x1cbc4068557022a 0x2a7a397c6b910be))) (q (q (w 0x10fc0f787e90e4e 0x23ec460890d0e66 0x1cbc28c8515022a 0xe641ca86ed0d2a) (w 0x102c37a8a970726 0x163c0ed81a10cfe 0x107423c83570dbe 0x45448b4727891e)) (q (w 0x288c20e87270e5f 0x289a393c6df0b1a 0x1b7c393873389e6 0x13cc4744727841e) (w 0x1c9e3938b2510bf 0x1b7c511841d0e5d 0x16362c687270df2 0x47a393c51315c5)))) (q (q (q (w 0x1bc4a5497180de 0x145426189ac944b 0x2b1609a80d294df 0x237257bc3af0dd9) (w 0xce436f858d022a 0x23845134339883a 0x83c36f841d0672 0xce65588816841f)) (q (w 0x13ec029820f1631 0x16364d78556841f 0x11a425c46df877e 0x1dba470c0c5017a) (w 0x1e7e3cf8a2790da 0x572558c7010ca9 0x15c21c4b158272 0x2a2654482e2962f))) (q (q (w 0x19ea591c5cd0d69 0x1ada1a0c341067e 0x1532592c5d506c2 0xcdc1c7499d933a) (w 0x2bde3548af6871f 0x2b6a593c2990781 0x273431b4adb86f2 0x2ca630282890daa)) (q (w 0x2a3e1f98a93151d 0x7d227ec4fd123d 0x2a3c13a86930632 0x7d602981a109fa) (w 0x225427ec115120d 0x13cc10784f7151f 0x2cae27b891e9527 0x163c10781f51525))))) (q (q (q (q (w 0x15da0fac67f0b16 0x83c595458b88da 0x2a4e53382068b1f 0x13ec44a841d09f9) (w 0x83c0fa858f0dee 0xd741e041f59446 0x1bde08a88948b1f 0xb9c511c6610ad5)) (q (w 0x1954233864e9657 0x2cbe584811e965b 0x81a598c06f040e 0x197c2c14b3380de) (w 0xf841568ada966b 0xae41d34b3787ca 0x10e259cc3e107ce 0x2a40624b3b895e))) (q (q (w 0x2cfe2fe86d4967b 0x21c2507ca0f0da9 0x157c2cb4b4190ae 0x58a5a1c67f0b3e) (w 0x286c40f4b45812e 0xf9c12282fe9437 0x2d262658142968f 0x8ca5a5c8151059)) (q (w 0x1b9a5a6c36f06fe 0x2d2c3ee4b4f8a72 0xb540ea82f68fbb 0x12443144b4b8452) (w 0x181c30489de96a3 0x2d5632f858696a7 0x211a4f2c3f313c9 0x20a431b8b5790ae)))) (q (q (q (w 0x2d6e421863a96b3 0x18da5accb590b09 0xabc1f2463792b2 0x2d7e08082fa96bb) (w 0x15aa40fc857103d 0x172c3644b619436 0x2d065a0882896c7 0x262a507c697141d)) (q (w 0x2d961f083e70576 0x209a415c84b1055 0x173435b4827944e 0x2d9e205859a944f) (w 0xbe2410c84b1041 0x2d5c3ec4b698202 0x2d5e21d863d0fb3 0xf925b5c06d095e))) (q (q (w 0xde456d898b04de 0xf9c15c898a96db 0x2a41404b6f87c2 0x2b6c5b6898b055a) (w 0xd0a5b6cb6f06f2 0xc417f4b71826e 0x4dc0ae4b73805e 0x2dde2f186c896eb)) (q (w 0x165a4fac27113e9 0xb544fa4b79809a 0x2dee1f382f905fe 0xbda5bec66f0dc9) (w 0x12bc21d4b7f8cee 0x2e0e33b82fa9703 0x2925c2c2730dc9 0x1ca40014b8788ea)))))) (q (q (q (q (q (w 0x2e26125857a8e53 0x3125c5c06d0875 0x8b41c84b8d814e 0x2e464dd86da971f) (w 0x16125c9c6670d91 0x2bd417d4b958ab6 0x1f0e3e287c295eb 0x58a5cbc4af0c79)) (q (w 0x156c2c34b99806a 0x1a543664b9b8826 0xa7444f4b9d8b96 0x2ac24d4b9f90f2) (w 0x2e8e54f86e49743 0x2d7a414c8571051 0x2a7a42bc19f0346 0xdc41194ba584e6))) (q (q (w 0x157c2c84ba78702 0x25fe4bf89529753 0x2a7a5d5c6970dad 0x2eb637586e70c36) (w 0x1f225d7c3930dcd 0xefa53ac43f14ea 0xaec1f34bb18f86 0x19bc2bd4bb386f2)) (q (w 0x1b9a5dbc6c7176b 0x2ee654f8233075e 0x2dec33985c30d91 0x2dee1be83e105f2) (w 0x1ba637486670dd5 0x1bae01a824f03a9 0x1baa4adc03712b5 0x6840fb46eb833e)))) (q (q (q (w 0xb6e0d182da83ef 0x18aa2e4c5c90d59 0x1714313462b8b8a 0x10961f984248c4f) (w 0x1582214c3f30851 0xfc4204456187ee 0x7e60d081f88813 0x18a21f9c3f30855)) (q (w 0x170c2fa442b8b8a 0x17de2e185f68beb 0x7522fcc5c30bf1 0x67c0e841d5833e) (w 0x75e0cf81d683a3 0x74a0ecc19f03b1 0xcfc06741d3833e 0xcfe0cf89f4819f))) (q (q (w 0x257a314c5c516a1 0x16ec2f046ad81f2 0x177e2dd85de8bc3 0x7aa2eec5bb0bb9) (w 0xfb426341eb8336 0xfa61f48400898f 0x6e2200c3eb0835 0x16f430741b98332)) (q (w 0x183e2de86108837 0x1572306c5bd0c19 0x6640dd455d8b7e 0x6f60cc81bc8377) (w 0x2972308c3071425 0x8c45a5495f8b86 0x284e0c48b6e93eb 0x2d4a52ec29d16d5))))) (q (q (q (q (w 0x6245b64b4b8b7a 0x25ce0cc897296a3 0xa392c7250005 0x1c8c001471b8e36) (w 0x1c8e396802a8007 0x892015c7350055 0x1df4112472d8ef6 0x8963c082248e6b)) (q (w 0x9b23bdc78704d9 0x1eac198426d8f12 0x1e063d683308efb 0x10fa198c7af0661) (w 0x1f8c21f47878fc2 0x1eae3f3843e8f13 0x10fa3d6c7e9087d 0x1fb4242443f8fd6))) (q (q (w 0x1ebe3f784c6890b 0x141a263c7f1098d 0x1ffc28347e18ffa 0x157640c855c8a0f) (w 0x1df2332c8530cc9 0x21b4242477d90da 0x1f8643687e0890b 0x1e02391c8610e45)) (q (w 0x2184283478190c2 0x199643086648a0f 0x1cfa3bdc84b0ef5 0x20543a8473f902a) (w 0x1d863e287608ea3 0x1cb2015c7c50055 0x21643c3472d90b2 0x1c6e42d871a8f0f)))) (q (q (q (w 0x1e2239ac85b0e69 0x21543a1478990b6 0x1d9642a87648e87 0x1f3a3e2c8550f91) (w 0x20f400147c990aa 0x89641e82248007 0x1cf23d5c83d0f55 0x20243a3473d9012)) (q (w 0x1d6640487588e8f 0x20123e7c8090fa1 0x202439247d19012 0x1eb640487ac8e4b) (w 0x1d6a3b4c7b70ed1 0x112400b475b8f6e 0xfd61fa80168893 0x5a1f8c3f1002d))) (q (q (w 0x110c00b43f787ee 0x113e22780168887 0x5a3dbc8cf002d 0x224400b47e391fa) (w 0x5e45680168fcf 0x114a00ac01508a5 0x2c22947e9917e 0x4600884528017)) (q (w 0x1582229c8c50fd1 0x68c0674561834a 0xfde0d283f6819f 0x1eda0cec19d0ab9) (w 0x230c3f1455d9172 0x1f8e44387e68f6f 0x2caa00bc8a7002d 0x2c1fa47e78362))))))) (q (q (q (q (q (q (w 0x13344bc86190022 0x1fae0d8856e8fd3 0x1fb616882cf14b1 0xbec57a803103a9) (w 0x4400a89048fdf 0x15aa3f8c9350016 0x288c17147fd92ae 0x218c3ce881f0fff)) (q (w 0x6c42e686b710d2 0x202612a86ca900b 0xe4417c48158bea 0x206633986a915ea) (w 0x2e5a41ec2d705f5 0xbea425c29f0b9a 0x20543634853838a 0x2156533863c902b))) (q (q (w 0x216603484b10412 0x1b9c37482471749 0x15141d683e507c2 0xa7442c485b8d0a) (w 0x1e64410856a90b3 0x6c440282e30cb2 0x14b436748618b9a 0x22461d583e490db)) (q (w 0x138a453c52d0d95 0x197443048ad87f2 0x17ec36b4805900a 0x218633786950b36) (w 0xf0245fc40b159d 0xe417b48c5868a 0x23f64fa82d5119f 0x21244bcc4ab0c79)))) (q (q (q (w 0xa6c2e683c10f7e 0x15ac32c86b493eb 0x10ea595c95712ca 0x2b4c21d4b538956) (w 0x159c3bc820895a7 0x2a345698ae3102e 0x2dae255806f0536 0x11c45b6c2510be9)) (q (w 0x1b2436582f716df 0x27ba5cbc6670cda 0x27be36786cb0496 0x2e960ef81e514b1) (w 0x7525ddc6a10dcd 0xbdc17c803904a2 0x2ef636786cb0ce6 0x23f616a88fd05f1))) (q (q (w 0x2efe15c82ad0465 0x16125e0c10d1569 0x2f0e2ad85fd03c6 0x2f1625184a9087d) (w 0x1b525e3c0cb0261 0x19cc3664bc98d3a 0x26417e85f51797 0x2f360b186eb012e)) (q (w 0x2f125e7c5cf0c69 0x1e125e8c6311792 0x18c45e286d70d3e 0x78c5ca4631940e) (w 0x155c4e5863c97a7 0x2f5616a8b709397 0x29625ebc303040d 0x81418281b305a6))))) (q (q (q (q (w 0x2f6e14d83c097b3 0x6660cd81990405 0x1a8c29e84cf0e39 0x1c763a9884e8337) (w 0xb5c268c4d101a5 0x22025eec0f1026a 0x2f7e4648935177e 0x15525ebc77917ad)) (q (w 0x20d42f04be1902e 0x4443944be38f5a 0x18c02c872897cb 0x2f9e4cf855080b3) (w 0x6cc0f0810d0e51 0x43402c8209040e 0x2fa63428bba80b3 0x19925f5c5131405))) (q (q (w 0x82410383010aca 0x159623885f48603 0x12545f6c53b0fe1 0x2fbe3428b0f17d2) (w 0x1eca5f8c6a50d95 0x5ea1b5c36b044a 0x95c4ad4bf3814e 0x1b340b184e3179a)) (q (w 0xbf25e6c52d020e 0x14b408381630dd6 0x2fd43398bcc97eb 0x1d160018744979b) (w 0x43401280e90222 0x1de43a9811f0412 0x2fde28b855097eb 0x2925fcc24503a9)))) (q (q (q (w 0x1c7c3bf4bfb88de 0xe541cc871f97ae 0x1f0c1e08359077e 0x2ff608687790332) (w 0x10fa5ffc1e30b0d 0xeb43744c0180b2 0x1663bc80589807 0x10fa38fc39f0e3d)) (q (w 0x43438f8a0700b2 0x155440b880b12fa 0x17442e786050c06 0x24cc463863d0c76) (w 0x2f5a02cc9231206 0x29b4426471f80de 0x24fc2558059180b 0x301e23886ca80b3))) (q (q (w 0x2fbe35088cb17de 0x1b2c23885210fe1 0x10ea604c6a11196 0xfe45ab4c0b8fb2) (w 0x41c36684e30b96 0xeb45f74c0d8a5a 0x1abc5fe88f5134a 0x303e36889031266)) (q (w 0x303c40b884f1395 0x1bc2558c0d116a 0x16626480590d42 0x272e2a1853d0fe1) (w 0x1c9202cc0591225 0x17f42c14c0d81ae 0x159c31e4c0f8ab6 0x1bc255843b0412)))))) (q (q (q (q (q (w 0x293442489231823 0xf043de87bf14ca 0x1641a2837d11ea 0x18d45ce86d480b3) (w 0x19741824b9d8c06 0x30561d683e29827 0x29a25e0c1111781 0x47c2ab83f901aa)) (q (w 0x29a603784ab0876 0x2f44318839f0f09 0x43406e8be48c63 0xc140ff8bd1823e) (w 0x1ea43a982d3073e 0x18c45e288770f0a 0x2fdc2aa82930512 0x2f964818933118e))) (q (q (w 0x138c27785291395 0x10ec08f83f901aa 0x22fc60bc4c900de 0x2f0c318892d0d0e) (w 0x1d4c502897d149a 0xa2440b880b101e 0x240c49988c70526 0xdf40c88bcc8c63)) (q (w 0x244c3188be4917f 0x132445f88b51246 0x23d414e88811226 0x7ec31680590536) (w 0x28fc24884ee8c63 0x1a146048541117f 0x1324318893f134a 0xa6c48988f506fa)))) (q (q (q (w 0xd9a02cc6af00b2 0xcae195872d0f62 0xc9c1d182250f69 0x1ad42e0832a86cf) (w 0xe4c1f1432b8d7a 0x11bc01b84088747 0x41c0b1863189c6 0x1ed62e086b48f63)) (q (w 0xd445e6c69b0d71 0x306634286ec97cb 0x306e1bd84c90f61 0x1d4c526881314d1) (w 0xcac434886310ce 0x248c2e688c705ba 0x132414d82930512 0x35c0888ab48657))) (q (q (w 0x8040d9877f023e 0x1d4c4b28b2b17ca 0xcac5468817101a 0x244c4818933118e) (w 0x16449e89230b9a 0x306a195c2930512 0x144c28e88b50322 0xa6c44088f50656)) (q (w 0x16449e8913053a 0x29a62558ae28657 0x16449e89230b9a 0x12ac5ab4c1b8656) (w 0x41c27183f900de 0x144c28e88b50992 0x24f42e6832b1836 0x16602c89231226))))) (q (q (q (q (w 0xcae12f82610dad 0x47a5abc6f31195 0xc8c17f4c1b81aa 0x307e0c18c14983b) (w 0x116c3c388310bbd 0xcaa610c5bb047a 0x304e12f825d1826 0x1e2a60ac6fd1829)) (q (w 0x30961528c238e5a 0x28fa613c0270add 0x9c08f4c298de2 0x30b62df856a9857) (w 0x6842e2827914c1 0x30c63308586985f 0xc12619c1b30409 0x16ec3da4c3584be))) (q (q (w 0x30de11c86bc8f6b 0xd2c5e64c398bb6 0x30f60c48c149877 0x176422b8ad90d69) (w 0x1d163a280e888af 0x307261fc1831829 0x11c2c34c41834e 0x98412e8b949887)) (q (w 0x311e3a28970988b 0x310a615c0631855 0x2ad43c74c49808a 0x312e1c983048f1f) (w 0x15a2626c6130ca9 0x6cc6134c4f8ab6 0x314624f87e4984f 0x2ad440180d70a3d)))) (q (q (q (w 0x1b2a629c7e50f56 0x1b5262ac2fd0ce6 0x1b622e0c5c10b7a 0x312262bc3970d3e) (w 0x13242714c598ab6 0x15aa62ec3f918b7 0x1bc21c4c5f8ab2 0x155423e86d498c3)) (q (w 0x30b62dd8c2c98c7 0x31962ed82390d6d 0x1ada633c3970775 0x127c21c4c6995b2) (w 0x1d16064874498d7 0x10ea636c03b07e1 0x1cc46324c6f895a 0x17ac0ea4c658bb6))) (q (q (w 0xe240c087b098e3 0x941024c738992 0x31ce2968c7298eb 0x82261bc23d186d) (w 0x1d1263bc1b300c6 0x664103811f008a 0x47c58482088333 0x31e60c887b09613)) (q (w 0x318a63dc0d518b9 0x3546204c7d8cb2 0x138a620c11f0412 0x1b6263fc4c9020e) (w 0x67c6364c818726 0x1d4c3bc819898db 0x321663b81989907 0x3102643c7530ef2))))))))) (q (q (q (q (q (q (q (q (w 0x7ec08d87530ef2 0x322634f86d69883 0x322e1c385eb1195 0x30a646c8fd0465) (w 0x150c259817502ae 0x30a647c0a70022 0x126a648c0ab0966 0x2ac2598615083a)) (q (w 0x1bc44cc4c938a86 0x2eb415d83e2992b 0x325e37e83ad0306 0x298264cc8410c19) (w 0x32543788a3f0c36 0x319e1a58c669937 0x3276142828f0f05 0x30fa64fc6f11915))) (q (q (w 0x443db4c3f86f6 0x328648780150016 0x293e2aa8a4f0875 0x1ef43a68a651909) (w 0x1f0c6334c858782 0x1ee44be86d89947 0x30ac06480e8994b 0x5140378ad3023e)) (q (w 0x1d1c40b875305ba 0x20344b28c3b193a 0x3a646389330aae 0x1d1e1df8a37040d) (w 0x1c9409980dd0299 0x1ae464e86990eb2 0x2594088810d1876 0xd7440b880d0ec2)))) (q (q (q (w 0x155c07488b5194f 0x3a64818933118e 0xc0c3bf8c331569 0x1de45fe81989867) (w 0x2b4c40b83ff0ea6 0x1d1a0ccc06f0aae 0x32ae0ee8ca98732 0x1ee43be810d0261)) (q (w 0x1a6c1ca82d30776 0xd6c3c1477d8696 0x1df464e8cab190a 0x127c3d6843f0eb6) (w 0x316c1fc806f149e 0x146428a88b5020e 0x231c16e85130a3a 0x141a3bec9031266))) (q (q (w 0x4bc0d98c2b1356 0x1eb40868699156a 0x1dfc22b8759093e 0xa3c0748c9d194e) (w 0x240c49988c7050a 0x205c3a9811112ae 0x154440689651876 0x1c7c1df40e98efa)) (q (w 0x154440b87c301d2 0x23d448989230efa 0x1eb46338c9c81d3 0x21dc24f87c317ea) (w 0x4be03789b9149e 0x1bb222bcbe71371 0x1f0c1dd45078cde 0x1f0c4628c408e3f))))) (q (q (q (q (w 0x231626484ee8efb 0x1e0a4d5ca510aad 0xf041cb839d06b2 0x32941dd4a51877e) (w 0x1a7c28f834917cf 0x1e1c4ef8801072e 0x145c63988b49857 0x1d4c60d8c5a9883)) (q (w 0x293c60dc81707f2 0x1146294c738aaa 0x299408f8c77040e 0x147c52887bd0e9a) (w 0x1bc3c387ad1002 0x294662b89de8e9b 0x1b1a629ca611919 0x1fc42f4865308ca))) (q (q (w 0x1b9429d854104e2 0x322c629861b147e 0x232434286a10de2 0x30aa629c93d126a) (w 0x2204620828f050a 0x240c49988c70532 0x24dc629893f127a 0x29946004c2b83f6)) (q (w 0xefc43b87bd140e 0x116424f8c2b0efa 0x24cc463851318e6 0xe6c03789231206) (w 0xc8c629893f11ea 0x30060fd89370236 0xdac64e80dd0e49 0xa1414789b90d3e)))) (q (q (q (w 0xeec0868111023e 0x1f0c3a9877d12fa 0x30042a888171016 0xc8c629893f0736) (w 0x7ec16e811b00de 0x244c4818933118e 0x3a447a8059126e 0x1df6586811e81d3)) (q (w 0xefa586c97d0db5 0x14943f84b919722 0x1a943664c018a5e 0x147461f88b49857) (w 0x1bf41d38bac987f 0x314e41382069883 0x184c49681e317a6 0x196435d4c578bf6))) (q (q (w 0x8f411b82390ad6 0x20b263bc96512ae 0x2f4c2568c858aa6 0xf8c49681891102) (w 0x1ba41bc85fb0c26 0x30fc2a283ad1882 0x248c49a88c90506 0x30fe49b86fd0d0a)) (q (w 0xaec15783a71745 0x15146014ba38dfa 0x1bc4918c3f18ae 0x2fba601c9370dfa) (w 0x24f41be8c8b074e 0x232449f86fd1806 0x16449b8913126a 0x60c3d84bef81d2)))))) (q (q (q (q (q (w 0xffc21b4c0386f6 0x4442778ab50816 0x2bcc1024c3f821a 0x2bce2ad81e30ada) (w 0x1ec425681911101 0x22d42648c7306f6 0x30ca62bc5130a3a 0x4342ed826b073e)) (q (w 0x44435a86d512a6 0x202c3bc896512fa 0x315c2a88817101a 0x240c49988c70d2e) (w 0x1bc49180e91226 0x1f6c61f4bef97de 0x1f9421f8bd10e9e 0xf8c0c188b50a36))) (q (q (w 0x1a944c58233055e 0x1b2c2f586670ce2 0x231c46485130d9e 0x1bc48189351266) (w 0x14a43f84c338e0e 0x1a8c2da8615187f 0x1b2436786570ca6 0x6241f1898b0bd6)) (q (w 0x145c0c188b48b6b 0x272c4c58c3307c6 0x1a8c2f487f108f2 0x1b3c2f58233055e) (w 0x1c1c28986cb0d4a 0x30ce48988c9126a 0x69c62bc1e30409 0x19b434382fd125a)))) (q (q (q (w 0x10e406a840b182e 0x1d4c3bc8a4d023e 0x1bc2a78817101e 0x220416285b4982f) (w 0x30cc60b849d095a 0x2fbc49e837d0e0e 0x248c49a88c903f6 0x3a402c89371226)) (q (w 0xb140c483e280b3 0x16d62fd86d481d3 0x165c2c882790465 0x1b2c2f5866f0d4a) (w 0x1a943644bef8d9e 0x30ce2798058982f 0x1b22646c6170b31 0x32b61198a610bd6))) (q (q (w 0x26f2657c3f9086d 0x2c2044cb18d2e 0x1b8c33785929967 0x32d62d186f50c26) (w 0x83c371866f0b21 0x1bd42d18cb50c26 0x32de3d4882e996b 0x17ec1658b95060a)) (q (w 0x2eb265cc6e30cf6 0xe1456e8cbb8762 0x14741ae8a30997b 0x2a5654a83ba9463) (w 0xc02655c2851955 0x198c1698779193a 0x281c52b887710de 0x2bf424f87e50d3a))))) (q (q (q (q (w 0xffc1fd8bc10e4a 0xc061cd8111021a 0x255c2b681ad17b1 0x21bc33087a90ef2) (w 0x2f6636c8a5710ee 0x28b457c823913bd 0x2f6432e869f0d3a 0xc0457e849f094a)) (q (w 0x32ac1cd810d0222 0x47c1088c4695fb 0x1d4c40983bb021a 0x2f6643b88750f86) (w 0x1f9423f849f14a5 0x2f045ec8a070db6 0x2f661cd83ff07f6 0x204c4ef8bf706d5))) (q (q (w 0x1b6c1198875064a 0x19542f585fb0c2e 0xefc11c82830cae 0xb4c52b436b8776) (w 0x27243b74c478d3e 0x2c36586880a9393 0x154265fc8770db5 0x314c2c34cc1935e)) (q (w 0x232a629c55b03c6 0x173431e4cc38dde 0x29344248c10998b 0x30463de87bf14ca) (w 0x1542663cbd7077d 0x1f0c6634cc98a26 0x331e14d8555102e 0x12e2665c4910dd9)))) (q (q (q (w 0x9f456d4ccd890e 0x6245098b51166e 0x333e28e855096a3 0xaee15d82af0465) (w 0x33460d1819f05ed 0xbea669cc8b074d 0xaec1ef4cd58ce6 0x1f363e6840099af)) (q (w 0x155266cc40b09dd 0x337608f8cdb929a 0x2fd631e8bf5109d 0x1b9266fc69712d1) (w 0x5a670c9bd0d2a 0xbfa00bc1070212 0x1a5c22b4ce386f6 0x33961ae89f488af))) (q (q (w 0x339e17e86eb02b1 0xf02674c6990d69 0x2b7e1ad85d515be 0x5a4c8c9910781) (w 0x9e458f401781ea 0x1582675c5970b22 0x1dcc10345618b8e 0x1b7636e867a8b8f)) (q (w 0xbe2676c1e30e8d 0x9f431348cf919e 0x2fa65f48a3f19df 0x2d8a678cc071985) (w 0x267c36a4b63868a 0x1a5c36a4cf38aa2 0x2d865b086bc99eb 0x2a7c11983af0dc9))))))) (q (q (q (q (q (q (w 0x320a67bc2bd0562 0x6641ff88170a3a 0x6660378a4f0aaa 0x322c58783b1058d) (w 0x21f42568199122a 0x3284596828319ee 0x32d430985470a7e 0x230c48781fb05ba)) (q (w 0x1bd433e890d11f6 0x186454d42c791d2 0x14ac2918ca10966 0xac455c4a9b921e) (w 0x2b741c2867b0dc2 0x6043d882eb197a 0x1b8604c816285d7 0x41c0c08cbd0fd2))) (q (q (w 0x186c37247e98996 0x58c0ad8add02e2 0x1fa42a38ca10132 0x2a6c17586710996) (w 0x230c4878181020e 0x1fa65d78cb885d7 0x154440b8ca717f9 0xa640cc4a9b8a3a)) (q (w 0x22bc175887d095a 0x230416e89151536 0x19f4349890d11f6 0x30cc48480590dea) (w 0x1fa426a8c9a8333 0x14a44bd42eb8d42 0x14fc65084d58bd2 0x78c0cc82eb0a8e)))) (q (q (q (w 0x1bd4163890b0ac2 0x242447488c3121e 0x66661980590cfa 0xb1e31e8bd7109d) (w 0x66448884ab198d 0x666619806f11d2 0x30442e682c7077d 0x244448a84ab0536)) (q (w 0xb1e03786f50dde 0xbe433986790fd1 0x2a406142eb997a 0x2b740c087e98562) (w 0x69c25682ff10fa 0x11bc2318af3149e 0x2ebe461890f07f2 0x2ff630d83b10dc9))) (q (q (w 0x19c433c82f915ba 0x32842958baf09c6 0x41c17585470a7e 0x19f4461890f0d22) (w 0xbae2d1890b03c6 0x22ba5d7c3f915e5 0x230448a8a9b05d6 0xb1c037890d11f6)) (q (w 0x1642d1856111d2 0xbae61989090332 0xebc661863f0dc9 0x1a845fe8cad14c2) (w 0x19f4461890f05d6 0x24244748199058e 0x213a0ccc0591866 0x1734672863d190e))))) (q (q (q (q (w 0xbae14d84ab00de 0xd1417589991229 0x2dac60885130782 0xb1c0cc89110536) (w 0x23a447d805905ba 0xbe20cccc331212 0x4ba163c10715ba 0x146434b839b1462)) (q (w 0x2f62097c4570a2a 0xb74097830103c2 0x1bc48688fb1182 0x23a40cc89171212) (w 0xa3c3a6412f9866 0x204c5038a510aa2 0xdac3dc87c112fa 0x293c24e849f094a))) (q (q (w 0x78c0f0890b17b2 0x2304461890f15fa 0x32ac48a890d11f6 0x1c041cd890900de) (w 0x16416e812f122a 0x30cc4748199122e 0x242c0f18afc825f 0x230402c812f0b46)) (q (w 0x2424037890d11f6 0x30cc4748199122e 0xa6c6088944825f 0x66448b812f1222) (w 0x4be61988e91212 0xbf20ccc0a70179 0xbf2175c6eb0cf2 0x2bc440b430189c2)))) (q (q (q (w 0x2b4c2a88cdf0ace 0x147460188ae86d7 0x2424256836b0a26 0x21f40348c33025e) (w 0x1a0448581e316a2 0x243c349866b0cfe 0x4bc1858c331186 0x2ebc271445780b2)) (q (w 0xbe417f8679034e 0x1474457837b020e 0x186c670463f8a26 0x1d361ef834515b6) (w 0xeb43a686471745 0xc2c461890f0cfa 0x2d4443e474d8e12 0x245c1b584ad1537))) (q (q (w 0x1c24461890f0e9a 0x242c037863f03c6 0x335a1b5c30b0b46 0xdac22b463f91fa) (w 0x30cc09787091212 0x31c417b436b80b2 0x199c33686c9119e 0xc143cf820488af)) (q (w 0xbe417f82cb034e 0x242c03784dd03c6 0xe4c22b86930b46 0x24541be8bbd0c7e) (w 0x243c0fd870906d6 0x4bc1858c331186 0x19e463c436b80b2 0x41c14e82f910fa)))))) (q (q (q (q (q (w 0x14744578bf506f6 0x1bc2558cdf0a26 0xc2c47d88c105ba 0x24442e68059025e) (w 0x245c619890906d6 0x30cc02c812f0df2 0x21640c8887c88af 0xbfc33c81a70f62)) (q (w 0x22bc1bd810705f2 0x4bc18585130a3a 0xdac48885cd00b2 0x2a6a31fcc331212) (w 0x243c31f8a69053a 0x164097830b1186 0x24241b589110b9a 0x100222bc4571866))) (q (q (w 0x2f4423c81110fa6 0x205c4578ca10ea6 0x14b429485211356 0x1bc2558a8d0afe) (w 0x23ec46081fb0b66 0x2ef434985131222 0x2454382837d172e 0x4bc185836b08ae)) (q (w 0x1660fd80591866 0x15a2097c06b18dd 0x10221b5c3fb0bb2 0x16c200445788da) (w 0xa8a2ecc43b0866 0x79c182463f9846 0x2f043bf474d8732 0x11f423d85828fa7)))) (q (q (q (w 0x102c21948cf8aaa 0x20e641c841a94d3 0xb6062802d0185 0x161254dc2950781) (w 0x7d42c94af18bf6 0x7d633e86d10b22 0x155257ec3570d6d 0x15cc2714b6b895a)) (q (w 0x17f434b8980975f 0xe9c1bc8b469303 0x178c3634b478dfe 0x12bc605884a97a3) (w 0x1a0c3098ba297b3 0x2de60258b789747 0x2d5a5fac5cb0ad1 0x186c5d383df0c86))) (q (q (w 0x29c44374643961e 0x14741b189530d2e 0x302e3798b0e9807 0x18f2608c0a902e5) (w 0x12c45714c238962 0x103c2c14c33853e 0x27042ab4c6f8bfe 0xe9c1f04c718c76)) (q (w 0x1bf44db4c799766 0x2a0e54186bc9907 0x1b32643c097018d 0x1a7c4ef4c8b8be2) (w 0x1b6c36c847f0c0a 0x326e4b0897d09d2 0x1622653c4cb09c5 0x2d544a14cab939e))))) (q (q (q (q (w 0x179c0e6857696ab 0x32e633f8692995b 0x19fc65ec5a30d25 0x1644107859299af) (w 0x33962af857699c3 0x1bd467bc5a90d25 0x3dc03c812899f3 0x167c2af857499f7)) (q (w 0x33da67fc5cb19fb 0x334c3214d018e02 0xdbc5df8aa28c87 0xe0c296898e86df) (w 0x291e523855099a7 0x19fc2cf855f19c1 0x19fc2cf86929a07 0x341e30186d49a0b))) (q (q (w 0x180c20684810909 0x160a240c97d12c2 0x26246804485934e 0x273431a49a78bc6) (w 0xdbe1b78a12939b 0xf8437482731699 0x34265518183075a 0xf72685c67d1775)) (q (w 0x10e2686c189177e 0x2d0436b4d0f8faa 0x34462ad856a9683 0x174c54689670d79) (w 0x30dc1e04d138a32 0x19ea68ac35b186f 0xd5c4024d178abe 0xbe416b8c6c9a33)))) (q (q (q (w 0x223a68dc4e305fe 0x186c3744d1d89f6 0x348613f817a9a3f 0x2cc0bd4d238dd2) (w 0x1a0c30986e29a4b 0x34a612881d09a4f 0x1b2a695c3830d9d 0x14dc6924d2d8706)) (q (w 0x34962a386e88a6f 0x14b43664d2f8c32 0x1a841c086c89a63 0x1a845fe4d338be2) (w 0x34de0c383e09a6b 0xbe268ec1151a39 0x1bbc6854d398616 0x34ee27d89029a17))) (q (q (w 0x34f63cc88210ad9 0xefa69fc2b71659 0x1a5c4dc4d418532 0x351623685f49a87) (w 0x18d26a3c5e30aed 0x7426a4c56912b2 0x347447d4d4b8be6 0xbc42bb4d1d89e6)) (q (w 0x1b8c67786e69a9b 0xb926a7c67d19df 0x107c2774d51859a 0x354e4c583dc883f) (w 0x240a6aac5cb1a61 0x178c60b4d1d9a3a 0x355e1388652982f 0x15e26acc2570bed)))))))) (q (q (q (q (q (q (q (w 0x2640af4d5b8abe 0x357e12a85f69abb 0x18ea6b0ca4d0f79 0x1ea465f4d638536) (w 0x35964d086da997f 0x359e336868b05f1 0x31a524c1e31491 0x1a4a6b4c4b70132)) (q (w 0x60c0ae4d6b8616 0x34d63788d349adb 0x18fe48088bd0c7d 0x339245ec61d0c9d) (w 0xd545154901838e 0x15e469485749adf 0x178c37886c69a53 0x1c043494d718d42))) (q (q (w 0x35d61c98bb09ae7 0xbea6bbc5a31ae5 0xd0a6bcc1c701da 0x137c2bc4d7b827a) (w 0x35fe1ab83ba9afb 0x2b745eac3af17a9 0xaf41588233153e 0x360e139842a9b03)) (q (w 0x193a4e3c2a7138d 0x1b3c1bb86170556 0x7bc155821c9b0b 0x362634185909b0f) (w 0x362e1cf83a113bd 0x9346c6c03b03a1 0x36462bb8d8f8aea 0x178c4e986c70cde)))) (q (q (q (w 0x62c42d4d938e02 0x1c1c367418b8dfe 0xddc615485b8706 0x543f14c2b8466) (w 0x227644e800b0022 0x1cae26680f50e55 0x8ca6cac33b0285 0x1b1c12a8d978666)) (q (w 0xbc10a4d998d96 0x1fb4172402f8072 0x36566ca81748fdb 0x287e34b8363143d) (w 0x15ea6cdc3610d71 0x4643924d9d8be6 0x90435e4d9f8f06 0x9fc24c86269b43))) (q (q (w 0xd846d082e29b47 0x15aa6d0c96513ee 0x6140944da58b9a 0x14741ae89bc9b4f) (w 0x230627988c09b53 0x214a442c4fb1109 0x172c2b548538212 0x36b6034811e9b57)) (q (w 0xbea5bdc10116f5 0x4544604daf8cf2 0x7343904885910a 0x184c3418b0e9183) (w 0x221644288c69b63 0x18ea463c0050811 0x1e8c36b4a6794ce 0x36d637a86929b67))))) (q (q (q (q (w 0x19c42774db78b5e 0x1a5c59f4db98dda 0x36f637c8d6a9b77 0x155a6dfc4ab0c75) (w 0x12b42ab4dc18a3a 0x32360f78c8c9b87 0x282a6a9c1871aa5 0xe9c5ae4dc58202)) (q (w 0x2d7663c8bb315b6 0x164c5d9c4911625 0x371e30981f498f3 0x280a6e4c79d05c5) (w 0x95c2fa4a03868a 0x136c67e4dcb88ea 0x373e33884e29b9b 0x34da282c5050ee1))) (q (q (w 0x186c5d34d378626 0x11ec32d84e89ba3 0x1bd465e4dd398c6 0x371e2d18dc6997b) (w 0x193c32b848b0c55 0x4e42e4867a9bab 0x223a2e4c341019e 0xfbc0ce488f9a76)) (q (w 0x34ee23a8d58833b 0x36c2699c6f31a65 0x19f46de4d598de2 0x32f63418cbc9b63) (w 0x32d261ec2c51879 0x19fc6704cb58d06 0x36f633f8d1699c3 0x361a4d3c701134d)))) (q (q (q (w 0xc346bc4d878b4a 0x32362d28c8c861b 0x308240cc6a11031 0x1a846784c218c66) (w 0x2f8e2dd8be299e3 0x2d725f4c68517d1 0x199c4304b5d8dfa 0x319611b8c6490c3)) (q (w 0x190a56fc29715bd 0x16946c246438dfa 0x323e0c08c8e9af3 0x21e04380050111) (w 0x22625f84410979 0x12f62ca86690b31 0xc3225fc67d19f1 0x1bbc678430d85ae))) (q (q (w 0x16662d48d928b2b 0x57a240c4a10901 0x3032678c46b08de 0x2eba606c88501ba) (w 0x1b2c3678c550ce2 0x2ebe08383890a5a 0x19c4271803b08ad 0xe244f68c550d9e)) (q (w 0x29524f6c52d020e 0x372c0b14a5580de 0x296267cc6cf18ab 0x97c19380c91892) (w 0x28bc10182e705c6 0xb343d487790f3a 0xb8a52cc88503c6 0x1e7452c82030472)))))) (q (q (q (q (q (w 0x29660f182cd0ef2 0x311413589c90405 0x1c924e4cbd303c6 0x15b40138c490192) (w 0x1dc44fb895705ce 0x6c42ad8d1d059a 0x741734c45910a 0x3474166879d14b2)) (q (w 0x2094217856c94b3 0x31141028a5994b2 0x156c0f185870f06 0x16f40d882cd1392) (w 0x29624e4c88517a6 0x161c1028bd30b7a 0xb9a2c3c55b03c6 0x18546704a59836e))) (q (q (w 0x31162d78d7297a7 0x217a624c46d0d9d 0x361627d888d022a 0x1e3a69ecd3d05cd) (w 0x18fe44282a30c7e 0xca619383290609 0x97c3c7cad70b09 0x17345414ad784c2)) (q (w 0x1dc1fa4d938956 0x67c33c80310fde 0x160e20985828fdf 0xe1c3674dd78ab6) (w 0x2cac4064dd98bd6 0x13ba6edc5cd151a 0x183a267c685099e 0x8dc0de4ddd84ce)))) (q (q (q (w 0x6f63b181bc9bbf 0xc24080807d1415 0x151c29f87f09bc3 0x271c13c82149bc7) (w 0x138a2e2c5c515b6 0x113c1f885318a62 0x1dc5054de58886 0xbec0d186791bca)) (q (w 0xc24080830d038e 0xc361bd837d1bc2 0x11342e184bb0ca5 0x7b42d88adb088e) (w 0xf5c10a821f03e2 0x4a42e2819307a6 0x19e416b8de500ee 0xc2408082fb0346))) (q (q (w 0xdb41be84fb1bc2 0x13ec49a43d386f6 0x109621280548b87 0x37922e2c3091b89) (w 0x1fbe0cf81010fde 0x12f2298c4090a61 0x364c4914a0b8c42 0xdf41a28937127a)) (q (w 0x19442a48d209b8b 0x11946e28d218dfa 0xc241f2851308e2 0xdec45a4de58882) (w 0x379c28e893c9bcf 0x11b42318d211b8a 0x14c42208de509c6 0x1cac09f898b07ca))))) (q (q (q (q (w 0x84c03b87ef099a 0x2b6c4e385c50246 0xc341e9819f0b86 0xde41be836d06f6) (w 0x13d46f083090202 0x1884376412389f6 0x8bc1538d52861b 0x48c17f81bf19a2)) (q (w 0x8ca117c3090202 0xb54668822f126a 0xc2417f81bf05f2 0x48e27d81010246) (w 0x2472117c731144d 0x48e09183d389f6 0x18ea298c6ef147d 0x341a2e1c25d04ce))) (q (q (w 0x255c3f345c58cb6 0x18ec11e8be28e63 0x268459f47ef8c6a 0x9ec1298d9697c7) (w 0x5dc134815b02ba 0x117c2e889de84a7 0x9ee442856d0ad6 0x154233ac67509c5)) (q (w 0x2aea22cc55508b2 0x22145a54abb910a 0x2e964428ba49697 0xa38bc8850e2d) (w 0x221438d4003910a 0x1ca644287288e37 0x1c9255ac8851569 0x22143c14725910a)))) (q (q (q (w 0x1e1644287848f07 0x1cb23bfc8850efd 0x221439a472d910a 0x89644282248e6b) (w 0x277a528c88514a1 0x221464e49df910a 0x30964428c24993b 0xd9a3a2c8850e89)) (q (w 0x22145e04367910a 0x1f4e44287d29783 0x362a64dc8851935 0x22143f64d21910a) (w 0x22164428d9e8fdb 0x277a6c5c49d0cad 0x13cc4684d97893e 0x228427a89129b3f))) (q (q (w 0x13cc27d88929b8b 0x15a26f2cdc51bc3 0x13ec44f4de787f6 0x1c943b681ea9bd3) (w 0x1eae3d588028edb 0x2342401c7250f05 0x21da6f5c9090362 0x1c943b3471f8e3e)) (q (w 0x19f42984ded8376 0x37be2558a108a63 0x37c633e867f1261 0x32726f9c729087d) (w 0x37d61dd83c1072a 0x37de24f840d0865 0x2eec28484951139 0x266c23886f31816))))))) (q (q (q (q (q (q (w 0x22726fcc37d16ae 0x19f44504dfb8a42 0x28ba6fcc3ad1bf2 0x79c30483a11b66) (w 0x5840b481629b67 0x31262358c4882d3 0xb346fec1b105cd 0x37446054dff936a)) (q (w 0x87401882169ba3 0x380e33986c69c03 0x381612b825502c5 0x12f4563c1a1158d) (w 0x3460688b489c0f 0xb8c17280251bd9 0x95412583e29693 0x89c116838c84ab))) (q (q (w 0x38260ed8b669bdb 0x22742798115121d 0x1134223845109f6 0x113658f859a888f) (w 0x164a228c04d1625 0x6c4104490f8b3a 0x111e22389349c17 0x24d62c980530b21)) (q (w 0x28ba706c42309dd 0x4646f94e0f83c6 0x1a5c4bb4e11822e 0x38562ea89de9c27) (w 0x385e37c867d0dc9 0xb8c1cf82431391 0x258c4fb82cd1c1e 0x255c2b5876f140a)))) (q (q (q (w 0x38662ad81b10ee2 0x1dd470dc06f0411 0x38641014e1d8f32 0x10ca70fc1b103c6) (w 0x28cc1044e218826 0x82451982e29c47 0x1b92519c1b1059a 0x36342ba4e258d06)) (q (w 0x101c01e4e278aee 0x1a0c6054e298122 0x38b601281b89c57 0x1e12717c4c309d1) (w 0x250a718c34706a6 0x38ce4b0897d12aa 0x1dda4d9c9b30771 0x1d1a71ac20914da))) (q (q (w 0xd6c4ef474780de 0x104c5aa4e378696 0x6e43b2877e96ab 0x30c661883049c73) (w 0x29226e4cdc910ed 0x2ec44274e3b8826 0x19b417b4bb19b7e 0x25845028b549c7b)) (q (w 0x390602984289c7f 0xf02721c60113bd 0x209c5ca4e4585be 0x204c5404e4794fa) (w 0x17f467a88751c93 0x196450285829c97 0x12ac2aa8be31016 0x14545a54e4d8bfa))))) (q (q (q (q (w 0x393e0d382e89697 0x39464a1865f0b05 0x33d443887f51052 0x15a457684329ca7) (w 0x395666083c095db 0x395e2e885cf13bd 0x2cfa3bec77d0781 0x20a42c14a4b9496)) (q (w 0x2cfc52588710cbe 0xb8a2c1c4130bfa 0x6c417149a99352 0x33b61cd8cec9497) (w 0x39661e08a370411 0x2a3272dc8131519 0x26c41e043398672 0x397e02884289cbb))) (q (q (w 0x36962ad81b11b49 0xb92730c0651781 0xe4c5034e63868a 0x399e06c8df29ccb) (w 0xc12734c2cf05c5 0x181c36a4e6b85a6 0x39be2058c609cdb 0x38ba738cc651005)) (q (w 0x3244014e2f8826 0x1cb44184e73804a 0x6b414782089063 0x1294535843a9ceb) (w 0x16c38d878c94d7 0x10ea73bc2a300ca 0x78455a4e7980de 0xa6c1dc4e7b8efe)))) (q (q (q (w 0x39fe2628ab49cfb 0x15442aa85151789 0x3a0e1d683de9d03 0x3a1608781130e51) (w 0x3a1e34d834f0d6d 0x18143bf4e8993be 0xd6c14b83b89d17 0x18ec11e86349d1b)) (q (w 0x3a4623086349d1f 0x1daa749c3fb0865 0x1e0a74ac1eb0e6a 0x289a74bc39d072e) (w 0x289e5a4877f0d36 0x2cfc74cc6590b09 0x78c71f4b3f8bfa 0x3a7608c8ab49d37))) (q (q (w 0x39638b874101c9 0xee451781fd05c5 0x7f63e187a90f3a 0x1ca23a0c2430c79) (w 0x176c35b4e9f8232 0x3a8e03482089d43 0x81a752c69b0d6d 0x5ca6efc2051bbe)) (q (w 0xa7c31e4ea7826e 0xda411287b29d53 0x325c1bf8bac844b 0x1ece206843e86d3) (w 0x2eb61a981b505d1 0x3a9264bc35b1d41 0x37e44524ea18696 0x31d26fcc88b1146)))))) (q (q (q (q (q (w 0x941044c75803a 0x11fc31a4ea5803a 0x1a7421f447b88f6 0x3aae36d86d908fe) (w 0x6c416681a912e5 0x3ab6053805492e7 0x3abe34f83270db1 0x1674309855f1b11)) (q (w 0x104c3d6819c9d63 0xa243bf419d881a 0xd3c7344eb38526 0x3ad618482fe9cd3) (w 0x274c1a28e4f176d 0x12643764bb78bc6 0xd7c1744e4f82f6 0x184c7124eb78352))) (q (q (w 0x157c309890e9d73 0x17421b490f8d06 0x78c2c44ebb882a 0x236046814a9d7b) (w 0x15d275fc66f0ae9 0x2d1c1f04ec18b3a 0x6562238309032a 0x3b020a4c1490775)) (q (w 0x111c1d34b478abe 0x8ce2238232874f 0x2a8a4c5c4471315 0x111c55c4aa3888e) (w 0xdde22383769573 0x296a56ec44715b9 0x111c56d4a5b888e 0x2d362238b4c95b7)))) (q (q (q (w 0xcfa5b2c44716c9 0x111c509433f888e 0x2e9e2238ba69427 0x2ee2530c44714c1) (w 0x111c59b4bb9888e 0x2e223800a966f 0x27ba59cc4471671 0x111c5df49ef888e)) (q (w 0x462238010977f 0x2fba00ac4470029 0x111c6474bef888e 0x31062238c40991f) (w 0xb1a659c4471965 0x111c32142c7888e 0x2d462238b508c87 0x2d7215dc4470575))) (q (q (w 0x111c5d14b5d888e 0x34362238d0c9747 0x34221b7c44706dd 0x111c6cc4d09888e) (w 0x271e22389c69b33 0x36026bcc4471af1 0x111c6154d81888e 0x94e22382529857)) (q (w 0x381a6a9c4471aa5 0x111c5634e07888e 0x111e2238dd0958f 0x1e0a6e8c29b0c79) (w 0xa0c1f24ec18732 0x11d470285f49d87 0x58c64a8ec58d9a 0x3b1676281629d8f))))) (q (q (q (q (w 0x3b1e1c486a11d8d 0xe9a764c0f902fe 0xacc1d34ecb86f2 0x10e2766c3e107ce) (w 0x271c1ee40418082 0x542ae4ecf9316 0x271c1f2455d8016 0xe041b883a71da3)) (q (w 0x2ee2766c6f31d9a 0xec468f4ed397fa 0xbe476aca611a3f 0x1a8464f8ed30cda) (w 0x3b5e1d882329da7 0x36560578d9502f5 0xb8a76cc0910079 0x16846ad4edb8cba))) (q (q (w 0x2d2411b83b89ab7 0xd4c3c14edd85c6 0x3b6c35c4edf868e 0x3b4e3788ed29dc3) (w 0x3b8e0d1819f05f5 0xebc3748da302f5 0x3b965dc82330d06 0x1ba2691c3b11a45)) (q (w 0x127458b4ee78762 0x1a0c1d8830c962f 0x3b966918ee4861b 0x3b563788ed51929) (w 0x2f26adc1c71ab5 0xadc1194ee98152 0x4dc1194eeb8556 0xddc0b1815d012e)))) (q (q (q (w 0x3bbe3b181ba9ddb 0x1b8a6fccdf91119 0x9343674ef18922 0x94e09a82529de7) (w 0xb8a77aca610d95 0x157277bc353036a 0x180431d455d8022 0x3b3e09b8ece9df3)) (q (w 0xafc0514efb82ba 0x3bec0ac83dd08e6 0x262a767cecf1316 0x34dc1f38efb8566) (w 0x3bf630286d69a6f 0xb8a129c01304a5 0x178c75f4eff8482 0x3c065e885ab1d7f))) (q (q (w 0x2d32781c2bb07c5 0x31e42cb4f05854e 0x18a42c94c798b4e 0x3c262588c709e0f) (w 0x3c2e2d782ab1c01 0x8724ccc6ef1331 0x169c65c4f0d88a2 0x3c3e0e187209973)) (q (w 0x3b3a788c06b1101 0x120e1bd89510906 0x2f52767c6170b25 0x50a5eac233153e) (w 0x10346874f138a7e 0x17c41194f158902 0x3c66138817a9e2f 0x7d256ccad91645)))))))))) (q (q (q (q (q (q (w 0x17da78dc5a70c42 0xbfa78ec57708da 0x213a07cc0f915ba 0x17d46614f1f8f86) (w 0x17345764cc38b2a 0x96c1194f218956 0x19f437789fe9e47 0xb540df82329e4b)) (q (w 0x2b74793c2f905fe 0x18040f385849e53 0x38562e98e149e57 0x2e02796cb7918f1) (w 0x3cbe423806b149a 0x1db2798c2670dad 0x12f44964f338b86 0x3cde14683be9e6b))) (q (q (w 0x2ee279cc6250dd9 0x12745344cbb9976 0x36de33e8db694d3 0x1bb279dc5fb0979) (w 0x37ca79ec17b1b46 0x1e7476e4f3f882a 0x26bc1e04edd8f86 0x2d045ca4f418aae)) (q (w 0x3d0e0d38d109683 0x17727a2cedd10ed 0x26744a148319062 0xfe467f499d8956) (w 0x19642424cff8c6a 0x17f42c184131286 0x3d1e2588556890b 0x1df255ec3af1579)))) (q (q (q (w 0x56a3bec06b053e 0x16b43494f498272 0x63c5a683e69e97 0x362e2e58d8a9e9b) (w 0x3cea63cc67f18f1 0x7c21b4f3b8816 0x3d3e14f83be803f 0x3127a8c7370771)) (q (w 0x26c47a74f538156 0xa5c1e04f558962 0xe541cc88029eaf 0x3d6e589859a9eb3) (w 0x3b02611c29f1845 0xec45874ec1872a 0x3b427aec6830c42 0x34dc1c083711316))) (q (q (w 0x3d144dc4d37830e 0x2f444e98695068a 0x892768c39b059a 0xddc5f7423f847e) (w 0x301431a4f45991a 0x2a8c77d83e09ebf 0x16d46704efb8306 0x3d8650285868b6b)) (q (w 0x27ba4b9c1af12e5 0x188c44e4f6384e2 0x1445894f658466 0x125424c8a769ecf) (w 0x12b45c54f698c46 0x206c3bc8f609ed7 0x156c0d8856b104a 0x3db669983a69ec3))))) (q (q (q (q (w 0x1b45664f6f8dce 0x1b9424a8bba9ee3 0x2ecc6754f738d42 0x3dd64248dbe9767) (w 0x1f9e1748a030fcd 0x262a501c5eb074d 0x3dde36483df0bd6 0x3de66ac8a031195)) (q (w 0x8ca7bdcb710575 0x18144ef4f7d815a 0x3564501864e9eff 0x872501cba30c26) (w 0x38aa500ca01138e 0x18842c94e2b8c42 0x3c1e78385969f03 0x2e9c1c083a71c55))) (q (q (w 0x3c0e4c58f029c57 0xaea7c1caeb05d1 0x2b1c7c04f85982e 0x195a7c0c6830466) (w 0x114c1194f878bd2 0x1a9467086170c2a 0x17a42f5866f0d46 0x3e2e2f582329f13)) (q (w 0x2cf27c6c3af0465 0x102c5214b3d8562 0x4e405087f09487 0x193a7c7c15d02c6) (w 0x2c141734f9184de 0x3e4613c8f909f27 0x28b41dd89bb1609 0x36445bb4f958736)))) (q (q (q (w 0x1c042f186670cd2 0x140e84d918b52 0x389c12285769f2f 0x3e6e4be86d49f33) (w 0x3e6a76bc3af1dad 0x16746724f9b8bf6 0x19bc34a85b499cb 0x3e763138b0e8b6b)) (q (w 0x277a31bc6371a21 0x3c5a7cfc47904b6 0x340c44c4f178d4a 0x389a7d0c5fb0bfa) (w 0x29fa7d1c6c70cde 0x1c9476f81dd13ae 0x33724ebc39b0536 0x3d741bb4fa580de))) (q (q (w 0x3c5c3674fa78d96 0x3e7278bc3770d96 0x12ac7d24f9d9ee6 0x3eae2e58dd09f53) (w 0x1c824f3c69513cd 0x3742779c5f11de6 0x180c5ad495992b2 0x3b7a5adc4a10902)) (q (w 0x2aac5a94fad851a 0x3ebe00e8ea51557 0xb8a721c5ff1c85 0x3dc57f4fb18352) (w 0x2bfe4248dd081ef 0xb341cd89b305c9 0x3ed603989049f67 0x2cc056827f1eb5)))))) (q (q (q (q (w 0xde01b8bfa9eb7 0x2f52267c53b099d 0x3b8c7944bd595ba 0x34de1898d3697f7) (w 0x3c9a501c6fd1405 0x168c7c44ee399a2 0x65637f81949e4f 0x36520cec3ef0339)) (q (w 0xc1c24143ef801a 0x1bfe30f8f688907 0x395a6cac5bb1c29 0x16f47214e158b76) (w 0x395e13b8f5a9c87 0xda256bc1e715ad 0x128478a4369875a 0x161e0d885869e2b))) (q (q (w 0x2aea755c3eb1d55 0x16947a24abb8b82 0x9ee616827a9e53 0x115a616c38913c1) (w 0x138c2b98d1b000a 0xbe433986cd0cf2 0xe2408382ff0a5a 0x27b65d789ec9e8b)) (q (w 0xfba0cec5bf0339 0x3ac12943ef8896 0x94e0c1848281d7 0x3aaa1b4c6fd06d1) (w 0x19fc6bb44838b82 0x178c6a68b768b7f 0x35de6ba8816975f 0x1b2c36786a51f15)))) (q (q (w 0x47a7adc3771d57 0x1dd42c34f6980d6 0x347c7ad4f89940a 0x301e60388ca9f17) (w 0x1e120a0c1410685 0x4e40bb4fb78732 0x3e4e4fb8f929f73 0x3e4a7ddc1af05cd)) (q (w 0x3e4e3b8876f12fa 0x114c5dc4fbd8362 0x19f451f86190c36 0xdd447e4bb98dde) (w 0x2aae555820886eb 0x23245ea8de31dcd 0x1dcf 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,99515802632220),(15,1477219165248200709),(21,130868728892618215167950853),(22,7674638256168252850309),(23,6789194545579406041221),(27,108313439338637),(32,180325276237831),(44,8412530502476195242009),(67,92369178460297),(68,131956429430928),(70,47193029724323313617874886896212115460),(103,12081062043),(104,116010960257179),(114,19948309149407446254534660),(116,9445818439365111021713),(117,8191345248616529993875),(123,66497856775238581711151237),(124,55617266207344130883035289),(145,1008912431551160473),(151,1477234008655077393),(160,9224358429639392583858),(164,11806335077677747380245),(180,8228238752157111845004),(197,9408852905718483189922),(202,631417429234187251788138356884),(204,6493974569610130817159),(205,139102919516317),(206,3689794720588882346055),(220,10773132750418941878276),(221,10773348923201055662084),(222,14315123789751604518916),(232,810742502202318980),(233,1026919682631073957),(234,1026915284316102788),(235,1026919682362613892),(236,1026919682631049348),(245,10847144907794660253702),(250,9408961004756541432034),(251,126455515512999),(252,126455515504774),(254,130868618329269356206637097),(263,1121523314164293729),(264,1585320399242240021),(274,307041168638452088749129302044),(279,940942028867029695485570416676),(281,102266259734690),(287,307041168638452088749129244700),(297,7121258456904046452884),(298,9445800424966601416864),(306,170427658133519),(308,999885439275049102),(310,129359121261711106125381646),(317,59152937974807478921969944492704645156),(349,1085473625552068770),(355,6789217068525882196125),(365,102266662445202),(368,1387141674136010772),(373,68916557090809215412502669),(384,8154348193072454975652),(390,1148555359436914863),(392,101715093651496),(404,170428396429350),(405,1720444884831576111),(407,155039394127890),(408,126941712344346214680379418),(412,4169401060401426366472),(415,105015844151461),(416,1108009767241474203),(435,38085074315869460290191404),(436,77078097884006443927224477),(437,1603350193599430733),(439,9445602261633315610769),(442,9335079424828760301736),(443,1139514621251829917),(455,9298023808193998979227),(465,9445602263833278414911),(467,1148524020670759074),(478,3579028674008131797040),(489,15033639008),(500,1459221259950268420),(503,999912927468421255),(504,887298196832829572),(505,126458200121478),(506,950348591616016516),(507,124804368744580),(512,12027736550504854511622),(516,125358017388676),(525,13503584177088541343790),(527,9076798001593970188423),(530,69521130762137517467697287),(531,572025878327337020),(532,126457663250566),(533,1144046262788145326),(543,15053020595190753755202),(545,923326993851793540),(547,631425893670518123384773517474),(548,932334193106534532),(550,609138438938087850119192182918),(551,986377388634980484),(552,117661570228361),(553,119860593524899),(555,130307430326404),(556,23623114829),(573,1657386792527716423),(576,1860056472676393039),(577,15054263609028738867262),(578,572019281995948114),(606,1071984270166769830),(607,1148554810352246968),(611,1837518131762454546),(615,140202431144134),(616,968371786755506323),(618,1153061709319905485),(638,123159664394265),(642,1337598229742911508),(643,9408947493957323702462),(648,1148538865957093533),(664,1148557009912447198),(667,1013423728363954336),(681,235851754471504),(686,981897982156013608),(688,15436906723),(690,1080994217999442092),(705,572024230469492823),(707,13209201878897367883817),(709,8560320698774472663204),(710,176478126571600),(711,1441220604597764125),(714,1148557009912176828),(716,76473745654667421699965096),(730,115461677160245954446614625),(735,1139547611097522360),(736,25636626539),(737,1657386790648406055),(738,1720444884227874895),(739,1589797059492626440),(740,628949711360424914528448520347),(748,812187196989031197201966596121),(750,13429734148748914294828),(751,13429788193594314162220),(752,13429788191944442740780),(762,1080994217999302828),(763,1135039063399170220),(764,1135037413527748780),(774,13503521126143398363182),(775,13503584176538181550126),(776,8560158544446727987336),(787,1080995317645164718),(788,1144046262788087982),(789,1144045712428351662),(792,1026941675413602445),(795,34156213174254881670037540),(799,18610368442077862137924355328336510980),(801,631425893670518123384370798754),(818,1878068121400131634),(826,124809335308436),(832,136905774579798),(854,869294245831483545),(878,77682892857727284460273842),(879,3579082725450198794288),(880,66498484090639526938181777),(884,1153061708313116862),(885,125355601207437),(891,123155503644759),(895,1076487318427664544),(907,1751936540138848260),(908,999903581619593363),(909,1769950938648330244),(910,3023129),(911,210560839303228),(912,9335097462319832473764),(913,126033025614159698469126149),(914,1823994134176776196),(915,8153969846717652795440),(916,1842008532686258180),(917,12147966099),(918,1751958533056086060),(919,139652339056665),(920,126041880375618785197236244),(921,138555176222745),(922,1769972931565568044),(923,1445717610041311280),(924,62870636653085369849487502),(926,3318029),(927,3514641),(928,13577312588992682000429),(929,3252501),(930,2435204420304856203268),(931,2398355979150169522201),(934,1396172513696170031),(936,3514649),(937,3547417),(940,3318043),(941,3350811),(942,3416349),(943,3514653),(944,3547421),(946,3252517),(948,3350821),(950,252559716987521837668862312452),(953,2892073),(954,3481897),(956,3547433),(957,128452426897000134244352014),(958,4169256927621164466193),(959,1783483730447679532),(960,126035017979635242799349786),(961,1819512527466643500),(962,1842030525603495980),(963,14352044320389790793794),(964,14499618272979467206722),(967,13209264933140576059430),(970,15385147558008749203476),(971,3449141),(974,3547445),(975,2548009),(977,3137847),(980,3547447),(981,12876304794493026664514),(982,14942340130748496445506),(983,1801489334743490578),(984,68916889231285583149793437),(985,123314344715807602564980802),(986,208915598762076),(987,963850593599782998),(993,3547457),(994,3252549),(996,3252551),(998,14462706768234515324934),(999,3318087),(1000,3318109),(1001,32038969451239472898449412),(1004,3023177),(1005,3481929),(1006,2941257),(1008,15237560094622271291418),(1009,684627416702812184),(1010,14610298737421724516418),(1011,59156893428488453847937601113900220436),(1012,8892267488468502978700),(1013,13134568224770857803817),(1014,51177427936563469212387987540404125700),(1015,61147003104704680988997221355635703874),(1016,136354073264332),(1017,1711471770639220844),(1018,3449175),(1020,3514711),(1022,1878060425020194852),(1023,107605761626495690752827428),(1025,262463237744553761983627837444),(1026,4612194980714644938793),(1028,9445872513899875238061),(1033,3514721),(1034,77380587633869427754893516),(1036,77078282130749907755303060),(1038,117659018788889),(1039,3449189),(1040,3481957),(1043,2941225),(1044,3449191),(1045,3481959),(1048,277331515939669825596911108140),(1052,14462814868921438027822),(1054,828761848245551251),(1060,3481969),(1061,13577366650332836798481),(1064,1860053722890649650),(1065,828761849185247365),(1066,1337631218984419376),(1067,101167217795225),(1068,34156139337704901708029969),(1069,9335137998564367016093),(1071,136902083264576),(1072,115461677079162465094197310),(1077,227057674493990),(1078,1153060608666992797),(1085,92368640614409),(1090,262469584900308688262932873220),(1095,548888),(1096,77380661164109754017374368),(1102,981897982155882520),(1107,1153060609606516893),(1108,84122639171612),(1110,120960373129285),(1118,77380144848956864486310063),(1119,633902378470275642223826190543),(1120,9335097462319832539309),(1122,135254830145734),(1123,125358017388679),(1125,1153061709319864508),(1126,1261037034399662085),(1127,13209454080476299665487),(1136,594278926303732231058777817224),(1150,8412562077158187901096),(1152,8707908164913420738729),(1154,136349240836228),(1159,1148550411634647206),(1178,9076870068535266394247),(1184,1157562001888608368),(1185,188023401275474),(1186,175930383802416),(1187,139104865722396),(1188,76473782579684604398510133),(1189,10920927384338228887560),(1190,2892057),(1191,436899743067701256),(1192,6936804533563372576901),(1193,210015244755006),(1194,210015244410942),(1195,3416421),(1196,13171484234765509861417),(1197,108313439240333),(1198,7121289988699581522068),(1199,623994324093810174514053849224),(1200,3383639),(1201,3383607),(1202,3416445),(1203,3121505),(1204,4612235516962065317968),(1205,563017030879158364),(1206,563017030409396301),(1207,7564052382712138514580),(1208,153934379556884),(1209,51510160965148391581751650419803832326),(1210,1071984270166614182),(1211,14093884496544566927422),(1212,1657386792527863856),(1213,1153061709319864540),(1214,3383679),(1215,4686036011753104982076),(1216,38388006967749042118557776),(1217,11363464594523139842073),(1218,101715093749800),(1219,1148557009912430812),(1220,1153060609405583580),(1221,106115691282594),(1222,1612349146651205702),(1223,1148557007965921468),(1224,209461327659056),(1225,1148524018187575438),(1226,1157562001888608320),(1227,2271904730338006202848682145497134),(1228,1148557009912299708),(1229,1148557007965921461),(1230,4169428084752466501714),(1231,3137889),(1232,25703489616),(1233,9445881521099733917889),(1234,141295700901952),(1235,9335174030110769250488),(1236,1400652473018236964),(1237,436899746759098376),(1238,436899747228958790),(1239,2892097),(1240,21542740048),(1241,1391648023146627120),(1242,101709120864280),(1243,9445881489759491457177),(1244,210015244730433),(1245,3137857),(1246,563017030140919868),(1247,855770251199193230),(1248,3023201),(1249,1270066224088440850),(1250,1112492474403037332),(1251,869296994543542434),(1252,108202661339683947062591529),(1253,136354408882380),(1254,1724940787072729168),(1255,3023207),(1256,136349710721076),(1257,9445872508951536042172),(1258,1153060608666992819),(1259,172882219891376047095657112212798133288964),(1260,1607847196626649136),(1261,27649646672),(1262,9335097462319832735908),(1263,262470492037476332793191841836),(1264,846777897163399315),(1265,103366442524819),(1266,896315842521899142),(1267,1153060607592718397),(1268,14094852773211485552702),(1269,1603336997244919844),(1270,140754468380829),(1271,77380587498732848208527522),(1272,175934678769712),(1273,436893148682633264),(1274,37783101282034713109168169),(1275,3416373),(1276,9445872508949925167261),(1277,210560839303216),(1278,1148557009912398008),(1279,9445854497302006636713),(1280,70124818818631641123307656),(1281,77078356138428975969476770),(1282,3383655),(1283,210015244476478),(1284,9335052421375286984858),(1285,9408884439712303276198),(1286,891790800672841767),(1287,4686036006805437022256),(1288,4685981961958627721264),(1289,9445602263833815302289),(1290,85838345315539249942134796),(1291,3121461),(1292,37783433305389451108917273),(1293,3121509),(1294,1391681012522254396),(1295,14020097521897922011165),(1296,1445688469291941908),(1297,1603340847750209572),(1298,10920927384338228887577),(1299,2427757314625427521131420197290360325654658785941957787654),(1300,1396185707835703334),(1301,226503757905980),(1302,571992890830897190),(1303,170428463489062),(1304,4612235510912603635741),(1305,3726512548007251353608),(1306,279804976653788186214161260582),(1307,2629929),(1308,9371954918370892693659),(1309,76775054650753708889211022),(1310,9076816018191502762162),(1311,9445881522749001547998),(1312,37783433305389451108974621),(1313,227062506512466),(1314,172882053839387668386208036979474164097087),(1315,572024229395660862),(1316,4685936913317299232809),(1317,11363649245956354228265),(1318,3449161),(1319,53331683213320),(1320,63473212927219888730776961222961381420),(1321,53331683229704),(1322,83572547723273),(1323,572024227046506534),(1324,11363649242107861958661),(1325,76171182117838041390874820),(1326,508966136084504593),(1327,636377653311096785366513262761),(1328,1139514621721690274),(1329,4612235510914415722556),(1330,3449129),(1331,1337631219118637104),(1332,180333934338116),(1333,1585447395251560456),(1334,28790497360),(1335,563003285842878534),(1336,1878069772278267964),(1337,169328817643556),(1338,11990861078954968186946),(1339,9371945894126522990734),(1340,2695479),(1341,210562987032656),(1342,10920927384338698674214),(1343,1396185707835727910),(1344,23623245921),(1345,4612172460519632535612),(1346,194068164886588),(1347,436899745752399932),(1348,2398355985748044693540),(1349,2398355985748044693524),(1350,193521630584924),(1351,123159664853088),(1352,9445818464106941382829),(1353,1661854653530554376),(1354,4612235516959917588540),(1355,562985691710398502),(1356,1044961022799282309),(1357,1441187618913361937),(1358,101716705206406),(1359,1148555905367113890),(1360,572025876515299366),(1361,9445602261634255175837),(1362,436893149018005529),(1363,3514697),(1364,117660629598233),(1365,34155733378734739530481672),(1366,2951794330158475034632),(1367,34155733387751284634075144),(1368,76473745654672370307825840),(1369,193521630584849),(1370,1787965337157812228),(1371,228700096462856),(1372,633901471333153050184327233708),(1373,945824577910313307722951958572),(1374,1148539963320828061),(1375,9076816018191838306482),(1376,1955580071587468181512),(1377,14020088513049064480837),(1378,945853788819980435),(1379,1040433780048076967),(1380,1720480069539807342),(1381,63474551769304308966083993069517905969),(1382,1477242806694625288),(1383,12101573072442370629657),(1384,8117414171977224265868),(1385,436899746759081992),(1386,1477242806694625348),(1387,1612459097813557295),(1388,940942028867029695485570678852),(1389,869298644079460514),(1390,851279847053607069),(1391,563012082002829357),(1392,1589832798117167152),(1393,4169450602750603296816),(1394,508960090381402120),(1395,1130506872711053460),(1396,153940822007828),(1397,2531609),(1398,3984951637365066612804),(1399,89464680070542517336350758),(1400,1612420065151172646),(1401,3800484180132679155720),(1402,828761849185280148),(1403,1148553160883421371),(1404,571992890159792166),(1405,4169401048307872243732),(1406,14020088513050138124341),(1407,15680241428790008881193),(1408,154487894016080),(1409,3579082725447514095624),(1410,210015244238899),(1411,2810165),(1412,1771072098453726330888),(1413,1148553160883396798),(1414,194072326029374),(1415,9445881522749001547966),(1416,8117414157133615890579),(1417,117661570228358),(1418,8117553784115428565140),(1419,180333933830214),(1420,136903023714438),(1421,153933305774085),(1422,153935184863237),(1423,95668787273862),(1424,109413085282471),(1425,14020088513050473963612),(1426,14020088513050473570349),(1427,1441187618913329169),(1428,4686022496006420422697),(1429,15385147566807594008612),(1430,9445818464106941358256),(1431,163279154610184),(1432,216195324652494868),(1433,1333091880732508185),(1434,1612349146651058246),(1435,633883637795502616463772221585),(1436,633902376256405123706014400657),(1437,1477242804882251784),(1438,8892267488468502978696),(1439,14094924830807268581414),(1440,38387896273771052065603622),(1441,1121523316177813670),(1442,66497856833787026402869393),(1443,1085497268072390852),(1444,51177306242105847302383458256748167174),(1445,21104030009139818081447655068085469228),(1446,869298643609600157),(1447,9445881521099733999806),(1448,9445602261634590720145),(1449,1477242806694608904),(1450,1612476689999912998),(1451,1148557009039663292),(1452,34156213174254881468710950),(1453,572019280922140720),(1454,77077913200372033191690400),(1455,828761849185206425),(1456,37782916814594527581405220),(1457,1153060609605869629),(1458,77380144655277889709949088),(1459,9076870067985174544455),(1460,846777897163571353),(1461,23623114769),(1462,1080994217999302821),(1463,1080994217999442085),(1464,9224227824150620029085),(1465,846777897163235461),(1466,8117414171977224265876),(1467,9445872513900143747260),(1468,9076843046387410083975),(1469,633901771793477300343650123929),(1470,9445881518900173889726),(1471,1022420481855627428),(1472,1477242804748034056),(1473,1022418282630906004),(1474,77380661420849018577494191),(1475,1067447680156934276),(1476,8449626707038779580580),(1477,1477224662806372369),(1478,7674638256168252801159),(1479,9298023808193663434908),(1480,572017630178164784),(1481,1153060609405583548),(1482,1612349146651205670),(1483,633901773785977887723682726069),(1484,66497856797758229383905413),(1485,1612345298226176038),(1486,7748791668936527646594459767537743),(1487,8855121781692070961176),(1488,8781650092566125265041),(1489,9408924972108614082722),(1490,2150190453584585897409895756611588),(1491,1139516821281816738),(1492,9076870068535266418886),(1493,1720444885033402430),(1494,11363649248705133256724),(1495,5192923331761462132468469508546741),(1496,4169459609948045951024),(1497,609138741206458775317888958598),(1498,1130533264211607716),(1499,6247616059698279057990599152410644),(1500,631425893781198603771828601004),(1501,9445881522749001416894),(1502,633901773084911518939671339176),(1503,869296994543485073),(1504,218257487503364),(1505,13208440776058035019817),(1506,123314603042287727034376258),(1507,155037179543579),(1508,210015244632155),(1509,1139540462862303411),(1510,1711436584052031547),(1511,13577312605488041033805),(1512,9445872513900143747292),(1513,75264524646616316440600673),(1514,9408654724793481052317),(1515,1950093276489261064),(1516,37783101282018770190213128),(1517,1441214007528095785),(1518,118209647976595),(1519,1116998822943662096),(1520,28991823952),(1521,4686022496006085288016),(1522,1711436584052023325),(1523,572024227247931452),(1524,633902378470248625024578281678),(1525,1153060605445120093),(1526,9408956492909435797708),(1527,42540427923886377474907663916414238882),(1528,1153060607593251003),(1529,999903581619495047),(1530,1603411766250586180),(1531,193520556793885),(1532,1026918033095172228),(1533,6789217066326523355284),(1534,9445881521099734130863),(1535,1612345298024710185),(1536,1139547059999326365),(1537,4686035998006122553373),(1538,24763965520),(1539,9445881522749269713084),(1540,9445881522749135503548),(1541,9408979023553499766974),(1542,14942159953224739758086),(1543,13208440776058035019846),(1544,855780147206504593),(1545,1720545490481061935),(1546,9408924951217557602464),(1547,9445872508951535780027),(1548,9408965508355497582782),(1549,13024392226159095652360),(1550,614076294861681134167680811156),(1551,9445881489759759892637),(1552,37480722203630075017445425),(1553,13577312604388260847633),(1554,277330607695589446404865884176),(1555,13134568224769045602309),(1556,9408979023553701462238),(1557,76473265944715673285705885),(1558,1139511872942481555),(1559,1139542110049312935),(1560,13209264929290070769702),(1561,4169450602750603173905),(1562,1396143375564267558),(1563,114859759342597481028878381),(1564,14020088501504192159789),(1565,1711436584052072507),(1566,1148550409084174481),(1567,1139547059999424718),(1568,77078097884006443927306402),(1569,1612345298024448007),(1570,9335174032860353331369),(1571,69823149596710),(1572,1153060606586691772),(1573,170437120507942),(1574,77380661380308928101482672),(1575,1603340847884836932),(1576,119687567288490562035482690),(1577,3800484181232660586504),(1578,594282856124500891624589729940),(1579,1333122117302255624),(1580,196819494412295),(1581,120960709066900),(1582,120960708673605),(1583,1603406269162233892),(1584,1477224662940590105),(1585,14094897809210108289103),(1586,14021128846212858257453),(1587,1441221708136063035),(1588,114861087508179586625601596),(1589,1477234009393643528),(1590,108312969494662),(1591,1612350795918622799),(1592,4169459609949858037808),(1593,8117535719683770228744),(1594,1333088032240345093),(1595,15385147562958698979373),(1596,75264155684703894810968198),(1597,120960708026389),(1598,14094897809208564785231),(1599,990910128676315293),(1600,210019539738746),(1601,9408924951217289167001),(1602,197368847499344),(1603,62870636653085369849487496),(1604,1720444884026376251),(1605,9335178527112722612397),(1606,9076883578782177681577),(1607,4888607949871806898032869645623431),(1608,8892262985418631422092),(1609,1085494518219399313),(1610,1148557009375428796),(1611,14020088513049668362285),(1612,15053047628335000698926),(1613,562167573939998182885985502073618254250028),(1614,14905446628855839596585),(1615,1148557009375109293),(1616,981902380337037398),(1617,1950128466028929083),(1618,176480140083262),(1619,120960977502356),(1620,2398292928205630521352),(1621,1661888742552027174),(1622,8892375604550803300525),(1623,180333127974920),(1624,572025878663102524),(1625,1026940575633998021),(1626,9408961006405741690977),(1627,2941239),(1628,1153058409308160169),(1629,77380661402831873436385442),(1630,1148554810352263352),(1631,170982581846078),(1632,21542740060),(1633,77078356174462170833584300),(1634,13577366650332836921392),(1635,4169401053807041126408),(1636,23624130657),(1637,77078245480477032680317118),(1638,1080987069898653895),(1639,193522435891229),(1640,103366442524835),(1641,140204712665245),(1642,1130504673687797908),(1643,1153058409979633848),(1644,1108007568553951303),(1645,18858385488),(1646,436893145997934600),(1647,4686036004055785635920),(1648,9187550532977523703905),(1649,7121271974300132548756),(1650,1085497268072390820),(1651,4624854909797813294788254985568404),(1652,1711436585126035547),(1653,74357498236005667501834374),(1654,4685936901221194735624),(1655,633902378359595187678180262094),(1656,7564052382712339865754),(1657,572024230268117084),(1658,210015244755054),(1659,9445854497302611009720),(1660,5192923328738667914020240177209492),(1661,6789122481387425898629),(1662,1121526065091354820),(1663,911199133069738041490151178309),(1664,9335174032860353700024),(1665,1121527164602982497),(1666,1153058409308528824),(1667,1720444884832100431),(1668,77380661294719091550208157),(1669,1148557009912316094),(1670,58337681405932864185581713),(1671,226504764604424),(1672,1603340847884836900),(1673,563012082338471996),(1674,14020966716625669070893),(1675,9224480049372071608498),(1676,4612194980714980483113),(1677,66498668558093459783843974),(1678,67),(1679,1153061708514443439),(1680,314468809833471633322033012780),(1681,1153061707238989984),(1682,1153061708312993982),(1683,9445881521099398504670),(1684,70126147164355531113824388),(1685,9445872506202152771741),(1686,9445872513898734166173),(1687,1153061708514320574),(1688,1139548160517439645),(1689,1148557008569901229),(1690,1148557009711145135),(1691,9445872482559229968537),(1692,9187347846801680384148),(1693,138554573168781),(1694,30528992813381748808515604),(1695,77380144857964063606808745),(1696,1441187619047546897),(1697,210015244755009),(1698,1080994217999245484),(1699,9335137996365948010660),(1700,34156213174253781957345348),(1701,71637304344289428509073540),(1702,71335183677961894706487477),(1703,633902378359608698477062373582),(1704,169328817643540),(1705,58337607600936672474448025),(1706,1139548157295960173),(1707,77380144857966262831538351),(1708,1148557009375518910),(1709,1040457421158785193),(1710,66498484090639526938230929),(1711,1135039063399170237),(1712,2695489),(1713,13577312605486631624745),(1714,572017632325795902),(1715,1121532109519233172),(1716,72845344589573134576918664),(1717,9445854497302006735029),(1718,8117436690524915581076),(1719,1855518784765730845),(1720,1148557009375502556),(1721,9335174032860353724600),(1722,238057085739056),(1723,194076620628016),(1724,5192923329041194566386265514852509),(1725,9224227824150620029075),(1726,1044961022799282325),(1727,1441220604597878837),(1728,77077913146324988097437841),(1729,1144046262788145329),(1730,16711680064),(1731,8892371076208741654664),(1732,9408911461862038323398),(1733,9445818460804647592017),(1734,887308094182588581),(1735,584377824689863841435209760933),(1736,76473745681695617137934504),(1737,4612194980717128286268),(1738,309519165997544756919495245870),(1739,2150175605558518084890695901233196),(1740,77380587633858430155210914),(1741,14020088513049064284205),(1742,8449626711987856973988),(1743,136900472651816),(1744,15385147558008279416877),(1745,131957436235919),(1746,107599010140683813456879657),(1747,828746454008995976),(1748,563017030140698653),(1749,1603411766250586148),(1750,1261030437329993745),(1751,950360688592978068),(1752,1148554809747972277),(1753,572024229797994543),(1754,9408961009155191931064),(1755,1148554810351878313),(1756,77078097870495646521802942),(1757,1720444885033427047),(1758,9224493560170953719986),(1759,1657386792662081584),(1760,1585335794821365789),(1761,193520556802065),(1762,16643702808),(1763,1148554810352263394),(1764,1724911646188912676),(1765,131957302001805),(1766,1121526065091354845),(1767,138003474841748),(1768,13577312604387119996969),(1769,945892588104301574292467490895),(1770,633902075796053850299794063534),(1771,1612349146651205719),(1772,9445872508950931742893),(1773,4612194980717128286244),(1774,13503584176538181550119),(1775,732948758531360015135107252228),(1776,16710811672),(1777,140204377366732),(1778,704536),(1779,1603340847750594637),(1780,136905304703000),(1781,8412679160296561352741),(1782,864795044384989340),(1783,4685981961959768571952),(1784,136905774579814),(1785,262470492037476332790507159556),(1786,14906410421716555104297),(1787,1477234009930588228),(1788,5608377720134768689176),(1789,9335047910078071111704),(1790,11363649242107862130708),(1791,93094113860532469279948820),(1792,8560118009301034123397),(1793,1153060608667254963),(1794,8744747577974843482260),(1795,71939646596761015184359593),(1796,9076870067985173766183),(1797,10920927384338698674184),(1798,9076838537839242788999),(1799,1396172513494868009),(1800,32039855025576994484535300),(1801,14093884498193834369086),(1802,279807395833728110513388732462),(1803,9408965514403885097150),(1804,10957937993567776972841),(1805,1333091880732491801),(1806,1391638675888308249),(1807,4685936921012739637289),(1808,1477237308465479748),(1809,1391638675888308232),(1810,9445881521099197178046),(1811,71335183677961894102401192),(1812,69217054412140212074381445),(1813,9408979015304142626978),(1814,10773132750418941878293),(1815,188023401308247),(1816,15089914069593136472110),(1817,1860056472005304382),(1818,3579028664660873478152),(1819,2535563670948496279326200072478766),(1820,262460819671553603842240454660),(1821,572013783363887145),(1822,1112492474403037348),(1823,227056064061478),(1824,126457663250599),(1825,279808000370424893023302664236),(1826,11806208970290171781141),(1827,33249260523574189116170278),(1828,28790628449),(1829,572025879736934497),(1830,572019281996030039),(1831,77078245480477032680243360),(1832,1612476690469806167),(1833,572025879535607895),(1834,436899745752383536),(1835,9076838540038198648975),(1836,2398346971950914764808),(1837,235852828254300),(1838,436893148682616880),(1839,126457663250575),(1840,218257487503369),(1841,1387212592636117012),(1842,210019539738715),(1843,17614096554156082120614521895129235460),(1844,1387177408666705956),(1845,170428463538214),(1846,1720444884832018511),(1847,1477290084553531417),(1848,4237626170582651432904893260144566382616428548),(1849,262463237744553761984903028742),(1850,10920927390935567114248),(1851,18610530701354691351287750754771795977),(1852,1477224662806372377),(1853,2150098843603384418182525842767876),(1854,11806425149670295044137),(1855,14647106653327127003140),(1856,123323420671532150286983234),(1857,9445881489759759958192),(1858,1842020080779730948),(1859,1711436585125765173),(1860,517249969098023311461261407400700556984364),(1861,119688342123810798424244268),(1862,11806479219254303899693),(1863,1657386792661942317),(1864,13577312605487504162893),(1865,1477236208484065350),(1866,262474118076930293647676858374),(1867,14905541226988472623148),(1868,1612356293946564646),(1869,227056064061481),(1870,1787976885251227652),(1871,1842020080779673604),(1872,1711436585125814331),(1873,10920688686960572833809),(1874,1333091880732368901),(1875,855786744276295822),(1876,13577312604387119996945),(1877,77380587593326033307549858),(1878,891803995416363143),(1879,210015244230715),(1880,1148550411634647238),(1881,14610330271413866733609),(1882,7121289988698641997972),(1883,11363433064927097757716),(1884,9445881521099398504638),(1885,1477228511097069575),(1886,1612349146650951721),(1887,9335183037310225391812),(1888,1819512527936544812),(1889,9445602264933326913585),(1890,5132068672287477190466749028606100),(1891,631425893006340754539971584148),(1892,77078356079875580388155545),(1893,9408708777335999340706),(1894,77078355922229801415622816),(1895,74357830281905344559308966),(1896,23386847569632316140694963386303744578344718581766),(1897,631425893485965109306351435924),(1898,77078356138423477673042082),(1899,140200551743650),(1900,59243416400319521383055493),(1901,1387176309222187044),(1902,589385676195812714953657517110199597547526),(1903,14905446628856040955950),(1904,114859316620739711664037924),(1905,6936804533563708219540),(1906,77380661375799826956173472),(1907,633902378285772162791825047709),(1908,6494042131851214160008),(1909,1085469776657326242),(1910,626464157218677832465591206033),(1911,14315123785353289572356),(1912,77380661420849020725223623),(1913,77380587552798587014054061),(1914,77380587633858429484122274),(1915,11363649248705133297709),(1916,13577312601638340788271),(1917,77378373745326615426252957),(1918,14093884496544566591535),(1919,11363685274753373192237),(1920,77380587593330983257538729),(1921,633898145016036473604085661856),(1922,7121294490099581730973),(1923,628947897750361596845895303334),(1924,4169459609949857775633),(1925,75264524430412744175698053),(1926,574468863360720706075104714918),(1927,9335097462319832473769),(1928,136349105725449),(1929,9408843882573826580626),(1930,572019280922140680),(1931,77380587539282836839481501),(1932,999896435800670350),(1933,9408961000907847622825),(1934,623994323909329235073576566948),(1935,3023169),(1936,37783101282035265012547652),(1937,102266125434927),(1938,9408979025202364457129),(1939,76473819477679111768170593),(1940,42540427923886377437964624076519784605),(1941,1612350795918622767),(1942,5050929127934815293999836757803145),(1943,1661890389470289937),(1944,14093884496541143916583),(1945,61146779970955291758093282631647019012),(1946,9150657044827889516646),(1947,1441214007528112175),(1948,77078245480477032680243375),(1949,1044962118283944007),(1950,631424986976148929156377723040),(1951,2150158273491163044394182490865668),(1952,3579082725450198777904),(1953,1603372184301789285),(1954,139100570427549),(1955,1585329197751697425),(1956,8117553768722064375948),(1957,9445854497301805334697),(1958,633883637574105654933947916441),(1959,1441214007528112145),(1960,34156139261156903927382064),(1961,7674777876553801015432),(1962,508960088569397265),(1963,1441214007528095789),(1964,262463238002884740209226858500),(1965,77380587593326032367927453),(1966,1153061709319823535),(1967,508967238280945744),(1968,486445391383273513),(1969,77380587498734498214191266),(1970,4848067889464883355353859535077400),(1971,117661570228367),(1972,153933305774097),(1973,1477234008655208465),(1974,9408979014204631015586),(1975,5192928284428645743144262272819362),(1976,12101573072442370629649),(1977,9445881522749001294014),(1978,1914091971422199856),(1979,5192923331761461956805541234081954),(1980,633902378470253129172015087778),(1981,5071199146349534565207779868688541),(1982,837764099563708551),(1983,21103786620225480697445307646606786604),(1984,631419546256495266526410383522),(1985,1265544484197007380),(1986,633901773564567400001813487778),(1987,77380587593332631719747760),(1988,15681592505930850148393),(1989,633902378470253124226024489117),(1990,1148522920018280610),(1991,614084758006532751171349880980),(1992,9445818463007429484711),(1993,10957937971024567238676),(1994,69823350931494),(1995,810742502202318983),(1996,71335183677961894102442152),(1997,227065191194746),(1998,633902378470275652120437309614),(1999,512560070679870683213390626860),(2000,616563356175674532110252384280),(2001,5192923327529889708908190853595304),(2002,436893147071717396),(2003,633902378470293661570473148573),(2004,508960086958481428),(2005,13577871053489693007913),(2006,122105677222655503727239217),(2007,34155733378734739530358789),(2008,11363464594523139973161),(2009,4685765761686911189012),(2010,9150274191577006022788),(2011,15089914069593270730796),(2012,999919526551486621),(2013,11363433067675876753413),(2014,89767428034278589230030868)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743052,get4 s2743052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3efe258858d1e9d 0x3ce62a383b11e71 0x157c2cf861f03e9 0x3f0e3028b909f83) (w 0x30c278ccf1914ed 0x1fec3fb87a91056 0x1fee42487a48fef 0x1d324bbce9912ed)) (q (w 0x30c61cd8609197e 0x32fe14b828d0f09 0x33927e2ca611dc5 0x8ca6c7c55f1b1e) (w 0x381a5f8ca6117e2 0x8b430b8d8708a2 0x5400583f69b0f 0x19bc36543f78022))) (q (q (w 0x8841a38b489f8f 0x1b546318a448443 0x21dc22c85c112aa 0x29161f6865b102e) (w 0x1bc560c1b11581 0x27dc4ab87e698c7 0x21bc2da47e78362 0x1e0a7e4c7e70d96)) (q (w 0xd1c1a98e971f86 0x2b162668ac49f87 0x2eb417481b70fd9 0x3f2e5e489de975b) (w 0x1cc27e1cfad1f85 0x3a5c1dd473193ee 0x1bbc7d34fcd9f86 0x13dc44a4fcf8d42)))) (q (q (q (w 0x178c6e685989fa3 0x32be2058cae9b9b 0x15727e9cfa9126d 0x18ea2aec5210a52) (w 0x3f5e2fd8fd5980a 0x3f66681829b0956 0x2ada7edc4f711d5 0x34aa55bc06f0fce)) (q (w 0x38ac4c74d2b8a5a 0x3f7e27284fe9fbb 0x27be1f182ad13dd 0x2026350880912f5) (w 0x3f860bd80a9174d 0x15527f1c2af07c5 0x11741f44dd39ba6 0xfac1f684e89fcb))) (q (q (w 0xfb6453888287d7 0x229e29085291139 0x3eb61dd8fad077d 0x3f9e048810502c5) (w 0x3127f4c0ab02f5 0x2ac0bd8feb8912 0x17bc201857a9fdb 0x90411b863c9fdf)) (q (w 0xf847b183e68483 0x30fe2908c3e9ec7 0x8ca7f8cd830431 0x3f0c7ab427184e2) (w 0x3c9c3654f579f9a 0x3f366cc8d589f87 0x3c8a7f9c4a70c69 0x58c76f8137013a))))) (q (q (q (q (w 0x64082872502ba 0xc543828cb89e47 0x157c0e48a989feb 0xd241ac87829fef) (w 0x10fc2e78ff29ff3 0xd7c3c14ff39792 0xffc4f54ffb869a 0x10224f5c1b714b2)) (q (w 0xa2c1df4ffd88c6 0x400603a8eac9fff 0x3dca801c2cf05c9 0x3cc5885005875a) (w 0x3f3e2968fce9623 0xd4c17482370781 0x3e9e2968fa6a00f 0x2292804c3151971))) (q (q (w 0x402e34a86a11372 0x40361a982971f65 0xeb47ee8f73114d 0x403e08a88a0914f) (w 0x102c52c8b0709d1 0x76c13384bd0eda 0x15fc53f81170232 0x2c1e2fd82cd1a3a)) (q (w 0xfb61a2835507d9 0x2c1c3d089f705ca 0x1b6c2fd8d03112e 0xe6c166900b12aa) (w 0xefa805c5a703f6 0x15fc52c876d04ba 0x69c7f850119a3a 0x12445bc82e71da2)))) (q (q (q (w 0x157c6818b4318f2 0x34742729011112e 0x169c0fd86d10cfe 0xe6c08b879d0f86) (w 0x29fc0ed8119059a 0x223480588770f52 0x402c43a88131992 0x45c4eb4ed1911a)) (q (w 0x2bbc10481e100ce 0x225c7de81b11f66 0x1a4c44f859f0536 0x3b44444831b0b7e) (w 0x225433f889b1a3a 0xe6c445900f09ee 0x1c920f0c115111a 0x296408c8ed1822e))) (q (q (w 0x225c58387a113ee 0x18147d0900d0f06 0x26e44aa86db0d3e 0xe6c166889b1a3a) (w 0x2252583c5a703f6 0x21d4409889f1502 0x227c4468895160e 0x385457f8798960f)) (q (w 0x1e1444b8bc51bfa 0x18147d08603201a 0x26e450386db0d3e 0xe6c166889b1a3a) (w 0x2c1c444829b13f6 0xe6c0f08701113e 0x13dc44a888b111a 0x120a0f0c115201e)))))) (q (q (q (q (q (w 0xfec1ff84e90e52 0x225c3c98d3d12c2 0x17ec4b98d0305ce 0x45c32c869f0232) (w 0x347436c89550db6 0x15e24fdc2cd1136 0xd140d386cb09b6 0x167c2da82e505ce)) (q (w 0x2bfe6fe88970abe 0x252c75980671569 0x46408b830314fa 0xe7c3cc87751a3a) (w 0x15ac2ac8ce0960f 0x1b1c5d385cb0c2e 0x168c0d887051f92 0x227c2d185b51992))) (q (q (w 0x208444d8887160e 0x2bfc3cd88130f32 0xb343828ff51112 0x2a3474887ee960f) (w 0x227c5e484ab0902 0x225c6818dcd0bf6 0x21243c98d1d0d5e 0x2bfc3cd88130f32)) (q (w 0x7843828ff51112 0xb3480784f7112a 0x27ea3f7c1151116 0x1e4c3f78963160e) (w 0x13dc44a82cd15fe 0x1c144458ff51112 0x1fbe08a900f03c2 0x144c2e58ef31f45)))) (q (q (q (w 0x227c2558a8d0c6a 0x167c6818dcd0bf6 0x204c6fe88970abe 0x21cc43a879d1092) (w 0x1c1444487ef10ee 0x222c16681e11fea 0x45480784f7112a 0x12ac7e6889e83c3)) (q (w 0x3d742a885550a26 0x1a84443879b1026 0xb3444683ed05ca 0x229437786a11116) (w 0x403c27b889503c2 0x1cc440647ef822a 0x12ac7e0854d112e 0x1b2444f889d0b96))) (q (q (w 0x222428985210a52 0x3fd47ee8e2b1ef2 0x229435086ef0fde 0x403c27b889503c2) (w 0x78608a888b110e 0xfc23f7c1b10ffd 0x100c2298011002a 0xfd427147ff880e)) (q (w 0x440058cb3002a 0xfe433a49fb88a6 0x10e41fd8f3e95ff 0x6a44424b078876) (w 0x10240028b18978b 0x178c5588675090e 0x2c661558ecf0bd2 0x216a659ce450411))))) (q (q (q (q (w 0x60c67c485b9f86 0x3ca40f78b189993 0x185c2d1867f1af2 0x2c66380852d1eb6) (w 0x1c04296838310b5 0x216c58c831a90b7 0xeec1cb8c9c90b7 0x34745e24b198782)) (q (w 0x35e63508fa6978b 0x32ce3e187791965 0x1bc255829b17c2 0x216e42d85be9c8b) (w 0x187c748c5470a61 0x2c3c2fd8f5e9e53 0x39644780e49e7f 0x18f431d85d71d15))) (q (q (w 0x175e3f28eb3094e 0x1eb27bcc01d01c9 0x11642aa8bf70946 0x6047764fa39eae) (w 0x15545fb8c509ddb 0x6d43bf4c5188b2 0x1740228aae9f4f 0x9c7d74415882a)) (q (w 0x76c79d84e89f5f 0x25f451489550db6 0x3cee1cd896312c2 0x394013801d0875) (w 0x1ee43ea880b1f46 0x223408c80c91e76 0x226c44785a71fea 0x13dc44a84ab114a)))) (q (q (q (w 0xef27d1c2cd113e 0x3ebc08c80c913ae 0x12ac447829b0736 0x33e42cf85b49f7b) (w 0x14b40c183830d96 0xe7c2eb4fc38e0a 0x225c7d08bc90db6 0x292c3028ffa8baf)) (q (w 0x1e7442485d71fe6 0x2ad42aa88171022 0x226c44787290e4a 0x46407182cd0956) (w 0x120408b8fc31106 0x227c7de888d12fa 0x226c06a84f7112a 0x22947d1888913b6))) (q (q (w 0x227c27b88950956 0x403c08a888b03c2 0xe6c79d8d6e8baf 0x7745174bc9859a) (w 0x292c7fd8d6f8742 0x2ad462888170f3a 0xb344b181190e4a 0x292a7d0c0db01c6)) (q (w 0x3e843c9880b0422 0x26d47fa8dcd112e 0xb344418bc9111a 0x175c2df85a310b6) (w 0x226c443888b111e 0x35480784f7112a 0x84608a88a503c2 0x1a0c44386f3114d))))))) (q (q (q (q (q (q (w 0x12ac14d8e5c8baf 0xe6414b8884914f 0x1f0c1dd83c1072a 0x38c06d8555102e) (w 0x223c1f68fcf1106 0x222c350889b110e 0x13dc44a889f0956 0x403c10886ef03c2)) (q (w 0x175c44643ed822a 0xfb608a821107da 0x144c3658ded1b31 0x220c4468355150e) (w 0x356442d8a030726 0x1a8444383ed0b46 0x35427b88950dde 0x222c108900f03c2))) (q (q (w 0x13e448e41e1822a 0xfb620590008423 0x32622ebc0a7017d 0x17ac781485b8f0a) (w 0x221636586cf0d4a 0x36e06d80e30e49 0x3fea501c5e319c9 0x26cc52540db81b6)) (q (w 0x2f261668a4a9367 0xd141aa89470d95 0xf9c13a8ba6928f 0x28144e44c9987ca) (w 0x38ac8028c089393 0x25ea6e6c8c90d06 0x151c6f18c3f0bde 0x1dd441585869bdb)))) (q (q (q (w 0x8c0dd45878f4a 0x194c244817a9c57 0x30fc362861d0166 0x3e1470f89229e07) (w 0x363a7d0c8c90506 0x2c1a6c7c5e30b3a 0x153c1ff840d0a2e 0x1b42568f6b0872)) (q (w 0x60c4424fa39102 0xfbc2264fc38a5a 0x199c3378489090e 0xea42f586c90ca6) (w 0x18540c383e31316 0x8243b9854e889b 0x3a4e2528e928ee7 0x1ffc7b58fed1101))) (q (q (w 0x19c435184e307f2 0x1f54525892317a2 0xb340f18e3f0f26 0x5cc51c817a9f93) (w 0x3e8c51cc0a91fda 0x1e6c3ed8813022e 0x363c4918a4b0f32 0x4847818fc9125a)) (q (w 0x262c15d83e5024e 0xe041b88ba7116a 0x152c27283450706 0x235c0c389331206) (w 0x232416682dd1a6e 0x1e944158b548243 0xf8c1c98e0f0fee 0x1fde2098fa103c6))))) (q (q (q (q (w 0x12b403681b10ee5 0xb147c288811246 0x1fdc496844d0506 0x3f0c4428513187e) (w 0x61c69b88d70242 0x15ea090c93f1192 0xebc69743018602 0x3b5468f8c3f0466)) (q (w 0x232426a8c9f1bc6 0x61c1848b7a889b 0xe041d384468ee7 0x1fde265867a888f) (w 0x68e0d181a508a6 0x2222442c3350cf5 0xc547a54b55822a 0x8cc1fa888496f7))) (q (q (w 0x114c00a800b0022 0x3564697853f0ac2 0x19f469a86a11a16 0x112c2a38bb8910b) (w 0x1b2c4428d990346 0x13543508d711012 0x3a420d1c67d1a6a 0x45444e48858c32)) (q (w 0x68c290888509f6 0x33416d4bb989aa 0x3662066c67b09c6 0x13a269ac6a10762) (w 0x17c55a46638cc6 0x8f41cf877f184a 0x81408b81191ade 0x387c2c38f61145e)))) (q (q (q (w 0x6c468e81e31c32 0x20842e58c5e80bf 0x185c3cc864f19c2 0xd145d383cd05c6) (w 0x203262fc5a30b7e 0x33842a785590ffa 0x227443c8615095a 0x262c289852101d2)) (q (w 0x3c9c2f485eb0d96 0x153e2d188870b96 0x14a43378bd31139 0x153c36786c90a42) (w 0x17c44c85a318be 0x226c45288970362 0xb341da862d110e 0x25c202fcb55022a))) (q (q (w 0xba42a7c79b0ea2 0x193c245800a8ffb 0xe041e681d10cae 0x15d42be866f16ee) (w 0x3404290852909b6 0x16642f185a91b22 0x25c427d805e92e3 0x3d845b18a4a80bf)) (q (w 0x209c4a54971859a 0x3e0c08f4b639736 0x317e1aa80df17a7 0x34b269bc1151149) (w 0x136c2ba4d2d8a5a 0x1ffa6acc5e3134e 0x363e5e88f010d46 0x136c3ff86a317a1)))))) (q (q (q (q (q (w 0x178c6818cfd0c2a 0x68c4428dfa9d23 0x13ec45284fb09aa 0x15f26fdc1150347) (w 0x2db43644f0189b6 0x34e43398f7696db 0xdd45de82bb09ba 0x3c0e1be830b19a2)) (q (w 0x34046acc6691ab1 0xc2c78185a91e4f 0x19cc5b64f039b0a 0x137469c8b6d85fe) (w 0xdf41858bbd0a52 0x3e0e08c80da9eef 0x2e6a299c5331a4d 0x4044ae4fa183c6))) (q (q (w 0x3e8e2a38d1e92bb 0x3f260d983ff0ad9 0x3f0a755cba71d55 0xeb46974fc38706) (w 0x3bac45e82329f9b 0x178c33786a51e1e 0x17ec72848bd8b56 0x7cc210859a9ca3)) (q (w 0x19ac2714fcf8c46 0x402e7ae8bf09fe3 0x353262fc1b118bd 0x269c4e985990cde) (w 0x35362d485e317a2 0x2232806c0df023d 0x114c1fa501189f6 0x20bc3ce897088a7)))) (q (q (q (w 0x40566ec8bf0a027 0x2e9a028c05102f5 0x3e8c7c65017855e 0x127c21f4f8d9a5e) (w 0x96c7fc5019894a 0x1eb46ec8bf11bea 0x116424f85130a2e 0x37d25f8c5550aa2)) (q (w 0x146c2ab4dd99ff2 0xefa80ec4a52037 0x37641cc901f850a 0x10ec61082089bb3) (w 0x1c940d980670ade 0x30863d683fb1d76 0x8ca75dc39d203d 0x1894692501f8562))) (q (q (w 0x95612a85f49a4b 0x12122fac11701c9 0x22ea242c5830cb6 0x9d42c9458399a2) (w 0x408608084e299a3 0x173c31782cf1f95 0xa4c14487ef1496 0xc245b6895c8b9f)) (q (w 0x19c431847ef8202 0x63c62a81631a62 0x18c61c1852d01f6 0x31543758ae71a61) (w 0x3d1408383db02c6 0xeec14b8ec08dd7 0x12a480d4ae78782 0x14b40838ec696db))))) (q (q (q (q (w 0x1ec4175816298ab 0x1eae3d5851e85d7 0x2d4a763c0730251 0x3b127e5c06707fe) (w 0x45c74f4ec58a5a 0x406e21f8e9f87d6 0x12047e5851b0a2e 0x17044b083eb151a)) (q (w 0x18c46643eb92fa 0x17fc20c898c8b83 0x25f44b08dd2a047 0xe0c29686ea9ba7) (w 0xd6414783c08dd7 0x1b54135860ca04b 0x15f42af85b68c1b 0xfe42e581a70af6))) (q (q (w 0x1b45c5863d0412 0x3fec1724b8b853a 0x27ae07189eaa04f 0x3cda814c02501c9) (w 0x3cde5738ff90732 0x45c74e502b8f5a 0x16f46eb89289d3b 0x1e241338838a05b)) (q (w 0x1e268168dd71736 0x195a41ccff915cd 0x841f4502f8506 0x1c6a818c4390866) (w 0x84038873b022e 0x104c08c84330872 0x3643944071911e 0x1bc47c5473b81c2)))) (q (q (q (w 0x94e08382529f17 0x15d2819c1e11131 0x12e481ac46708c6 0x22647d08896a06f) (w 0x30347fc50399112 0x14462658510a077 0x88281ec1090fc5 0x124c0bc4221859e)) (q (w 0x72c675898b091e 0xa74751503f800a 0x22b633888ac9d47 0x2c6e6068b1b0e49) (w 0x4052015c1b30055 0x392118c231045a 0x9cc10c40c98192 0x24b47b088e281cb))) (q (q (w 0x235a820c4fb1246 0x1c1c47a504389f6 0x410482150458e02 0x410e24288f2a083) (w 0x37f4525825f01b5 0x1e7402e8e0f14fa 0x2d8c45a87a90ef2 0x78c1668d2b105e)) (q (w 0x24b447188f51f42 0x3e825b1c92311ae 0x13ec5b15013a026 0x24da5b1c11b111e) (w 0x1abc4d2892d090a 0x410c4775047a08a 0x1abc4d290470e0a 0x172c5b15043a08a)))))))) (q (q (q (q (q (q (q (w 0x2d8e82190410b76 0x36e6fe80db1495 0x2392820c3551511 0x1a844b848e59c76) (w 0x38ec417893f0f3a 0x235c49688e31f42 0x2d8c27d89719246 0x1de45778936a08f)) (q (w 0x78c49f882f0de2 0x24b44718e3b1f42 0x236a824c92311ae 0x234e46988d5090a) (w 0x25047d0882715dd 0x209e71d81e3124e 0x3ecc104806713ad 0xa6c7c98119022e))) (q (q (w 0x24ac0d8839b1f7a 0x246449489211262 0x237a413c88f104e 0x1c04469882711ca) (w 0x1abc82390490dde 0x3442413cb630236 0x209c5aa48d392b2 0x454809889691ab)) (q (w 0x239608a889891bf 0x227a46fc6a111be 0x2234452848500be 0x17e08a88a1112a) (w 0x248629683831991 0x235446f805f11c9 0x222a02fd043104e 0x209c02f888b822a)))) (q (q (q (w 0x27f45dc85b280bf 0x209c4b883b50636 0x38ec69b48d580be 0x235446fcb5511ca) (w 0x237a46ac82700be 0x17c46a90490dde 0x39147d4405f904e 0x1e2e396878a904f)) (q (w 0x393444f42a38546 0x1bbc38088a511ab 0x13dc45048df9142 0x17c495c4f9124f) (w 0x13ec444405f822a 0x1dca4acc8d71283 0x292449f47739192 0x1dcc47a844d12e3))) (q (q (w 0x17c4ac84131142 0x3c0c52481a293af 0x17c209895913ae 0x14a45de41a3822a) (w 0x1fbe1be83090fde 0x1743e18ed11bb1 0x3e84629882f00ce 0x104c3f788f50536)) (q (w 0x235c49189331206 0x275e4f688b5126e 0x12ac4eb8aa51141 0x104c48e88d7126e) (w 0x12ac536882c93af 0x13ec44f88952072 0x17c0d189d7022a 0x1bc44b888d680bf))))) (q (q (q (q (w 0x17c82184130e02 0x10cc2b38dd08347 0x1de455388430406 0x3e84417882d140a) (w 0x12ac14d841303c6 0x247449188d7126e 0x68e0d1805f2086 0x13ec08a88df1129)) (q (w 0x239202fc05f0346 0x29420d1c92d09f6 0x17c0d148df893e 0x68e1cb89de80bf) (w 0x17c1cbc4f91141 0x17e02f84f7022a 0x4824b8c06d1c69 0x48647181e11b9a))) (q (q (w 0x1a8469384d51bc5 0x27ec7e7890493af 0x3d6c4fc8b111e46 0x22d429680fb02fe) (w 0xd54333866f0d46 0x24cc4818345128e 0x46408b8a891192 0x238c0d882cd0736)) (q (w 0x275c49f892303c2 0x235c02f812111ea 0x1dce3b9900e8243 0x25f41dd89e71371) (w 0xe6c40b880b0f86 0x29442188e74928f 0x25844be8a6509d2 0x1ef43e18a45093e)))) (q (q (q (w 0x2fdc2aa84590f72 0x405412d894717e2 0x281c61044318c5a 0x25f452681171bb2) (w 0x203c3e1877912ae 0x11e440b880d1016 0x10c42898c3f0aa2 0x24cc48186af0736)) (q (w 0x24fc4f688b51192 0x15fc3b988f5089a 0x17c09088d71246 0x4b428b87e08243) (w 0x2ad43698e15098a 0xefc20a8fcb1ba2 0x1f0c52688490efe 0x204430283590692))) (q (q (w 0x229c40b880b101e 0x2d6c25585551faa 0x251c2aa412d8536 0x4b445a852d0956) (w 0x24dc48189331246 0x1a847eb8e24882b 0xefc289858c889b 0x232422683931a6a)) (q (w 0x1b4c20a893e8da7 0x105649b84ab0536 0x1b4e4f6863103c1 0x202c4b0897d13d1) (w 0x76c25e840b1502 0x37bc2fd877914fa 0x196434f827a8ee7 0x209443b86d9140e)))))) (q (q (q (q (q (w 0x2d6c6f786050ee6 0x12ac5f047738362 0x1de41818a7c8fc3 0x240c47187730fc2) (w 0x23d43f7900e8ee7 0x3aca3f0c8d7082a 0x27ac2e7834d1d3a 0x1e744ab897d0902)) (q (w 0x240c40b880d1016 0x238c3b98a811266 0x22d449b89230fc2 0x235c20a88f50da6) (w 0x173c6e6893e8b9f 0x4842dc841511ea 0x48646b891d00be 0x210461f84790c1d))) (q (q (w 0x172c13587850d9a 0x358c1a283590692 0x21241df83c11ba2 0x24cc40b88110f86) (w 0x155449f86a10536 0x13fa20ac4ab0afe 0x13fe2728c5502fe 0x24fc27f84151169)) (q (w 0x235c48e86af134a 0x3f2c3948ff2882b 0x293442485fb022e 0x203c408859112fa) (w 0x2a3423c84211016 0x9443668513187e 0x240c48281d5007e 0x13fe46b89231266)))) (q (q (q (w 0x30fc0a18187207d 0x13fc0028d1b0a42 0x19cc33b867905ae 0x25741ba89c505fe) (w 0xb74464830913a2 0x1c4c375900f06fa 0x247449b84150da2 0x1f6c40983ea86eb)) (q (w 0xfae3c987990f36 0x205c3d48d6f1f05 0xfac5408a4b1bfa 0x1c4c31888b5059a) (w 0x24cc481891d0da2 0x248c47181e1126e 0x10561aa88a687d7 0xd144d983031469))) (q (q (w 0x1a8414d817f1d8a 0x24dc49182cd01f6 0x269449f8415116a 0xdd40f088e307d6) (w 0x17c35789370b72 0xdd609088d7123a 0xfae14c84ad12e1 0x105655d869d14a1)) (q (w 0x138c0ad80990811 0x1cc48284cd026a 0x14b407d812900f2 0xb340c29041116a) (w 0xfac440831d0736 0x17c16e81b103c2 0x307227fc8d71246 0x22041f581a7024a))))) (q (q (q (q (w 0x3d141c482eb0302 0xfae46b852d020e 0x1f0c4be8ebb0829 0x202c1fd840d082b) (w 0x15545278a53102e 0x205c20a880a8b9f 0x3aec7fc83ba882b 0x1ee44b08e9e8c63)) (q (w 0x1eb421f8e970c62 0x127c252841517ee 0x235c0d981ad0b9e 0x6ce48189331246) (w 0x15545fb828511bd 0x204c1048e75203a 0x1ef43e0897d14ca 0x3a5c31846d38f72))) (q (q (w 0x129420a8bf70f5a 0x1b4c81285cf093e 0x248c49989030366 0xe6c49f41b391ae) (w 0x173e7688630882b 0x1f044098e9d18a1 0x19c02e84150b9e 0x24cc481857f0366)) (q (w 0xfac45a893f11ae 0x24fc27f88e300be 0x18b438386f1208a 0x17648e812106ea) (w 0x202c4be8b051e75 0xe6c21885130aa2 0x225c443889b1106 0x78468e857f022a)))) (q (q (q (w 0x2562090c7010b46 0x27b409081b3822a 0x1c0402f84fb03c2 0x37ec02e84fb0dee) (w 0x822090c05d0e02 0xa6c5a98dd10ace 0x21243ed87750956 0x15546bb844c86eb)) (q (w 0x227c45284ab0536 0x3ca42ae43eb822a 0x10c4404900a8863 0x7841f588b911b6) (w 0x1bdc02f812100ba 0x7821f5c05d09f6 0x11364f6843189f6 0x225c44d812d1105))) (q (q (w 0x347408a812d913e 0x11341f584fb0366 0x6ce02f805d0242 0x1740d984fb0ded) (w 0xfae27d805c8367 0x1a3c7a2444d8dee 0x222409688a489ff 0x78427f81151a3a)) (q (w 0x113427d86ef00be 0x48602e81b30242 0xfac096c1151119 0x6ce090805d0e0a) (w 0x4840f08f770259 0x13ec02f805d0366 0x3c0c21841b380ba 0x17409081b30e02))))))) (q (q (q (q (q (q (w 0x403c27b805d80be 0x1c8a02ec05d09f2 0xffc071808b00c2 0xe7c36c405f836e) (w 0xfec4ef408b8d3e 0x1cd41a382e28243 0x7ac3b6876b036e 0x28bc08b81191dee)) (q (w 0x6ce16687a90f3a 0x7ae3a98cb3023d 0x3a421f5c6151751 0xd8c4de44318e02) (w 0x77473d444d8a3a 0x1e745e282e28abb 0x117c2ee4567859a 0x173e28e8d9288bf))) (q (q (w 0x2d02318c0e11781 0x1642369c3a103ce 0x2dc2375c5931642 0x342237bc6670cda) (w 0x3c7c31c47238a72 0xece13e83b28e6b 0x1dae2f583810d9d 0x244a3b9c29d1661)) (q (w 0x97410447e189ee 0x1fbe0d8806f1296 0x194a45cc957189d 0x4421448db8922) (w 0x180c36d48df890e 0x14462918510928f 0x256630f841d1b11 0x25c62ea85cd1691)))) (q (q (q (w 0x26ce147835b1cb1 0x275e68a8c3b0efd 0x1b3c36686a10e25 0x27a61c0898a93cf) (w 0x27ae35283711af5 0x27e6114822d0591 0x28d67588053121d 0x2a62522c3611f61)) (q (w 0xe42524c1cf1706 0xcdc1c84aa5827a 0x2bbe28a843e9577 0x1782582c4af1715) (w 0x2f3a2f0c785106e 0x167c2bc44a98952 0x2d0628e8a869643 0x1ae45aac6991b29))) (q (q (w 0x2d525b1c51d17ca 0x32ac6df4b558d36 0x2ea672186349717 0x3b8a4afc03312bd) (w 0x19425dcc30715b6 0x16446845f98bf2 0x165a5e7c8dd177b 0x34a25f0c1a1034a)) (q (w 0x32dc7d04bf18b52 0x13ec4644c1d9c1e 0x19f43778f9c9843 0x3086610888698a7) (w 0x2dda62ac4fb110d 0x36e2655c6a10de2 0x5ec34284930932 0x7a420b85889993))))) (q (q (q (q (w 0x34262558dc083d3 0x215a688c4870851 0x160a42bc8bb0612 0x47a2c1c8bb06fa) (w 0x13cc3db48bb9cc2 0x241408a8c549a2b 0x315600780090026 0x3452150c78b0541)) (q (w 0x3c009800918aa 0xe0c624400f9192 0x98431a40138e0a 0x315627989048f17) (w 0x33a268ac39f1911 0x288c52c4d1b8a2a 0x288e0db89f712ae 0x1e62584c29b1611))) (q (q (w 0x200a694c7931f12 0x2b5c3e9480381b2 0x35de14f83c09a6b 0x35ee573835b1d81) (w 0x10aa216c42d0ad1 0x36262cb859104f2 0x1ea44158877167d 0xcfc1f34b3f8f4a)) (q (w 0x6d476d4d9587c2 0x138a6dccb2506c2 0x5e289851d002e 0x328427d81150fc5) (w 0x113c221844918aa 0x16b452d4443801e 0x296e1228b88889f 0x1fda5c4c4431209)))) (q (q (q (w 0x36438d47f78d4e 0x27dc4b28ee098ab 0x37ee32c86b89b9b 0x43441ccb1b1071) (w 0x391628e8dda9c6b 0x13ec2798d37122d 0x155a730c93f1cb3 0xfaa73ac4a50a32)) (q (w 0x9446ea4e7b883a 0x812748c227048a 0x173459545058a0a 0x2ac25980be9d3f) (w 0x31c24680bc9da3 0x33da76dc191091b 0x37344064ee18e12 0x58a791ca8d1e07))) (q (q (w 0x17942ba4f298306 0xa6c1014f3b8b52 0x3e0e1ab8a889eef 0x2c9a7c4c29b1761) (w 0x3b022c6c4ad0b1a 0x13ec49f4f93852a 0x34f62ad8d3c9f3b 0xafc1f2824d1315)) (q (w 0x3bea7d8c1891426 0x1e6a77dcaa31e0a 0x3643b64e499c92 0x315e0378c569e0b) (w 0x3ece29585230015 0x1af27dec34f0ab9 0x37627ebc3650baa 0x4d40ad4ff3981a)))))) (q (q (q (q (q (w 0x3ae0bf80eaa017 0xe3e0ad838f02c5 0x2c8269ec1b11a79 0x14f43ff4b218abe) (w 0xb346948a4aa027 0x28e41378eaca073 0x357a81fc0a71476 0x8dc174504186fa)) (q (w 0x37c54550438472 0x1bec6265047859a 0x237427d888a989b 0x204c411488b89e6) (w 0x412e25b87e8a093 0x3e1a315cc910c55 0x2c047b44f87896e 0x140854b01895a))) (q (q (w 0x1ea4414878e8217 0x1fce3f983e28f1f 0x281440f842d1319 0x10b62ad885d10c6) (w 0x15dc2bc846d12bd 0x6241f2495f8392 0x2b3c3ee8588931b 0x1f7644588e28b13)) (q (w 0x222e33e8b7d19c1 0x3d321b4c54506d1 0x1b62448c18f1122 0x21c2471c2050606) (w 0x1e3e36b88770f1e 0x2b3e28e83451961 0x2d341bf86171571 0x5e609c817896fb)))) (q (q (q (w 0x3d365b282af1699 0x3a2826caa30306 0xa4c31e504f868a 0x164c0298a9ca0a3) (w 0x2e9c7c240538b22 0x4dc0ac4591855e 0x22a60a288a8953b 0x2d1a73dc6871cf5)) (q (w 0x2ad27c2c7ff0bca 0x2c4a829c06500b6 0x349a82aceb1146a 0xe6c36b50578dfa) (w 0x16463838590a0b3 0x416e3428f6d1ee5 0x3dbe37986851edd 0x30a282dc6f320b5))) (q (q (w 0x30a630c85410d0a 0x1b6273dc59d1cf5 0x1cc2eb460d8c1a 0x135637884d4a0bb) (w 0x10cc21d80430801 0x100624f854c8087 0x3aaa324c649018d 0x39fc3f24eab8e0e)) (q (w 0x211273fc6071286 0x22e642585cd1172 0x42a82fc13d09a1 0x2f043f2410b801a) (w 0x3d262918f48a0c3 0x316a268c13f09a1 0x29c0615063880a 0x2efc5a68ad08187))))) (q (q (q (q (w 0x1a9c6774ad1855a 0x419e2038c5aa0cb 0x1b9c6cc827d147d 0x41ae37890698d42) (w 0x1132836c39b1a81 0x13b4376444d8d2e 0x259463444eb89d6 0x18d442284ed92ae)) (q (w 0x16847874c698b9a 0xc644514f0f8abe 0x25f467a48d991b2 0x31560708c54a0df) (w 0x9c6199824704e1 0x6045df83a51d4d 0x224c06f88ae9d4f 0x1e2246ec8dd20e3))) (q (q (w 0x121c2fc47898afe 0xaac6468d870882 0x13cc6708677058e 0x17e633f830f0b5e) (w 0xffc2618c591cfd 0x20a41b5856d1286 0x21bc43889570fea 0x7a2b6ce530ab6)) (q (w 0x1142618e7f07fe 0x2e6c4a18dd706d6 0x21bc4ab84130ada 0x21c44148a4d0fea) (w 0x223c2bf902d0ab6 0x332a00fc8711052 0x28f22b6cb13091e 0x3d417e44d389a6)))) (q (q (q (w 0x28f60e68d9c9287 0x1fde30f87f70021 0x2c825cdc7ff0ae9 0x157c3ff8b9b1a96) (w 0x11bc67e4c598b3e 0x3d481e447588ea 0x3bc07f8904991b 0x19bc3548f8081ff)) (q (w 0xbe416b8b889997 0x365a6a5c2ff039e 0x11642a885550a2a 0x361e73a89de88b3) (w 0xd6c1dc823d0d6d 0x17741ff84329b2f 0x16f43d6848108fa 0x11f40208ab49b3b))) (q (q (w 0x130c26289df1b3a 0x1dfc41b8cf509d2 0x25f44b087830f0a 0x254c1358cf48083) (w 0x130e37e8fcc88fb 0x417a262c5a11fed 0x404646483785b2 0x3de0c680f6991b)) (q (w 0x27aa524c1091491 0x16741f543a5874a 0x22f600788bc87d7 0x3f0a0d0c1a11931) (w 0x151c66449eb8e0e 0x17862dd85e09933 0x38a2664c19f1f61 0x16f442d4d9d820a))))))))) (q (q (q (q (q (q (q (q (w 0x375e0078ee490b7 0x2fba568c19115a1 0x41c1754be197c2 0x1ed63da89d685d7) (w 0xe3a4ebc1fb1609 0x14ca1c7cd3b1c0a 0x2a6a299c6fb0d4e 0x9bc2c94a9b86b6)) (q (w 0x2c16341866f153e 0x4d45f7c00b1711 0x89c5c74e058272 0x38a63848d6a971f) (w 0x18f473fc2370ad5 0x21944248863103e 0x1a5c591465f8cbe 0x218e61a8202903f))) (q (q (w 0x2c8e0bb812b0299 0x3ad24c1c3631305 0x2ed45bb40fd81fa 0xfaa61ac7070bc6) (w 0x157c79d80110842 0x25c0af4ee58cfe 0x3e061d4898b169a 0x41627d8cd2914e5)) (q (w 0x15e238fc39b0e3e 0xddc6984fc38cea 0x14fc0bf8fb89f9b 0x3fde14f89449f73) (w 0xc1c10e8611158d 0x391e0f18e468c23 0x18a472b827d1475 0x33ae5898cea8c53)))) (q (q (q (w 0x40b637a86131115 0x40f6353853f0dcd 0x37ba82fce4d125d 0x13ec49e4def8bf6) (w 0x35063e18d40a0e7 0x31fa83ac1851d8d 0x23c01550778a5a 0x23e037894e8057)) (q (w 0x253e30081df0b09 0x173425389d906d5 0x31ae2068c6a93b3 0x69c5a18caf1641) (w 0x29941038e1b03b6 0x407a532c06f149a 0x1f0c8364caf857a 0x350440b501f90ee))) (q (q (w 0x277c65188769a83 0x264464b4a5194a2 0x11f24c8c35b051e 0x374a64bcebb1376) (w 0x328e3dc87c11026 0x173a0d5c1ab1365 0x14747a0506d86ba 0x407c6a14f4186ba)) (q (w 0x203432d8a70a03f 0x41e61cd83ba94e3 0x211a83dcfc120a9 0x340c2fd8d6314ca) (w 0x294a532c29b0956 0x29446b1c49f081a 0x41f626084e894a3 0x155283fc6a10e29))))) (q (q (q (q (w 0x116c35a5081893e 0x1cb222dc5190a9a 0x1754828472d8732 0x420e2619054a0a3) (w 0x2e1a842c515132d 0x12c0fc4b8784ae 0x112e2259064a10f 0x18d431d823d0541)) (q (w 0x397e2498e5e8543 0xfba1a1c6ab0685 0x2f423484b90912 0xfbe0538073018a) (w 0xdf42c888fd0575 0x1a5c52044698582 0x1ea43bc886291fb 0xc245ae486383ba))) (q (q (w 0x2b6c3ee4a418fba 0x42266e78d2ca0cb 0x2b0a845c37d0fb9 0x23746a84ac388ba) (w 0x230c56d8b4d0fba 0x15a2846c3450236 0x1674656508f87fe 0xe7c3c050918abe)) (q (w 0x228a849c69f05a6 0x245284ad073022a 0x24f484a909789e6 0x2dfc6be82fea12b) (w 0x2d345688ee89afb 0x426e20484e2a133 0x225a58ac5231629 0x30445a6509d89f6)))) (q (q (q (w 0x2a320aac18102aa 0xea45a64c11950a 0x25542e28d20a13f 0x12dc2f484768b8b) (w 0x2fb62a08beca143 0x263240cc8190fb9 0x3d34551498d977e 0x428e29d844a9e9b)) (q (w 0x2e22852c0691849 0x25fa853c10501e6 0x3645d2497f8d2e 0x35bc19490a4a153) (w 0x40e410285bb047a 0x3d8470f8e190b0e 0x383a70cc1e30362 0x179c6ea45878b0e))) (q (q (w 0x37561e4898b0752 0x366a5bec3cd16f9 0x220a6cdca45142e 0x304c3bd50a58306) (w 0x99430481e70ef7 0x942fa50ab8742 0x266c5b782fea15b 0x195a1bec37d16ae)) (q (w 0x1c1c2ce85e30b22 0xaec5a68b7496df 0x228a5bac183055e 0x72c07e50afa0e6) (w 0x2d2e28c8b4aa163 0x167c2af8f1d1641 0x14c32a4f1d83a2 0x1cd639a83c0a167)))))) (q (q (q (q (q (w 0xb8a733c0e11ccd 0x21c43ce87f50cc6 0x21d2331ccf510ee 0x33fc5a947f59cb6) (w 0x157c67085fb0956 0x3b7c58c4cff8b3e 0x134c00a4b199d76 0xb9406c8b4889a7)) (q (w 0x42de62c889ca16b 0x154285cc4fb1145 0x122c25c4f039e06 0x29344248cfe8917) (w 0x2bf267fc87110e6 0x13dc4834afd8cba 0x1aac2858dbca177 0x1aae0f78a0a8a17))) (q (q (w 0x282e7f38b111711 0x402285ec3571b25 0x1f5c5a950098df2 0x1941ff80e11446) (w 0xa7442a8ea29447 0x2ca659489de90ab 0x1e1285fc9cd19e9 0x2bf417250c186b6)) (q (w 0x25b428a8a5095fb 0x294634b8cb1192e 0x1552861c357114d 0x12ac03783751022) (w 0x3552492d0c3124a 0x138c31e83450ce2 0xfe4427852d17b6 0x32cc06a88dd0f7e)))) (q (q (q (w 0x1bc58483751556 0x7846f589090956 0xdd63ee829b124a 0x13ba492cc6b160d) (w 0x2c2620e8b078a86 0x1f726aac4e51bc9 0x1c1449050c580b2 0x354474891511ba)) (q (w 0x155c28e90a49243 0x431e8368882a14b 0x17344ab8965045d 0x432627d8894845f) (w 0x4212865c4f3120d 0x11f46e9855112da 0x21744be869719ea 0x17e24b6c8671026))) (q (q (w 0x2fec1138dd38c2e 0xa0c6c55085820e 0x3a9461380270876 0x107425e401d803a) (w 0x26ec4a94d8b8c2a 0x3545744ea59afe 0x19fc2d18e2895d3 0x433e0f78ecea19b)) (q (w 0xb5c4a150d19f8e 0x338e1858ce29287 0x434e0f782a7042d 0x17344ab896515b1) (w 0x4356320857695b3 0x338e3ee810719c5 0x41c5fd8b831e35 0x100c6af8d7ca1af))))) (q (q (q (q (w 0x43662af85771642 0x1aac79c82a91e19 0x6fc5fd8ccb03de 0x3c33f90d7020e) (w 0x582665c30f0b4e 0x14ac050816302ce 0x59e1ab8d508143 0x3c6a86cc1c721b1)) (q (w 0x41c5fd82f90cee 0x1f0461b4f1b861e 0xd6c3a5875112ca 0x14741ae8c10986f) (w 0x22747758b2ca1b7 0xc6429f8547075e 0x184c65e8cb5205a 0x169c0078de90dea))) (q (q (w 0x2d065a08882875f 0x1dfa72ec29f1cb9 0xe5414b80251d3a 0xf0417282e30732) (w 0x205c3e1879d0776 0x12ac1668d1d0aaa 0x1a6453150dd9136 0x43741d750df8a2a)) (q (w 0x454804888d06ae 0x43866e08882a1bb 0x41b44418add1e35 0x438e0078d5b112e) (w 0x1af4790851315fd 0x3c6c35583450816 0x41b444182c7020e 0x225c33b85590b9a)))) (q (q (q (w 0x169c0078d0303ea 0x172c48041f5861e 0x147483686bd112e 0x2fec7718883068a) (w 0x7d431090e309be 0x21e20fac30f0b4e 0x71c66588971096 0x212440990e121ae)) (q (w 0xc3c0fa886510ce 0x139425590dd0fba 0x25fa0fad009111a 0x46408b879d12e2) (w 0x1f7443b82cd06ae 0x22344ff839b1a86 0x152c68e867f0e22 0x169c0fd86af0c5a))) (q (q (w 0x372436a46ab9cb2 0x340c2bb85fb034e 0x172c2e688970abe 0x219a432c2cd0d2e) (w 0x1a5c43286b714da 0xa0c31c48658956 0x180c0c1884307ba 0x34741c98d210902)) (q (w 0x26844a946399136 0x25a428a85190c72 0x220c2558e590d2e 0x340c7cd880a8c73) (w 0x173435988970a9a 0xd141b083630c72 0x12ac72c869710ca 0x17ec3fa86d490cb))))))) (q (q (q (q (q (q (w 0x173435988971a06 0x71c6be46d58d2e 0x19dc5bc8a008feb 0xbe411681ef0fc6) (w 0x220c0838bfb12a2 0x1f744f189690a3a 0x12ac355831510ca 0x169c33f83450daa)) (q (w 0x220a36ace590d2e 0x17344b4851d04a6 0x42bc44f86970956 0x40247fa87091cb2) (w 0x13dc44a8cb9110e 0x224c0fa86aa84a7 0x13dc44a86ab89e6 0x15646f38c9a8fc7))) (q (q (w 0x25f46708a0712aa 0xa5c2fd862f12ae 0xef46b2880d1016 0x1bbc72c839b0aaa) (w 0x347425587e3215e 0x169c27988931136 0x223427b88951972 0x4214441462f84a6)) (q (w 0x396485786971b52 0x18bc44f86f51ae6 0x19fc2b18253111a 0x22542d38cb9110e) (w 0x1b0c6af425389ee 0x1fd420185770c82 0x157c6818d5b038e 0x32e42d38253112e)))) (q (q (q (w 0x2192129c4f7112a 0x13cc44987e303ea 0x7d627b88950b4e 0x3b741dc825d0365) (w 0x21dc02281170f86 0x22341cd8d431542 0x227c1d787091cb2 0x78416688a303ea)) (q (w 0x13dc44a82530fba 0x15fc2798cb91126 0x6ce44d81fb1a3a 0xb940fac1192159) (w 0x21dc129c79d05c6 0xe6c317cd431806 0xd5c16683af1cb2 0x7ec4da830f0fba))) (q (q (w 0x37921d7c62d1bc2 0x7ec1d788d903c2 0x7846f043af861e 0x219435588d890cb) (w 0x7ec18a83af113e 0xc647e88319061e 0xebe01287248633 0xb9477b8ec10232)) (q (w 0x1e74517811705c6 0x1aae1668d1d0f52 0xc641ab84fb0365 0x7bc33b8ece90cb) (w 0x220c0838bfb05f2 0x1f8c1a2835d113e 0x21943ee84fb0366 0xed418c85a70cfe))))) (q (q (q (q (w 0x281c0d3827a8fc7 0x255c4be855916fe 0x180c406880b19c2 0x35942aa85fb0c0a) (w 0x225c25588830692 0x1fd444f84ff0736 0x1c040f08e59112a 0x224c37784f7068a)) (q (w 0x13cc65c81b31146 0xc642d38d1d09f6 0x2c9474444ff8fc6 0x214432f85c48fc7) (w 0x15643f1885d12fa 0x17ec302860319c2 0x25a428a8519217e 0x1a5c1668d1d0956))) (q (q (w 0x1b5445145c58b9a 0x1c247fa8895113e 0x2234449870b0df2 0x13ec2798cb90366) (w 0x1f320d9c31909fe 0x25f482c43198e36 0x352431a86591086 0x1a9416c8dbc89ff)) (q (w 0x8cc07285928cbf 0x6240bd40e5958e 0x1c6e27b90c88dab 0x350a0fec2cd03f9) (w 0x1f361ab81fd10ee 0xb9414680451ce5 0xee47468a2f05c6 0x34743e187a90f3a)))) (q (q (q (w 0x2ae23f1c357059a 0x1bae02986eb044e 0x1e74431811901b5 0x36e0d882cd1a3a) (w 0x1fd668e83611f79 0x219659c8ecb166d 0x100c852848b1719 0xa0c5cf8cfd1026)) (q (w 0x33d450785cb10ea 0x17ec446854b217e 0x13946818bb316f2 0x18b433f859f0abe) (w 0x6cc27d88890956 0x111462c448b8e36 0x3c7411482db0fee 0x122c72c8fc11b62))) (q (q (w 0x3427d888d0d5e 0x1c6c6818bb3000a 0x167c2af84e50366 0x782114c62d0cfe) (w 0x78633f87051ad6 0x220c2e48b4d1ad9 0x33d44378965143e 0x396426d84df09ae)) (q (w 0x41ec5f886170fba 0x228c114889f1c52 0x17ec5d9800503c2 0x19fc2af859f1a06) (w 0x13ec44688870366 0x17d20f0c71b09ca 0x255c5268dff003a 0x21bc43887790f3a)))))) (q (q (q (q (q (w 0x19dc7bd401d90ee 0x17ec1c986eb07c6 0x19fc67a85b512a6 0x2df438d88a30366) (w 0x22340c188870e12 0x46400e422989f6 0x1c6c47e88830452 0x6c4166805d1146)) (q (w 0x22240f088970fba 0x22343848cd70366 0xeb4816401d89f6 0x223438d801d1cb2) (w 0x45c55a401d89f6 0x1cc43bf8c270453 0x213c422886312ae 0xeb444585fb0c6a))) (q (q (w 0xd3c1b086f90232 0x17342e288051cb2 0x347400e889f0956 0x228c38d888d1136) (w 0x1f740d882cd00ba 0x13ec44481e1112e 0xa0c570401d8366 0xeb41f083df214a)) (q (w 0xd141b183610c72 0x227c25585cd100a 0x742d186910d1a 0x222438d888d0fba) (w 0x225c0d9805d1146 0x249200ec4fb03c2 0x25945268d1b022e 0x18f41ff8845108e)))) (q (q (q (w 0x21e45cf8a5514ba 0x221c44d8d1d10ca 0x227c2e684ab0616 0x18f40c48b9e8917) (w 0x12ac85288111092 0xbaa2dac89f0b9a 0x144c28e888306f6 0x16d437c848a8b8b)) (q (w 0x122c66f8e588917 0x12ac2e685b50b8a 0x228c00e90cd113e 0x22240f0889700ba) (w 0x1c6c27d888d0366 0x83c767401d9bc2 0xe0c5f08f5b1f8e 0x78638485a30cfe))) (q (q (w 0x3d044418511216d 0x187c67584ab000a 0xb7418d8d050e22 0x1abc1da854b0cfe) (w 0x222400e829b0c5a 0x340c2cf855f0366 0x144444e448b8e36 0x2f540e685770be6)) (q (w 0x350c72c861f0c42 0x3d04421888312fa 0xa6c61084ab1b7e 0x157c0d98889003a) (w 0x1c6c68185fb0b3e 0x3382245c48b0fba 0x188428983f90cea 0xd1456e86bd09da))))) (q (q (q (q (w 0x2594083871b1842 0x3a041ad8fb689db 0xa6c68e89f5077e 0x1f0c4b288131d42) (w 0x37444278845109a 0x122c44b85cd0956 0x74444889b0e36 0x204c22c448b8366)) (q (w 0x25b44c888751d42 0x347434b8d43192e 0x17160b88ce68b6b 0x13b417545c9868a) (w 0x2a1c1dd85130f76 0xe4c2b181070b92 0xbae0d9871b003a 0xbac441835d1681))) (q (q (w 0x40b418d86770726 0x396465e8dc7196a 0x1c6c1da857f0b6a 0x6cc00e88891136) (w 0x21e2175c89f0b46 0x40b2276d01f0302 0x168c38d8cb502da 0x16d6245889f02db)) (q (w 0x1a5c2768a311105 0x172672c84ed8736 0x222438d82eb0b6a 0x122c44981b3003a) (w 0x1c6c0b685c885d7 0x227c0d9801d1112 0xeec3598a4682db 0x350c43b87c30d2e)))) (q (q (q (w 0x16d638d801d0736 0x3d0444181070b89 0x193c24e828304e2 0x40b4326831b0cee) (w 0x32f46e38613196a 0x5b42da8e590dea 0x1c6c2b182eb0b96 0x6cc00e83b51842)) (q (w 0x5b6245889f0b46 0x13b458a8f851139 0x2b7430a8889020e 0xe6c34b8a311106) (w 0x6cc2af8dc71cb2 0x340c30b801d1842 0xe6c3e687dd0e36 0x225c2af8dc71cb2))) (q (q (w 0x2224245889f02da 0x41720b6c01d0366 0x13ec0b642eb830a 0x53e095814e82db) (w 0x2c82245c72b0fb9 0x14fc65a44ed8b16 0xb340d88f828b17 0x40608087dc8b6b)) (q (w 0x22720b6c4f302d9 0x8cc2ca82d50a16 0xc6c4608a611dea 0x1a8437789fd0c42) (w 0x157c2cf8d031f82 0x6cc27d88971146 0x741da8c210e36 0x3e2444f450b82da)))))))) (q (q (q (q (q (q (q (w 0x39641cd8baf0b8b 0x157c0b688a31112 0x1c6c68185fb0b3e 0xed40d98d050636) (w 0x1a947b245c9803a 0x340c61085c90d46 0x341418d88c10e36 0x228c00e83b50366)) (q (w 0x17262af859f02da 0x277467e82f11891 0x341418d85c90bde 0x228c00e83b50366) (w 0x17262cf855f02da 0x1b322f9c5ef1735 0x14842658d1705de 0x1c042e246398d46))) (q (q (w 0x228c68185fb0b92 0x6cc38d8889112e 0x142c72c839b02da 0x41a200ec4fb003a) (w 0x14b4457450b8dde 0x228c02e8de48b8b 0x158c0b681b309f6 0xd7438f401d803a)) (q (w 0x6ce005845282db 0x3b92229c35d084d 0x23a22e4c6150ffe 0x5b634b88af02da) (w 0x1936474835d115d 0x31405f82490149 0x2fe0088bee814b 0x207a346cbbd120d)))) (q (q (q (w 0x5405f46eb92ce 0x128423d8432802b 0x23a205fc8450fae 0x74346891114ca) (w 0x1cae3018d6488f7 0x157c27647318fca 0x150451f44ed8b3e 0x157c52f47cd8c3e)) (q (w 0x219627984fc90c7 0x222600e888789ee 0x164a445c1150039 0x43622c9c5970c52) (w 0x18a63ee90cd0616 0x42407a81f11711 0x2dfc0078bb91e0e 0x227600790d315b6))) (q (q (w 0x42544888cff19e9 0x1c142fd8e5909e6 0x167c6828d031b62 0x222400e805900de) (w 0x367c3ee90cd0616 0x19dc5bc861080b3 0x34e45c4822d054e 0xdec08389e11772)) (q (w 0x402444e81c5001e 0x19fc18590cd0b4e 0x184472288ae8c23 0x244448a8909034e) (w 0x3fd42798629113a 0x19fc02c85a72012 0x1f74866830b1112 0x21fa02cc01d022a))))) (q (q (q (q (w 0x18462ab8a8d095a 0x18a628a869912d1 0x21fe7a2868f13d9 0x132c16a83410685) (w 0x185c2e48add0466 0x157c8488d031766 0x19fc27988c3177a 0x168c44487dd003a)) (q (w 0x21fc3ee43439116 0x217e02c885e913b 0x152c3ee84f308f5 0x11ee6cf888900b2) (w 0x374a1a1c88b0686 0x19fc62282270456 0x22241a187dd061e 0x23060838bfa8457))) (q (q (w 0xd0c3ee830f0456 0x71c86a8d028457 0x1f744ff88890abe 0x8ac46cc5a70cfe) (w 0xe24388422b8686 0x108c6168b8891fb 0x165c10e84510e22 0x9cc31186211c02)) (q (w 0x11460838bfb03de 0x2fec17c862111f9 0x152c2288677020e 0x1f744ff830f00b2) (w 0x8ac1a185a70cfe 0x41c3ee48fd9112 0x1554117880c9203 0x244448a89090956)))) (q (q (q (w 0xd141c4871109d6 0xbe411681a71c0e 0x24045fd8b8315ea 0x23f4670866f0cee) (w 0x222c02c88890a96 0x19fc3ee89ff061e 0x23f611583430b4e 0x152c2af84511a05)) (q (w 0x27fc18780591112 0xd0c2d3867f0fba 0x17e2115c8fd0456 0x240433b81a515ea) (w 0x31142d3888919c2 0x23643ee830f0cfe 0x69430b88c0834b 0x23020d2c7dd061e))) (q (q (w 0xec4388434384fa 0x19dc5fd82f90712 0x6941a18ce11202 0x19fc2d3830f13fe) (w 0x164444854b0fba 0x4545de41a58456 0x22243ee8d0309e6 0x521a1c01d034a)) (q (w 0x3c76b85110142 0x1f7413e8add020e 0xd0c115861f001e 0x69408a847a8143) (w 0x25bc79d4107803a 0x4600881b284fb 0x21ec08f41b389a6 0x9f467880d50302)))))) (q (q (q (q (q (w 0x36f426581b31e76 0x41c00e867f0abe 0xccc3ee82d5034a 0x9f6115833b067a) (w 0x9f4199c4f30d19 0xecc82c88770ea6 0x152c3ee85fb0c2a 0x8ac0d28107003a)) (q (w 0x1a5c444885f00b2 0xcca050c0a11cb2 0x152c3ee80a11a06 0x425c44481a5003a) (w 0x7408a87dd10fe 0x39640b689148143 0x17ec488907b0862 0x23a44688d031fb2))) (q (q (w 0x1f7400e888b177a 0x13cc05080591112 0x1a5c1cd8a30820f 0x245445788e902db) (w 0x311472c84f3022a 0x7402c80a1197a 0x19fc3ee830f1112 0x414c56941a5820e)) (q (w 0xd2428d83fb0efe 0xeec8158297051a 0x251c0868d1d128a 0x12ac4ed897d140e) (w 0xffc5e0422b8736 0x2db43f287c90bb2 0x1ef43e08a4d1026 0x25f44a38a070456)))) (q (q (q (w 0x243448884ab13b6 0x34742bf81151212 0x454457422b8736 0x13cc554822b04fb) (w 0x28402c8889003a 0x1c444318e59034a 0xc3c02c88890a96 0x169c33f87dd13fe)) (q (w 0x4362115c1a5020e 0xcce2d387dd061e 0x23a4488906d1211 0x13cc19dc915115e) (w 0x8ac79281150666 0x7408385a7034a 0x28402c88890fba 0x286586855080b3))) (q (q (w 0x165436585090029 0x5f2083c6a10dde 0x2b020d2ca2f0726 0x242435782cd1242) (w 0x3fd4468806f076a 0x46c02c82dd022a 0x2374560422b803a 0x2344037822b13d6)) (q (w 0x242446182cd1fea 0x46c02c82dd022a 0xd54823422b803a 0x6dc1a28bd28667) (w 0x1db47e3806501c2 0x7ec7ad825b219e 0x168c2df87010636 0x46c68e867f0afe))))) (q (q (q (q (w 0xcf600e805905ba 0x6dc0d888491e65 0x6de1dd8a890f7e 0xd0e12e82671761) (w 0xd0c74a81fb06e9 0x12ac0db8353068e 0x22bc296833d1222 0x23a41cd8a290666)) (q (w 0x15fc08681110456 0x243446182cd1a3a 0x16416e81151212 0x45485d801d0236) (w 0x45485d41b7803a 0x434418d433d803a 0x168c2df87011eb6 0xb7400e811b0cfe))) (q (q (w 0x11742ec434380b2 0x2a344a387cf0f56 0xd0c48884ab1eae 0x281c45783450a5a) (w 0x23a41cd83330776 0x230c3578d1d0afe 0x7402c8115121a 0x248429681e08667)) (q (w 0x3fd44688dfd11ba 0x21dc19e8333076a 0x27dc3ed88130f72 0x1e943d389630f52) (w 0x1abc16681b70f42 0xb7408a89091186 0x6de00e811b00b2 0x2a3465088851221)))) (q (q (q (w 0x78628985210a52 0x36648168ae71221 0x1bc46885a703c2 0x204c3dd811f1636) (w 0x3d743cd89f70ea2 0xd54086811105ca 0xb3468e88dd115e 0x1a84377890d1186)) (q (w 0x13dc48381b71cb2 0xb7408a822b11d2 0x35e400e811b00b2 0x1bbc00e81151186) (w 0x2c7a0dbc1b71cb2 0x7865a1820b1f2e 0x1b0424886231a0a 0x33f45908ca10be2))) (q (q (w 0x340c26d85210a52 0xb7408a84f7120e 0x8ae0db801d00b2 0xb74248862303c1) (w 0x131467541e180b2 0x1fda199c55f000a 0x41a408385ef066a 0x19fc119842b130e)) (q (w 0xcf62cf855f1de6 0xd0e26586a31a2d 0xd0c5cd85ef1941 0x3419e822d05b6) (w 0xccc0e8820b18f2 0x19fc6828ef303c2 0x16416e81151186 0x7862cf855f003a))))))) (q (q (q (w 0x360c6c482791e19 0x133432f420b8856 0x2d0c11981f10892 0x72410584910c46) (w 0x23a453288d11e1e 0x78434787050dde 0x167c2af88c30cfe 0x241c21889111a06)) (q (w 0x7408a81b709ee 0x39e446841e18456 0xfc43d281f10fb6 0x76c1a0865f034a) (w 0x12643118b430466 0x230c33f84950922 0x10c448884ab1a06 0x16408a84f7120e))) (q (w 0x167c3908a99003a 0x2c8426b83f90abe 0x1b2a0d2c1b703c2 0x23a416d870506e2) (w 0x23446758fd9001a 0x16416e81150cfe 0x9e62cf855f003a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979735667294212),(5,119860593524869),(7,163),(8,981900731069595794),(9,9335174010317412245661),(10,14631420108),(11,63475837468670134038831197),(14,16711999512),(15,115759333264102050753077272),(21,4828476134962264234462901205556925385846882309),(22,7674638256168252850309),(23,6789194545579406041221),(27,108313439338637),(32,37728668508700704392643821735495566170989969915948),(33,99143944944950097314693188),(40,999908531435208839),(41,74357719601440902302081201),(44,16711999540),(46,139103523110999),(47,15385039450175134900229),(56,99135717629535927224434704),(67,92369178460297),(68,131956429430928),(69,25636626491),(70,47193029724323313617874886896212115460),(71,436899744141484052),(80,572017632325894206),(82,515044717463179285298995593348),(95,1873559574641500228),(97,7674638256168252833927),(100,126113985115242500),(102,619044376919515665840421159092),(103,12081062043),(104,116010960257179),(109,130870131137938629264220189),(114,40878466961410819600947843893285896328),(116,9445818439365111021713),(117,999920074092650643),(123,8117414155484079988869),(124,55617266207344130883035289),(126,7121289988698641997957),(127,136349710721158),(128,10268876852),(131,9408979025201760682172),(133,810733705035423879),(144,2150185509078721655943255445323820),(145,1008912431551160473),(150,105563317526592),(151,1477234008655077393),(160,9224358429639392583858),(164,11806335077677747380245),(167,10478448742390829391884),(170,58337681410423267861340301),(179,1387177409069359124),(180,8228238752157111845004),(182,572025878662881309),(188,8191340761509778399374),(197,9408852905718483189922),(202,631417429234187251788138356884),(204,6493974569610130817159),(205,139102919516317),(206,3689794720588882346055),(208,77380587377133459179102368),(209,21103644591356310488466182758950354988),(210,1139547610426294479),(213,4611978777144930140165),(217,609134811680946110720869097650),(219,1139547610426409174),(220,10773132750418941878276),(221,10773348923201055662084),(222,14315123789751604518916),(232,810742502202318980),(233,1026919682631073957),(234,1026915284316102788),(235,1026919682362613892),(236,1026919682631049348),(240,1139547610426294437),(244,196819964190727),(245,130868618288730361685024776),(250,391833510425591829),(251,126455515512999),(252,126455515504774),(254,15975173135897138208809),(261,345767763420913975383280658078245515100329),(263,1121523314164293729),(264,16644251744),(272,6247229765882245932743214602797062),(274,307041168638452088749129302044),(276,1787976885251129348),(277,1139547610426351830),(279,15385147569556372815908),(280,9445872508950931792053),(281,102266259734690),(287,307041168638452088749129244700),(288,1657386790648389669),(297,130869429976997551679963160),(298,633897844408075202315341512864),(306,170427658133519),(308,999885439275049102),(310,129359121261711106125381646),(312,105016045478050),(316,2821384591357951938334718625013650061890822241),(317,59152937974807478921969944492704645156),(318,117658213384217),(336,61146779990770190921103793021832724496),(337,277330607474187983474303238160),(349,1085473625552068770),(355,6789217068525882196125),(365,102266662445202),(368,1387141674136010772),(373,936832844864520327),(384,584376917884796147473245946020),(390,1148555359436914863),(392,101715093651496),(396,252565762797351157964002607108),(404,170428396429350),(405,1720444884831576111),(407,155039394127890),(408,126941712344346214680379418),(409,74357498236007317843329157),(412,4169401060401426366472),(413,623994323761687709795039846486),(415,105015844151461),(417,9335160513814328991922),(435,38085074315869460290191404),(436,77078097884002595636527261),(437,1603350193599430733),(439,9445602261633315610769),(443,1139514621251829917),(446,631425893449098647704700362900),(455,5111761502976050173715964948095124),(459,16644841496),(465,9445602263833278414911),(466,1139516821147631763),(467,1148524020670759074),(471,14942159957622517809158),(473,1144045709878091962),(478,3579028674008131797040),(489,15033639008),(500,1459221259950268420),(501,9076883578784258318534),(502,761199606222610503),(503,594278925196855526843680432263),(505,126458200121478),(506,950348591616016516),(507,124809201172684),(512,193520556802127),(516,125358017388676),(522,139654620258367),(525,13503584177088541343790),(527,9076798001593970188423),(530,69521130762137517467697287),(531,572025878327337020),(532,126457663250566),(533,1144046262788145326),(534,14056914439506230026321),(536,9335174030110903541857),(543,15053020595190753755202),(545,136898996650116),(547,77078356160951919358484642),(549,77380661402831324217852123),(550,572025878662783005),(551,623997044287571273169042440361),(553,572025878327336989),(555,130307430326404),(556,871547570499917299768749309996),(557,14021110831815758454861),(559,13429734148748914237484),(564,76473450290564718604460194),(570,1121523316177870989),(574,210015244754991),(576,1860056472676393039),(577,15054263609028738867262),(578,69826572509271),(581,10335969332),(582,7637744768020833730696),(596,13577312605488041173069),(606,1071984270166769830),(607,1148554810352246968),(609,140203907473601),(611,1837518131762454546),(615,140202431144134),(616,986406527840714899),(618,140204713058509),(629,9408965508355027689662),(630,1121523316177871012),(638,123159664394265),(639,314470926191660843605126840385),(642,16020111968969685379219464),(643,9408947493957323702462),(645,77078356174465468966076578),(648,17114554525),(664,1148557009912447198),(665,1148550411634614491),(667,1013423728363954336),(679,169877298159636),(681,235851754471504),(686,262463237744544753136515039236),(688,15436906723),(690,1080994217999442092),(691,71946615422696261560994911438455848964),(694,77078245480472634096861318),(705,1139516820946182196),(707,463926291117547561),(708,279807698139001511263187812377),(709,9408961006405741666401),(710,3579082717203525869585),(711,1441220604597764125),(712,9335137994714264248482),(713,42207978933214922353554044360693432480),(714,1148557009912176828),(716,76473745654667421699965096),(730,4612140917728041410601),(736,1261037035473543173),(737,1657386790648406055),(738,1139532216121606172),(739,1589797059492626440),(740,75264524678141514033610887),(743,4612194980717128024093),(747,7674566190327542120583),(750,13429734148748914294828),(751,13429788193594314162220),(752,37480722248663321169739820),(761,76473118411324070645317837),(762,3209859582810577223684),(763,1135039063399170220),(774,115465919361883271978598478),(775,13503584176538181550126),(776,1585399019894218844),(787,1080995317645164718),(788,563009333559517264),(789,5152328798668263857952305454391436),(791,21104029974472660097447307751385874456),(792,1787965339506778133),(795,34156213174254881670037540),(796,626472017524212379006811938981),(799,18610368442077862137924355328336510980),(801,631425893670518123384370798754),(804,636374026570292702559656312968),(806,7896071240446439505981),(817,314474552969025094856703647780),(818,1878068121400131634),(826,124809335308436),(832,136905774579798),(838,68917036823248722171969561),(853,1072088114281993257530836820006),(854,869294245831483545),(873,4686022494356817879087),(874,999905232900202638),(878,77682892857727284460273842),(879,3579082725450198794288),(880,66498484090639526938181777),(884,1153061708313116862),(885,13023973341918680359004),(891,1112493574183149725),(895,1076487318427664544),(907,1751936540138848260),(908,999903581619593363),(909,16710893592),(910,3023129),(911,572024230267854908),(912,9335097462319832473764),(913,77380661308229890432319645),(914,1823994134176776196),(915,8153969846717652795440),(916,1842008532686258180),(917,4685981954811802279998),(918,14352044306644888666156),(919,139652339056665),(920,65799361937179488462671738836804452414),(921,138555176222745),(922,34156213174242234870497328),(923,1445717610041311280),(924,62870636653085369849487502),(925,15089733919008555704326),(926,3318029),(927,3514641),(928,13577312588992682000429),(929,3252501),(930,2435204420304856203268),(931,2398355979150169522201),(934,1396172513696170031),(936,3514649),(937,3547417),(940,3318043),(941,3350811),(942,3416349),(943,3514653),(944,3547421),(946,3252517),(948,3350821),(949,9445872508950931841197),(950,252559716987521837668862312452),(953,4169148829135479668753),(954,3481897),(956,3547433),(957,8620969961438410949266135018946574),(958,4169256927621164466193),(959,1783483730447679532),(960,126035017979635242799349786),(961,1819512527466643500),(962,1842030525603495980),(963,14352044320389790793794),(964,59485508672314747789346716269643661378),(965,13577312604387119865903),(967,4686022494356817559590),(970,15385147558008749203476),(971,3449141),(974,3547445),(975,2548009),(977,3137847),(980,3547447),(981,307041169708493860410606764060),(982,14942340130748496445506),(983,1801489334743490578),(984,68916889231285583149793437),(985,123314344715807602564980802),(986,119697677108564913964982318),(987,963850593599782998),(993,3547457),(994,3252549),(998,77380661434359820211380431),(999,3318087),(1000,3318109),(1001,32038969451239472898449412),(1004,3023177),(1005,3481929),(1006,1474612),(1008,15101247574),(1009,1072093857122443853181500211253),(1010,14610298737421724516418),(1011,1032519373351505834276999733268),(1012,8892267488468502978700),(1013,13134568224770857803817),(1014,51177427936563469212387987540404125700),(1015,10920927384338631565337),(1016,136354073264332),(1017,7707949533025430227676074886512748),(1018,309517048606306346713332465668),(1020,3514711),(1021,3023159),(1022,2213848002167801323540),(1023,125908712800453),(1025,17613609726801040847736056702350442500),(1026,4612194980714644938793),(1028,1153061709319733421),(1033,3514721),(1034,77380587633869427754893516),(1036,77078282130749906077515828),(1038,117659018788889),(1039,14020097521898996146268),(1040,3481957),(1043,4169401045559898611737),(1044,3449191),(1045,3481959),(1048,277331515939669825596911108140),(1051,118210050556051),(1052,435607954930828453739312696836582212255750),(1054,828761848245551251),(1060,3481969),(1061,13577366650332836798481),(1064,1860053722890649650),(1065,828761849185247365),(1066,34156139261143708042731537),(1067,106113812078644),(1068,34156139337704901708029969),(1069,33854018585804027250196524),(1072,115461677079162465094197310),(1074,136904230830105),(1077,227057674493990),(1078,1153060608666992797),(1090,1148557009912471759),(1091,16710893593),(1095,548888),(1096,633902376256387104909458383001),(1102,139104932306996),(1107,508960088569380905),(1108,86321931657268),(1110,138003474448453),(1116,37783101291044111588532241),(1117,1788082988123365396),(1118,77380587638373577205080233),(1119,633902378470275642223826190543),(1122,135254830145734),(1123,125358017388679),(1125,1153061709319864508),(1126,1261037034399662085),(1127,13209454080476299665487),(1129,279807093676109723846278717476),(1130,72541157559089942221217816),(1133,77380144848943670346965168),(1135,1035947775090065607),(1136,594278926303732231058777817224),(1137,115463336817712947876102152),(1138,126454038577239),(1152,10537312308),(1154,136349240836228),(1159,1148550411634647206),(1168,41377089711675725032028011960673501205),(1171,15100739608),(1173,1843224),(1178,9076870068535266394247),(1184,136900472274968),(1185,103366241058963),(1186,175930383802416),(1187,1720444884227842110),(1188,76473782579684604398510133),(1189,10920927384338228887560),(1190,2892057),(1191,13208377720165357707305),(1193,210015244755006),(1195,3416421),(1196,9408884439714182652111),(1197,108313439240333),(1198,869298094323679385),(1199,623994323909329235072704127109),(1200,3383639),(1201,3383607),(1202,3416445),(1205,563017030879158364),(1209,51510160965148391581751650419803832326),(1210,1071984270166614182),(1211,945894393560868001294238335014),(1212,1657386792527863856),(1213,1153061709319864540),(1214,3383679),(1216,38388006967749042118557776),(1217,11363757328498918924313),(1218,101715093749800),(1219,1148557009912430812),(1220,1153060609405583580),(1221,106115691282594),(1222,77378373754334915199254673),(1223,1148557007965921468),(1224,4612235513111626752041),(1225,1148524018187575438),(1226,1157562001888608320),(1227,2271904730338006202848682145497134),(1228,1148557009912299708),(1229,1148557007965921461),(1230,4169428084752466501714),(1231,3137889),(1232,25703489616),(1233,9445881521099733917889),(1234,141295700901952),(1235,9335174030110769250488),(1236,1400652473018236964),(1237,436899746759098376),(1238,436899747228958790),(1239,2892097),(1240,21542740048),(1241,4611978777144930369544),(1242,101709120864280),(1243,9445881489759491457177),(1244,210015244730433),(1245,3137857),(1246,563017030140919868),(1247,855770251199193230),(1248,3023201),(1249,1270066224088440850),(1250,1112492474403037332),(1251,869296994543542434),(1252,124825391359385098214801449),(1253,136354408882380),(1254,1724940787072729168),(1255,3023207),(1256,136349710721076),(1257,9445872508951536042172),(1258,1153060608666992819),(1259,7464738912279247243005853398540305),(1260,4612194980717195272240),(1263,262470492037476332793191841836),(1265,103366442524819),(1266,896315842521899142),(1267,626472622134718654160500687036),(1268,1139516821416157346),(1269,1139543209829220509),(1270,140754468380829),(1271,5192923322692747408753945948192913),(1272,175934678769712),(1273,436893148682633264),(1275,3416373),(1276,1080966726785761424),(1277,8412706209390170570900),(1278,1148557009912398008),(1279,9445854497302006636713),(1281,1139543212379906212),(1282,3383655),(1283,210015244476478),(1284,9335052421375286984858),(1285,8117414157133615865990),(1286,891790800672841767),(1288,4685981961958627721264),(1289,9445602263833815302289),(1290,85838345315539249942134796),(1291,3121461),(1292,37783433305389451108917273),(1293,3121509),(1294,1391681012522254396),(1295,14020097521897922011165),(1296,1445688469291941908),(1297,34156139355750087683940357),(1298,10920927384338228887577),(1299,2427757314625427521131420197290360325654658785941957787654),(1301,226503757905980),(1302,571992890830897190),(1303,170428463489062),(1304,4612235510912603635741),(1305,3726512548007251353608),(1306,1148550411634647175),(1307,2629929),(1308,5152286701149666042906179533938824),(1309,76775054650753708889211022),(1310,8449626711987857039533),(1312,77077913200359937154424884),(1313,227062506512466),(1314,11363757328498919055401),(1315,572024229395660862),(1316,1044961019980849285),(1317,11363649245956354228265),(1318,3449161),(1319,53331683213320),(1320,1416267478904474746426018125508525269551751176),(1321,53331683229704),(1322,83572547723273),(1323,572024227046506534),(1324,11363649242107861958661),(1325,1031448572636569773),(1326,508966136084504593),(1328,1139514621721690274),(1329,4612235510914415722556),(1331,1337631219118637104),(1332,180333934338116),(1333,1585447395251560456),(1335,563003285842878534),(1336,1589839394113216572),(1337,169328817643556),(1338,11990861078954968186946),(1339,9371945894126522990734),(1340,2695479),(1341,210562987032656),(1342,10920927384338698674214),(1343,1396185707835727910),(1344,23623245921),(1345,4612172460519632535612),(1346,194068164886588),(1347,436899745752399932),(1348,2398355985748044693540),(1349,2398355985748044693524),(1350,193521630584924),(1351,123159664853088),(1352,9445818464106941382829),(1353,1661854653530554376),(1354,4612235516959917588540),(1355,562985691710398502),(1356,1044961022799282309),(1357,1441220604597739537),(1358,6936818032816577216652),(1359,1148555905367113890),(1360,572025876515299366),(1361,9445602261634255175837),(1362,76169411036720840517574803),(1363,3514697),(1365,34155733378734739530481672),(1366,2951794330158475034632),(1367,34155733387751284634075144),(1368,76473745654672370307825840),(1369,193521630584849),(1370,1787965337157812228),(1371,633901772789227611178028703764),(1372,633901471333153050184327233708),(1373,9298023808193461977243),(1374,1148539963320828061),(1375,9076816018191838306482),(1377,1711436586065436741),(1378,97867072176275),(1379,1040433780048076967),(1380,1720480069539807342),(1381,63474551769304308966083993069517905969),(1382,1477242806694625288),(1383,851250156950790173),(1384,66498041319243261519470732),(1385,436899746759081992),(1386,1477242806694625348),(1387,1612459097813557295),(1388,15385147569556373078084),(1390,851279847053607069),(1391,563012082002829357),(1393,4169450602750603296816),(1394,508960090381402120),(1395,14906410425567597305916),(1396,153941628231705),(1397,2531609),(1398,3984951637365066612804),(1399,1010196854899879905402200621122),(1400,1612420065151172646),(1401,3800484180132679155720),(1402,828761849185280148),(1403,1148553160883421371),(1404,571992890159792166),(1405,4169401048307872243732),(1406,940927521757171778295085572116),(1408,436899743067701265),(1409,3579082725447514095624),(1410,631425288912419899384035377314),(1411,1108003719927685318),(1412,1108012516356276431),(1413,1148553160883396798),(1415,9445881522749001547966),(1416,990895282853224595),(1417,117661570228358),(1418,986391683225854100),(1419,180333933830214),(1420,122113314269300151913193513),(1421,122414069709916001290829830),(1422,153935184863237),(1423,95668787273862),(1424,1121523316177797284),(1425,703217044707567982593469292564),(1426,14020088513050473570349),(1427,1441187618913329169),(1428,1416263396679288190627311359769991481307529257),(1429,15385147566807594008612),(1430,9445818464106941358256),(1431,163279154610184),(1432,216195324652494868),(1433,1333091880732508185),(1434,1612349146651058246),(1437,1477242804882251784),(1438,8892267488468502978696),(1439,1400689310684733478),(1442,66497856833787026402869393),(1443,1085497268072390852),(1444,51177306242105847302383458256748167174),(1445,2576175538225075449395465035399212),(1446,869298643609600157),(1447,9445881521099733999806),(1448,9445602261634590720145),(1449,1477242806694608904),(1450,37783470270965980770877486),(1451,1148557009039663292),(1452,34156213174254881468710950),(1453,572019280922140720),(1454,77077913200372033191690400),(1455,828761849185206425),(1456,37782916814594527581405220),(1457,63140865380791356107833936900438474781),(1458,77380144655277889709949088),(1459,9076870067985174544455),(1460,846777897163571353),(1461,23623114769),(1463,76473450461726245268234402),(1464,9224227824150620029085),(1465,846777897163235461),(1466,72845898068465885713244308),(1467,9445872513900143747260),(1468,9076843046387410083975),(1469,9445854497301805408425),(1470,348491019297543399918651723892460975571101),(1471,1022420481855627428),(1472,1477242804748034056),(1473,1022418282630906004),(1474,77380661420849018577494191),(1475,130302598029444),(1476,9798992004),(1477,34156213151733582917926950),(1479,1135012671898640540),(1480,572017630178164784),(1481,1153060609405583548),(1482,1612349146651205670),(1483,633901773785977887723682726069),(1484,66497856797758229383905413),(1485,8707908163813708087502),(1486,7748791668936527646594459767537743),(1488,8781650092566125265041),(1489,9408924972108614082722),(1490,2150190453584585897409895756611588),(1491,1139516821281816738),(1492,61146779985817524438604509915531132972),(1493,1720444885033402430),(1494,51177428023221085793878941840464576518),(1496,4169459609948045951024),(1497,609138741206458775317888958598),(1498,1130533264211607716),(1499,6247616059698279057990599152410644),(1501,9445881522749001416894),(1503,869296994543485073),(1504,218257487503364),(1505,13208440776058035019817),(1506,2150150837085292667578302660231172),(1507,155037179543579),(1508,1387164214594281513),(1509,1139540462862303411),(1510,1711436584052031547),(1511,68916667681155480130322457),(1512,9445872513900143747292),(1513,2213847999418284015624),(1514,9408654724793481052317),(1515,1950093276489261064),(1516,37783101282018770190213128),(1517,1441214007528095785),(1518,118209647976595),(1519,1116998822943662096),(1521,4686022496006085288016),(1522,1711436584052023325),(1523,572024227247931452),(1524,633902378470248625024578281678),(1525,1153060605445120093),(1526,1148554259388358860),(1528,616566985794377865346520776836),(1529,999903581619495047),(1530,1603411766250586180),(1531,193520556793885),(1532,1026918033095172228),(1534,9445881521099734130863),(1535,1612345298024710185),(1536,1139547059999326365),(1538,24763965520),(1539,9445881522749269713084),(1540,9445881522749135503548),(1541,9408979023553499766974),(1542,14942159953224739758086),(1543,13208440776058035019846),(1544,4169401060404111065148),(1545,1720545490481061935),(1546,9408924951217557602464),(1547,9445872508951535780027),(1548,9408965508355497582782),(1549,13024392226159095652360),(1550,3800484190579449045033),(1551,9445881489759759892637),(1553,13577312604388260847633),(1554,277330607695589446404865884176),(1556,1148557009375387855),(1557,76473265944715673285705885),(1559,1139542110049312935),(1560,572013781887369263),(1561,4169450602750603173905),(1562,76473450452700903064961188),(1563,1265580220942393389),(1564,14020088501504192159789),(1565,1711436584052072507),(1566,1148550409084174481),(1567,139104865722574),(1568,77078097884006443927306402),(1569,1612345298024448007),(1570,9335174032860353331369),(1571,69823149596710),(1572,1153060606586691772),(1573,170437120507942),(1574,77077913376038260135559344),(1575,1603340847884836932),(1576,14611406631727425667101),(1577,77078356174462170967818414),(1578,14499438108649850052614),(1579,1333122117302255641),(1580,5050891988826462662457761843183748),(1581,120960709066900),(1582,120960708673605),(1583,30527775260712291088408584),(1584,1477224662940590105),(1585,3726481021160122425364),(1586,14021128846212858257453),(1587,1441221708136063035),(1588,37783101322569309785456700),(1589,1477234009930588168),(1590,108312969494662),(1591,1612350795918622799),(1592,4169459609949858037808),(1593,8117535719683770228744),(1594,1333088032240345093),(1595,15385147562958698979373),(1597,120960708026389),(1598,14094897809208564785231),(1599,990910128676315293),(1600,210019539738746),(1601,9408924951217289167001),(1602,197368847499344),(1603,62870636653085369849487496),(1604,1720444884026376251),(1605,9335178527112722612397),(1606,99515802632216),(1607,4888607949871806898032869645623431),(1608,8892262985418631422092),(1609,1085494518219399313),(1610,1148557009375428796),(1611,572025876515250217),(1612,1148536116372553888),(1614,14905446628855839596585),(1615,1148557009375109293),(1616,981902380337037398),(1617,1445725305884565583),(1618,176480140083262),(1619,120960977502356),(1620,2398292928205630521352),(1621,1148557009375502524),(1622,8892375604550803300525),(1623,1085469776657268881),(1624,572025878663102524),(1625,130868618288730361684992008),(1626,9408961006405741690977),(1627,2941239),(1629,77380661402831873436385442),(1630,1148554810352263352),(1631,15089945617330784911409),(1632,21542740060),(1633,77078356174462170833584300),(1634,13577366650332836921392),(1635,4169401053807041126408),(1636,9445602261633785438353),(1638,1080987069898653895),(1639,193522435891229),(1640,74357719601440902302130351),(1641,140204712665245),(1642,1130504673687797908),(1644,1108007568553951303),(1645,18858385488),(1646,436893145997934600),(1649,1121502421094473780),(1650,1085497268072390820),(1652,1711436585126035547),(1653,609136625549358436973670629510),(1654,4685936901221194735624),(1655,633902378359595187678180262094),(1657,572024230268117084),(1658,210015244755054),(1659,9445854497302611009720),(1660,5192923328738667914020240177209492),(1661,6789122481387425898629),(1663,115763834747106866422882312),(1664,9335174032860353700024),(1665,1121527164602982497),(1667,1720444884832100431),(1668,1585335795895246877),(1669,1148557009912316094),(1670,58337681405932864185581713),(1671,226504764604424),(1672,126457864577158),(1673,563012082338471996),(1674,210015244632123),(1675,9224480049372071608498),(1676,4612194980714980483113),(1678,67),(1679,1153061708514443439),(1680,314468809833471633322033012780),(1681,1153061707238989984),(1682,1153061706232479919),(1683,9445881521099398504670),(1684,1391668916484743209),(1685,1153060608667033757),(1686,1153060609606557853),(1687,1153061708514320574),(1688,1139548160517439645),(1689,1148557008569901229),(1690,59489240620826537933863938024343281668),(1691,139648178307159),(1692,9187347846801680384148),(1693,138554573168781),(1694,31133566403653505653219348),(1695,77380144857964063606808745),(1696,1589806406750773265),(1697,210015244755009),(1698,1080994217999245484),(1699,9335137996365948010660),(1700,34156213174253781957345348),(1701,8449455563656137965702),(1702,77380587629366377950445736),(1703,633902378359608698477062373582),(1704,169328817643540),(1705,58337607600936672474448025),(1706,1761304),(1707,77380144857966262831538351),(1708,76473745681695617339662520),(1710,66498484090639526938230929),(1711,1135039063399170237),(1712,2695489),(1713,53332153065480),(1714,572017632325795902),(1715,1121532109519233172),(1716,72845344589573134576918664),(1719,1396185707030372393),(1720,1148557009375502556),(1721,9335174032860353724600),(1722,238057085739056),(1723,1441214007528095761),(1725,122113314260296803700711487),(1726,8560320677882342318244),(1727,1441220604597878837),(1728,77077913146324988097437841),(1729,1144046262788145329),(1730,16711680064),(1731,58488567378209362966962027421277470764),(1733,8892375605649576943782),(1734,887308094182588581),(1735,77380587593330983257620649),(1736,76473745681695617137934504),(1737,4612194980717128286268),(1738,77378373745327715944538272),(1739,114859759342613973703311405),(1740,77380587633858430155210914),(1741,37783433282871452972195881),(1742,8449347462419258081413),(1743,136900472651816),(1744,15385147558008279416877),(1745,131957436235919),(1746,107599010140683813456879657),(1747,828746454008995976),(1748,563017030140698653),(1749,1603411766250586148),(1750,1261030437329993745),(1751,950360688592978068),(1752,1148554809747972277),(1753,572024229797994543),(1754,9408961009155191931064),(1755,1148554810351878313),(1756,114859316620751259287593005),(1757,1720444885033427047),(1759,1657386792662081584),(1760,1585335794821365789),(1761,193520556802065),(1762,16643702808),(1763,1148554810352263394),(1765,131957302001805),(1766,15385147558008749203492),(1767,138003474841748),(1768,13577312604387119996969),(1770,42540448193913860576834153861061484706),(1771,9445881515600564813984),(1772,14906410421716554948637),(1773,4612194980717128286244),(1774,13503584176538181550119),(1775,732948758531360015135107252228),(1776,16710811672),(1777,140204377366732),(1778,704536),(1780,136905304703000),(1781,8412679160296561352741),(1782,9445881522749135691999),(1783,8818115686514758762544),(1784,136905774579814),(1785,262470492037476332790507159556),(1786,14906410421716555104297),(1787,1477234009930588228),(1788,5608377720134768689176),(1789,1711436584522055740),(1790,11363649242107862130708),(1792,8560118009301034123397),(1793,1153060608667254963),(1794,927853683961716870),(1796,9076870067985173766183),(1797,10920927384338698674184),(1798,9076838537839242788999),(1799,1396172513494868009),(1800,32039855025576994484535300),(1801,14093884498193834369086),(1802,279807395833728110513388732462),(1803,9408965514403885097150),(1804,314470623701919977375730573337),(1805,1333091880732491801),(1806,1391638675888308249),(1807,4685936921012739637289),(1808,1477237308465479748),(1809,1391638675888308232),(1810,9445881521099197178046),(1811,71335183677961894102401192),(1813,10773348923201055662093),(1814,10773132750418941878293),(1815,188023401308247),(1816,15089914069593136472110),(1817,1860056472005304382),(1818,53174799185892145231849694438059352070),(1819,2535563670948496279326200072478766),(1820,262460819671553603842240454660),(1821,572013783363887145),(1822,1112492474403037348),(1823,227056064061478),(1824,126457663250599),(1825,279808000370424893023302664236),(1827,4058747622506614882345),(1828,20737564769),(1829,572025879736934497),(1830,572019281996030039),(1831,77078245480477032680243360),(1832,1612476699126849623),(1833,572025879535607895),(1834,436899745752383536),(1835,9076838540038198648975),(1836,17047691390),(1837,235852828254300),(1838,4169401053807041282065),(1839,15436669071),(1840,2080894),(1841,1387212592636117012),(1842,210019539738715),(1843,2150158270771006118239077379776518),(1844,1387177408666705956),(1845,170428463538214),(1846,1720444884832018511),(1847,1477290084553531417),(1848,4237626170582651432904893260144566382616428548),(1850,193522435891277),(1851,18610530701354691351287750754771795977),(1852,1477224662806372377),(1853,1085494519158989007),(1854,11806425149670295044137),(1855,13134568224772871036973),(1857,9445881489759759958192),(1858,1842020080779730948),(1859,1711436585125765173),(1861,119688342123810798424244268),(1863,1657386792661942317),(1864,77380624486820780614983845),(1865,1477236209624916038),(1866,262474118076930293647676858374),(1867,14905541226988472623148),(1868,1612356293946564646),(1869,227056064061481),(1870,218258897125380),(1871,15385147569556373078052),(1872,1711436585125814331),(1873,10920981420936351916049),(1874,572025876515373109),(1875,7121240438656910631054),(1876,13577312604387119996945),(1877,9335137989766461898914),(1878,891803995416363143),(1879,210015244230715),(1880,1148550411634647238),(1881,14610330271413866733609),(1882,7121289988698641997972),(1883,11363433064927097757716),(1884,9445881521099398504638),(1885,1441221704109383721),(1886,1612349146650951721),(1887,9335183037310225391812),(1888,1819512527936544812),(1889,9445602264933326913585),(1890,626473226597592412882832957588),(1891,6789122479188067098759),(1892,77078356079875580388155545),(1894,77078355922229801415622816),(1895,74357830281905344559308966),(1896,8892262976621531725960),(1897,631425893485965109306351435924),(1898,77078356138423477673042082),(1899,140200551743650),(1900,59243416400319521383055493),(1901,62569032400989367489888392),(1902,589385676195812714953657517110199597547526),(1903,14905446628856040955950),(1904,9187586566722210504888),(1907,633902378285772162791825047709),(1908,6494042131851214160008),(1909,1085469776657326242),(1910,76472675441733133644497041),(1911,14315123785353289572356),(1912,77380661420849020725223623),(1914,77380587633858429484122274),(1915,11363649248705133297709),(1916,13577312601638340788271),(1917,9445602261633785413789),(1918,14093884496544566591535),(1919,11363685274753373192237),(1920,1062977070777999524),(1921,4612122918172804685860),(1922,16948995716527066676862577939511820292),(1923,628947897750361596845895303334),(1924,4169459609949857775633),(1925,75264524430412744175698053),(1928,136349105725449),(1929,9408843882573826580626),(1930,572019280922140680),(1931,77380587539282836839481501),(1932,9371945894126724317326),(1935,3023169),(1936,37783101282035265012547652),(1937,37783101264017565485015076),(1939,9335174030110970650808),(1940,8117436690524915531916),(1941,1612350795918622767),(1942,5050929127934815293999836757803145),(1943,1661890389470289937),(1944,14093884496541143916583),(1946,9150657044827889516646),(1947,14906410425567597305885),(1948,1148555360443424943),(1949,9187564042126802657476),(1950,631424986976148929156377723040),(1951,5192928284428497916926314138050640),(1952,4612122911576070422557),(1953,1603372184301789285),(1954,139100570427549),(1955,1585329197751697425),(1956,986376289861664908),(1957,9445854497301805334697),(1958,77380144655275689210282141),(1959,1441214007528112145),(1960,34156139261156903927382064),(1961,7674777876553801015432),(1962,508960088569397265),(1963,122113314269304002955452469),(1964,262463238002884740209226858500),(1965,77380587593326032367927453),(1967,508967238280945744),(1968,486445391383273513),(1969,633901772789642016570379354272),(1971,117661570228367),(1972,153933305774097),(1973,1477234008655208465),(1974,9408979014204631015586),(1975,631425893818038048723517841570),(1976,12101573072442370629649),(1977,9445881522749001294014),(1978,1914091971422199856),(1979,10920981434130827100196),(1980,1033125766064871907334),(1982,837764099563708551),(1983,21103786620225480697445307646606786604),(1984,544751955003749634081444544657),(1985,4611978786491584626724),(1986,8892371100950639263949),(1987,77380587593332631518183569),(1989,77078356138423477672886429),(1990,9445881516149313994914),(1991,614084758006532751171349880980),(1992,9445818463007429484711),(1993,14905446628856175140881),(1994,69823350931494),(1996,71335183677961894102442152),(1998,17046904958),(1999,512560070679870683213390626860),(2000,1612345298226176041),(2001,1153061708514320559),(2002,436893147071717396),(2003,119687567306487366479626277),(2004,508960086958481428),(2005,13577871053489693007913),(2006,122113314206249757130080309),(2007,4169401036213244305413),(2008,3800484175735437991972),(2009,121509860581509),(2010,9150274191577006022788),(2012,1148538314254688409),(2013,11363433067675876753413),(2015,4169401060404111065105),(2016,1148554809681158351),(2017,8560320695475333529748),(2018,76471347307691621823561876),(2019,1153060608063275196),(2020,1603336999258103813),(2021,12101573074643205824517),(2022,9335178530957926088861),(2023,9076838540037728886919),(2025,9150665977799572135956),(2026,508967237542608944),(2027,14020088508101261893661),(2029,136902083346496),(2030,9408979015305954599074),(2031,136354475475031),(2032,626464762382690031313962139793),(2033,77380144655278989490118816),(2034,1459221261091119108),(2035,8117414157133615865989),(2036,999912929481719953),(2037,67405252188283597323616392),(2038,7637807827212716613768),(2039,1139536614974398628),(2040,135804451586196),(2041,6490633536406537321315891968909318),(2043,1441221707330756625),(2044,14905446628856040898589),(2045,14905446626656480772125),(2046,125358352932996),(2047,1441187619047596049),(2048,891805646093164679),(2049,1387141674538803220),(2050,9445881522749001294017),(2051,11807303351597028188180),(2052,1148554809680863401),(2053,8117288054694178087052),(2054,1261037034668236808),(2055,16644243543),(2056,136902083084312),(2057,1031446924644434117),(2058,77380587593326032837787810),(2059,9335137974922786513058),(2060,15053020599039849799746),(2061,846783026726225685025485504516),(2062,193520556679197),(2063,572025876515201041),(2064,990907379897245849),(2065,13208377720165559361615),(2066,1441187617906696221),(2067,1000348642941646050462498267156),(2068,1365185175439622160390),(2069,6490650879657268016648745269075997),(2070,77078208564476386293039201),(2071,9445818463007429754929),(2072,12102523333613684621382),(2073,9334863232799689334808),(2074,1044961022799651021),(2075,72544109497576526230200526),(2076,463926290983329833),(2077,2150098845719558013830939430526982),(2078,1153061708849963198),(2079,5152286701149666038394332562653319),(2080,8855504620655411175605),(2081,1387137825576951828),(2082,141304224686144),(2084,2924897),(2085,8892253977669620867212),(2086,9445818439364708155549),(2087,9445818439365110669373),(2088,13577366650331427348521),(2089,1787965337627672585),(2090,9408924972111030304974),(2091,9408965510005369061569),(2092,1720444884832075841),(2093,77078356084376432981581986),(2095,76170812710020874381303895),(2096,32039854985043497655148548),(2097,990910129280024709),(2098,869298643609600052),(2099,1031445275376517253),(2100,77380661434359819607441570),(2101,77078356160951921304895650),(2102,4612194980717128065053),(2103,227057674985582),(2104,7895909108658213396501),(2105,16912687228),(2106,828746454008995975),(2107,1139528916379541661),(2108,175930383802428),(2109,9408961006405741748438),(2110,188030649032774),(2111,77682892880257378365997248),(2112,23623114831),(2113,9408924972111030304961),(2115,126455515504777),(2116,77380587498737247328641172),(2117,139101174472756),(2118,93095184186088637749444633),(2119,1603340847750594565),(2120,1085494519158710445),(2121,1878070867628875802),(2124,4462608014786254092587878518456456),(2125,8412706204991989383300),(2126,136904499298328),(2127,869299744127860893),(2128,76473450412173454421926028),(2129,77380661402831324217827543),(2131,10537312390),(2132,144296838723706290205792430200727596605444),(2133,128462463042712374295805999),(2135,16912449560),(2136,7121289988699245977733),(2137,5192905997880718362548362532225209),(2138,51177306242105847302383458256748224518),(2140,138555176222744),(2141,136903559741526),(2142,37783101282034714921148469),(2143,4686036006805437251664),(2144,123617277219031559224901678),(2145,4612194978515957227561),(2146,8412152194057900466201),(2147,386283236050378982394293657624),(2149,136904230830166),(2157,4612194978515957301277),(2159,563003285842821180)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8b419a81070855 0x2b1c79680e4867b 0x33c5048279067a 0x69465086a30686) (w 0x13b4590872109ae 0x10c4488822b03c2 0x167c27b89071a06 0x19fc46181b70abe)) (q (w 0x7402c82dd022a 0x1494297801481cb 0x23345758a58834b 0x182c6b241b780ca) (w 0x7863f2877f093e 0x6da072c4f301c9 0x6c43b641b781c2 0x2a2c544810d01c2))) (q (q (w 0x8ae1668d1d0736 0x9e629085290029 0x1474457433d9fba 0x1d5c1978a188683) (w 0x434088801b0006 0x1d7c08f8a15029a 0xd8c28e879b0ea2 0x37c1668d1d1306)) (q (w 0x348200dc01d00b2 0x13dc865432f8c06 0x39400d89148687 0x3d3200dc4f30686) (w 0x257a1a1c1830e12 0x7242bb868f0c82 0x3644d98f5886eb 0x318c0d885b50222)))) (q (q (q (w 0xb340db8d1d00de 0x10c61668c6287e3 0xcc44be8a070261 0x39a41cf87930f2e) (w 0x4c634b82cd069e 0x1e4c1f1897d1901 0x1a5c5198bc90506 0x252c3cf8d6e8663)) (q (w 0xcc41b087f50efe 0x4c60d887550262 0x38409881111569 0x4c6037843101b2) (w 0xe6c82c89bb1afd 0x2ba41c743318d2e 0x21f43a88181018e 0xb8c141829f0f36))) (q (q (w 0x14ac2e581a70e6a 0x32845cd84ed08ea 0x22bc16682dd0a22 0x40dc1ab83b50036) (w 0x12ac2af859f1f82 0xcc472c907b1222 0x39448a8d030bf6 0x13dc483801d00b2)) (q (w 0x3164650438f89e6 0xeb45d9903d000a 0x19fc7e086f92012 0x167c2af805905ba) (w 0x23a427b89071a06 0x2c42218c4f3071e 0x113c5a687b709b6 0x164c220862303e2))))) (q (q (q (q (w 0xc5438483750416 0x230c072867f16f6 0x241c681859f0abe 0x6c457818309ee) (w 0x10c4279838f11d2 0x5ec67f8ac88417 0x17ec1f584951222 0x23a400d88af0306)) (q (w 0x10c472c8697071e 0x234403780e5122a 0x2ecc027820f003a 0x241c681859f0416) (w 0x19fc2af84f309ee 0x137c58a85c8809f 0x13c2158bf1041f 0x16416e81f3169a))) (q (q (w 0x6c45781831186 0x14218838f11d2 0x340c2cf820b1766 0x157c27984f7120e) (w 0x2d34107404f8cfe 0x13c2c9861717e2 0x10c41058bb3000a 0x16416e867f0306)) (q (w 0x157c00d88af1186 0x13dc4838d030b3e 0x13e279838f11d2 0x3b5c18d8d3f07ed) (w 0x1bd42c583ad0a8e 0x32f43098cb5205a 0xb7400e811b1b8e 0x13dc48388c300b2)))) (q (q (q (w 0x8aa105c5a309e6 0xcc455082670222 0x4c4468420f86ae 0x60c1a18b7d062a) (w 0x396410788e90e12 0x34742bf85a30416 0x230c072891500b2 0x7400d88af121a)) (q (w 0x6e279804f1212 0xe8428a851903c1 0xd3c16f87831bb6 0x41ba098cd1d06c2) (w 0x14543f2885d0c06 0x4c46c98d130d6e 0x347406c8725156a 0x4c634b85cd1446))) (q (q (w 0x1adc0f0ca171aa1 0x18144e68efc8417 0xd3c3e9420f8742 0x4c4105822b86c2) (w 0x1a5c1078a231a3a 0x396408884ab0b9a 0x2434072891500b2 0x244427b8907003a)) (q (w 0x13cc02789090036 0x18f413087828263 0x21246dc8e870c6a 0x1e843d289f712ca) (w 0x36e41b3420b8b9a 0x1e744b28d511af6 0x205c406811d0f86 0x183c23f855514a6)))))) (q (q (q (q (q (w 0x2f0441d84ab04d6 0x99e2e68a231a3a 0x1e0c80487ef11a1 0x35ec6dc8e8711d2) (w 0x1f0c3bc879d12ca 0x99c31a884f108a 0x434392820b145e 0x288c4868d1d0afe)) (q (w 0x245409886d10b9a 0x13c484811101ca 0x241c00d89110956 0x7402c84f309ee) (w 0x1f8c80488e88417 0x24340ee826311a2 0x3a1c427820b0262 0x24442e6884512ca))) (q (q (w 0x16402789090036 0x1f4c07284f3122a 0x1e744b28db91d0e 0x243468e884f108a) (w 0x39448a85cd1446 0x6c488804f1212 0x16427984f7120e 0x18c47594131803a)) (q (w 0x98e1668d1d18c6 0x3a543b680d92085 0x99e0888d1d04c6 0xd3c5e48f051aa1) (w 0x99e0888d1d04ce 0x3a1c63282631d29 0x1e643ce882110d2 0x170c08885cd04ce)))) (q (q (q (w 0x15fc10581310c7a 0x173451184ab121a 0x13c48480e5122a 0x241c02c801b1222) (w 0x6e279801d09ee 0x6a027c70b16f5 0x291200dc01d022a 0x7614981a91c3a)) (q (w 0x1661b08eff0d6d 0x3544072c6310efd 0x4c61668d1d148a 0x1f72105cef119dd) (w 0x3d441e4263861e 0xe6c5454267861e 0x6d431b426b859a 0x3dda187c2970ba2))) (q (q (w 0xe54396433183c6 0xb6657802c86cf 0x367a1bac37b0fb9 0xc2c5ae437b89ca) (w 0xdec40e8940871f 0xfae34f877e86f7 0x15da185c30b0fb9 0x16a43348e271d22)) (q (w 0x298a1fbc01b19ee 0x29ec6dd44318a3a 0x17342e990308893 0x11463d48a2e889f) (w 0x1c6223ac4a30a99 0x11ee0c183ad0a8a 0x1f72251c10520c5 0x151c7274017802e))))) (q (q (q (q (w 0x134e2a38fe8898b 0x135e1f2901707c1 0x1ce405e804d1a21 0x27ea05ece5f012e) (w 0x316c83384051e92 0x13b60c08fb30122 0x149630d8d570dc9 0x333a297c5451975)) (q (w 0x164e3e0858b9026 0x54e0be815302f5 0x26f216bc2d70fb9 0x28aa2cfc6990a2a) (w 0x1bd469745a39c66 0x28c432e8a8a8b4f 0x1c1c3b545b586aa 0xc2618487dc8b7f))) (q (q (w 0xae439c816f1f01 0x129c21d416f9316 0xe143ee42b99586 0x72e0e587dc870b) (w 0xb6a0dfc1bf0fb9 0x1ab43ee42db85ba 0xbde17b87dc894f 0x1f7217dc2fb0fb9)) (q (w 0xdb43ee42f985f2 0xde61bc87dc86db 0x1f7217ec2fd0fb9 0x40c3ee42ff85fe) (w 0x3c607887dc8207 0x1f72076c0ed0fb9 0xbcc3ee40f581ea 0x42608487dc85e7)))) (q (q (q (w 0x1f72183c3070fb9 0xb741c641c5838a 0xbb617687dc871b 0x1f72177c2ef0fb9) (w 0xdcc3ee42d585aa 0x71e0e387dc86e7 0x1f720e6c1cd0fb9 0xb7419041cf839e)) (q (w 0xc6e16e831a8643 0xc7218fc2dd063d 0xb740e8431d85ba 0x75e16e81d683a3) (w 0x74a0ecc2dd03b1 0xbc43ee41d385ba 0xbd617a87dc85e3 0x1f721c4c3890fb9))) (q (q (w 0x27fc3ee4387870e 0x176656e87dc8b93 0x1f72067c2dd019d 0x2bd43ee45f996e6) (w 0x19fe53087dc8cbf 0x1f72347cb7f0fb9 0x2f743ee46ad9706 0x1c465cb87dc8e17)) (q (w 0x1f7238ccc9f0fb9 0x1ec43ee472d98fe 0x1ce64cd87dc8e6b 0x1f723abcc2f0fb9) (w 0x190c3ee42c7858e 0x1dae5a887dc8c87 0x1f723b6cd390fb9 0x2d7c3ee479790a6))))))) (q (q (q (q (q (q (w 0x166616e85988f3f 0x1f723d8cd670fb9 0x48c3ee47c99b02 0x1f8e4f687dc8247) (w 0x1f723fbc2dd1b19 0x36c43ee481d93ca 0x214e71e87dc907b 0x1f720cac1950fb9)) (q (w 0x3b4c3ee485f9daa 0x21ee5ea87dc90c7 0x1f7243fcec90fb9 0x3e43ee4889938a) (w 0x222e7a287dc81f3 0x1f72460c2dd1f31 0xb746c848d99dce 0x23f64ae87dc91bb))) (q (q (w 0x1f72066c2dd0199 0x3f143ee43018602 0x250616e9032924b 0x1f72118c2310fb9) (w 0x29243ee4951a02a 0x257677a87dc92ab 0x1f724afceb50fb9 0x40843ee496796d2)) (q (w 0x25b682087dc92d3 0x1f724b7c9e30fb9 0x32b43ee4971947a 0x266e64687dc92ff) (w 0x1f72085c2dd0215 0x33543ee49c59a96 0x276e83b87dc939b 0x1f724eecdaf0fb9)))) (q (q (q (w 0xb7449040fd81fa 0x27866be87dc9243 0x1f724a1c9430fb9 0x11a43ee49e3a162) (w 0x279684887dc88d3 0x1f721bec37d0fb9 0x1a343ee46398c72 0x99e13387dc8d1b)) (q (w 0xfda1c7c38f0fb9 0x12dc06342dd85ba 0x1f7629c8dd687ef 0x1e0c21c84110e49) (w 0x1af434d8b550c66 0x382421c44118d72 0x1ac8064633840e 0x260c82688ae93db))) (q (q (w 0x9e44c349f5922a 0x14ac00a49fb9ee6 0x14fc22549ff8a46 0x19d42bd444b8c5a) (w 0x34944ff844b0ffe 0xb9417180d5034e 0x22bc00d8345211a 0x1be44fd89151306)) (q (w 0xc2c16689170d02 0x245c37c83ad07c6 0x1f744bc89068897 0x92c5998779109e) (w 0x1be43168c1f0506 0xc5446881e3122e 0x1f762e5801b1216 0x19d40d386910af1))))) (q (q (q (q (w 0xb346a882e301aa 0x6bc74387d292f3 0x1e743ba886918ae 0x11c423689790f32) (w 0x96c48a8d5f003a 0x1f741a28b4d0706 0x23ec461890d0b96 0x234418582cd0c5a)) (q (w 0x7600d890b062a 0x24443eec06f0671 0x2424289857d0b52 0x69c36282cd1bfa) (w 0xd14293890705d2 0x4bc1968c249403 0x534517820716a6 0x1d744b187750fb6))) (q (q (w 0x47c3a587490e9e 0x241c50083f900de 0xd145d3825b0a4e 0x242c0f188c3121a) (w 0x22bc75b85130036 0xc2c1da811b20e2 0x1f4a196c31511a2 0x2f047594a019ade)) (q (w 0x6bc61a89111666 0x78c47d890d034e 0x6c485831511a2 0x1e943ba830b069a) (w 0xb346fe890905ce 0x283e18a88d10616 0x3db47b981070dcd 0x230c48b86810d42)))) (q (q (q (w 0xb347dd4a158e0a 0x285e18a88d10616 0x288e2d48ebf16ed 0x24341a68a0f1401) (w 0x242450a8eb711f6 0x234418582cd1bfa 0xb94507ca17062a 0x22bc838832d09b6)) (q (w 0xcb618582cd0236 0x8fa194c3291401 0x21dc17282e71a2a 0x1abc166890d0f52) (w 0x230c78b825b028a 0x242451189110bfa 0xc2c36785cb1ec2 0x1c141da831511a2))) (q (q (w 0x263c48b801b1216 0x21644834a178706 0x25cc4f7853710fa 0xe7c08681110306) (w 0x230c4868a2f0726 0x172c4c7891711f6 0x422229bc3830d9e 0x328429b8a1701aa)) (q (w 0x288c78b85ef1222 0x172c3518f611212 0x230c29686cf0d96 0xc5446881e30616) (w 0xe0c382801b1216 0x14dc53c8b5290b3 0x3c5c2cc806f1222 0x13dc6508909120e)))))) (q (q (q (q (q (w 0x34b42e586a31ec2 0x41c40098d2b0a5a 0x78c185811b1186 0x6c485831511a2) (w 0x241a009c3f90e0a 0x13dc0378a1796a6 0xfe446885991222 0x14b4514c7a50fb6)) (q (w 0x28a2515c3150616 0x34f44848a2b065a 0x234418582cd0026 0x6c48583f9062a) (w 0x52514c7a113ee 0x1a8479c903d08da 0x28ae48b8681130e 0x81414980631401))) (q (q (w 0xba43cc87750406 0x2e9c515839f12e6 0x23ec461890d068a 0x43451783930e0a) (w 0x24440f18a290222 0x4c69e89090b32 0x242c1fc830b059a 0x28ae18a88d10036)) (q (w 0x28f63cc877518ad 0x18c2824a3f85d2 0x22bc51f835f0652 0x1a941198ca10a6e) (w 0xe7c4b985f10d46 0x312450a86cf0d96 0x24342cc89111456 0x242438288fb1186)))) (q (q (q (w 0x28bc1fc80131a7a 0xb345148111021a 0xc5446881e30616 0xcb2009c01b1216) (w 0xc544688a3d0a5a 0x18e009801b1216 0x3282194c39f12e5 0x245c340903d1ee6)) (q (w 0x4c23580630652 0x28bc1c9810d0222 0xc2c47d890d1452 0x242c18a88d103c6) (w 0x27ea009c7050036 0x34433d85610bde 0xdc413f8173019e 0x16541e78383174e))) (q (q (w 0x3dcc587903d1942 0x6c18588c3075a 0x245c35086810e0a 0xcb61a28a0e80c7) (w 0x2164457907105ca 0xb3408d87a113ee 0xba21e7c0130616 0x21644579071065a)) (q (w 0xe7c4b980130236 0x24340868063145e 0xc2c1e7811111f6 0x242c18a88d103c6) (w 0x4444b98a3d0036 0xf3c517839f021a 0xc2c47d890d00c6 0x242c18a88d103c6))))) (q (q (q (q (w 0x28f446840138036 0x18e00d890b062a 0x11541f484f7142d 0x328438b87c70fb6) (w 0xa7443e818909a6 0x1e643ba806f040e 0x245c37c8393207a 0x23ec51783290d02)) (q (w 0x18c0d881af121a 0x1e4c4b1810d0222 0x242c18a88d103c6 0x15f2196c30b0036) (w 0x1794141865708c6 0x169c0378ca1040e 0x40f419689110b52 0xca448b86810df2))) (q (q (w 0x44403181a71bd6 0x1dd45178393021a 0x24343c9879912c6 0x23440f1830b11f6) (w 0x18e00d890b062a 0x169c30d8b2d1941 0x42341cf8917207a 0xe4c12f83e30efe)) (q (w 0xc544688a45121a 0x260c45781830e12 0xb34009891500c6 0x1fca12fc2830616) (w 0x179c2c2898b0cb2 0x195432b85fb0b96 0x1c240f188c3093a 0x6c485831511a2)))) (q (q (q (w 0x18c4c188af0306 0xc2c1668013122a 0x1e844b289110b52 0x1aea196c7a51056) (w 0xd1434d90931386 0x9841f1877f0836 0x15642f385851316 0x117c20785790afa)) (q (w 0xcb421d8c6107f2 0x1e944b287db1056 0x20ec12f8e0f0f42 0x6bc5e087551066) (w 0x23ec461890d034e 0x242c3848a4503c6 0xc54468806f0036 0x260c4578183021a))) (q (q (w 0xb34009891500c6 0x24442d485630616 0x281469a425f8506 0xb9c3b780e112c6) (w 0x243412f8e6918ae 0xb340318a4511f6 0x23441858013122a 0x97e00d890b062a)) (q (w 0x21f413284ad016d 0x13dc07487d3120e 0xb8c173834501c2 0x291447d890d1cd2) (w 0x4c48a82cd00c6 0x1ddc39f89110e12 0x1dbc4b18a2f0726 0x23440f1806f040e)))))))) (q (q (q (q (q (q (q (w 0xc2c00d890b062a 0x17943ff857c816f 0x245c81e85a71942 0xe4c05b81a70652) (w 0x81c3b78963145e 0x78c47d890d04be 0x6c48587090616 0x43418a88d100de)) (q (w 0x2de48885a90222 0xca41cf80e505cd 0x78c1668a2f1ade 0x2da072c111021a) (w 0x27243b740b78d16 0x24246f58a251cd2 0x23441668a4503c6 0x4c48a8063016e))) (q (q (w 0xc54185801b1216 0x10442898978816f 0x2d4c16f828907f2 0x1dd43ed8c57040e) (w 0x24343d087a512ca 0xb3452281e311f6 0x384037801b1216 0x2bc470b425f81b2)) (q (w 0x2f5c3378559105e 0x7422582831182 0x3941c989170306 0x23ec486825f145e) (w 0x260c4578a4503c6 0xb34009891500c6 0x6c48580b70616 0x7618a88d100de)))) (q (q (q (w 0x1dfc599860114cd 0x6bc5e080e59d66 0x746a882e7069e 0x1a4427b89070956) (w 0x242c0f188fb121a 0xb340318a450036 0xc544688013122a 0x3eea00ec0b70616)) (q (w 0x74484425f81c2 0x3acc3bf86011c8e 0x291447d890d1782 0x97c00d890b016e) (w 0x2454734831511a2 0xc2c16680630026 0x4c00e8dea8027 0xb92009c30b062a))) (q (q (w 0x761a2838320e2 0x1c14009811b07c2 0x28bc1cf8a0080c7 0x21f2194c1af0352) (w 0x60c0c490710ee6 0x6c48581e30236 0x245c59f8328865b 0x78c47d890d0df2)) (q (w 0x24521e7c01b1216 0xf9c1c9801d1c26 0x21dc599828307ca 0xca43d287a90eea) (w 0xb3408d88fb121a 0xcb400d890b03c6 0x4232208c013079e 0xeae1f283e70756))))) (q (q (q (q (w 0x1c8c43e8ab3120d 0x2ccc3bb881306de 0x260c45783ab0506 0x18a1b7c2cd1186) (w 0x245c1b789151eda 0x230c19683cf0822 0x242c0f182cd0026 0xdbe0fd8deb0036)) (q (w 0x1c2477088dd13e9 0x230c6f5836f1222 0xdbe0fd82cd0026 0x245448488dd1a01) (w 0x22bc83889831bfa 0x46c46189110686 0xeae0fd82cd0026 0x258c517839300c5))) (q (q (w 0xb3462b832d0ede 0xdbc00d890b03c6 0x18c407240638756 0x243427b89070956) (w 0x6c48581e311f6 0x24545228e6905ce 0xb341b783ab00c6 0x34b43338b7a80c7)) (q (w 0x1c141da90711242 0x270430840e5922a 0x284c2e585130c6a 0x12ac00e86c90d96) (w 0x46c46184f7120e 0x1c1431682cd0026 0x242c34085fd0cce 0x3924483436f8036)))) (q (q (q (w 0x315a1b7c4f706de 0x1e644b187750652 0x78c03183ab8f26 0x6c48588fb121a) (w 0x36ec1b78914879f 0x1e4c00d890b12fa 0x27b443e44118d02 0xd0c1f288af0312)) (q (w 0x104448887090582 0x4c4618a2f0726 0x1e6c3a883cf11a2 0x1046340879312c6) (w 0x27b410b8cc910f9 0x1e6c208875103b6 0x16bc00987090582 0x104634083cf11a2))) (q (q (w 0x2f4c0ec834516ed 0x380402b81a71d22 0xf7a20dc21d042e 0x258c5178393003a) (w 0x62443e89ed0e92 0x245420d81db0342 0xb3400d84111306 0x1c24160867d0cce)) (q (w 0xf3c46885af0026 0x46c83888af0d02 0x230c4888709209a 0x1a2477d401d8026) (w 0x4c46183cf11a2 0x1a5c50c41a18d02 0x24541b7801c8823 0xb340d088af0822)))))) (q (q (q (q (q (w 0x3b0a00ed0bb0d02 0x1be41d68b33065a 0xf3c3cc89170eea 0x6c48581e300c6) (w 0x4c00e8ee11222 0x42d435984488343 0x8f46dd88770f3a 0x21240f4863b0c6a)) (q (w 0x17f425582cd1056 0x7a44398dba83d3 0x1c1437c8915122e 0x23440278f4b120e) (w 0x242477089110342 0x4c00d890b11f6 0x10bc607404f803a 0x3943a98a05023e))) (q (q (w 0x18d46a4884f1086 0xf3c255855b11a2 0x241c08d862d009e 0x2be2027c5fd09ee) (w 0x3592072c1e7051a 0x686255839b0bfa 0x1a0c376907f0dd1 0x1aa416a867a83d3)) (q (w 0xb541b982fc86df 0x106e356857886e7 0xbbc27184710af5 0x2312217c4030cf2) (w 0xd2c86044498d0a 0x142423287f08897 0x118e32d8da888bf 0x11ae4fb896515f9)))) (q (q (q (w 0x13c4238c1151225 0x1af428e891d0a0b 0x19744c1879d10d2 0x19845ff450986aa) (w 0x39fa29bca05060a 0xa471c4585847a 0x25945958ad917ca 0x14ec37145958b9a)) (q (w 0xbea2d3c6850d4e 0xd4c74a46118cda 0x8863ce82211dba 0xd5c1aa85c51229) (w 0x4c18b88928b8b 0x242c00d89128027 0xab40c983dc862f 0xab61578d528327))) (q (q (w 0x1c1c26b89e916c9 0x78c1cd878e89af 0x244c08d8de08c63 0x1a4608d8de48d13) (w 0x3bba35dc8b910f9 0x3ce41bb472386ce 0x1a8436386c9034a 0x1d5614f8bb0834b)) (q (w 0x193a3b9cde11225 0x68a138cb0f04e2 0x68e1dd8ebb204a 0xbe23d0c2d71589) (w 0x4c6db47a585ae 0x1a3469480628fe7 0x24243f988d109ee 0x6c00984bf1216))))) (q (q (q (q (w 0x23a434488931226 0xf3c48947f39222 0x13dc34643cf91a2 0x244c488801319ee) (w 0x23a2346c917079e 0x253c3f6482b8b8a 0xb940d481af0cc2 0xa2477c47ed85d2)) (q (w 0xd8c28e87949067 0x133426580109077 0x179c0e6857c8023 0x22e60f98ece90b3) (w 0x3cd2283c6690a0d 0x13a2334c1db03c6 0x10644b08a05166a 0x8c17448c18bfe))) (q (q (w 0x8e3ae89f70296 0x32420a5c1cd05f9 0x1e0a3aec7c90122 0x1b82462c7250116) (w 0x12ac6b248d18a56 0x24866b0843891bb 0x142a1bdc37b11ad 0x1c046a6450b8cfa)) (q (w 0x1286250863491af 0x3a624a7c5c31d31 0x1b324bcc32b04ba 0x270634a865917ea) (w 0x249c282c4f70a09 0xc4c1bd492789f2 0x270e08a87e08627 0x24aa4e4c5ef0029)))) (q (q (q (w 0x403c48949c39386 0x43458d49e989f2 0x27ee1818e3e93eb 0x172500c18507dd) (w 0x15943654a0f80fe 0x372c0af45658d92 0x1a942968d31026e 0x25f47988a2e942f)) (q (w 0x2c6250cc3a112c6 0x13b2514c5c10e4a 0x25f44bb44ed820a 0x310a4bbc5fd140a) (w 0xb440d787ed174a 0xb941748661059e 0xb461b38762859f 0x1fb608681110e2d))) (q (q (w 0x1c042bb866f0d91 0x2512515c5e30b52 0x244414d89770f72 0x25de1cd801b1216) (w 0x7ec51ecdeb1f61 0x242427b8907218a 0x242c34488930b52 0x42a44a54a3f8036)) (q (w 0x1de408f85c11297 0x172c2b588250ea6 0xd141a383530d9e 0x317c457852d147e) (w 0x43142ad8deb00de 0x23ec48685a91212 0x241c380801b1216 0x1a2444981fb09ee))))))) (q (q (q (q (q (q (w 0x1de44a5811e947f 0x172c2b588250ea6 0x23ec486806f10da 0x156c38086891126) (w 0xd140d8801b1216 0xd544578353068e 0x288c74887f69297 0x1c0400d8cab1456)) (q (w 0x1d2c41587e68fef 0x24244a580e10b82 0x28fc44983450fee 0x1a2438083b503f6) (w 0x1a243fe88928b83 0x28f448447e78b82 0x242c838852d0b32 0x170434481fb0036))) (q (q (w 0x3c0446b45998fce 0x69c6f585c18bc6 0x166651f81fb0b32 0x1a2444985c12189) (w 0x16640fd84f7120e 0x2cbc62b45c1947e 0x3fcc45747e780de 0x1dd43df81110a5a)) (q (w 0x17040d38c570fce 0x7ec2cc90c511ae 0x6c48588fb121a 0x13dc48386891126) (w 0x17065e08c508b33 0x1d44409811f00ca 0x235e26e86ca8fef 0x41823d8c6670f62)))) (q (q (q (w 0x281c80e88cf01ba 0x28144be88130fee 0xd1483c87b90f82 0x22bc1cd855b0f62) (w 0x71c3f186811212 0x1c0447d890d0b92 0x242c2d784f7120e 0x224c2cc837b0036)) (q (w 0xec6e7494b8d12 0x266474881d90072 0xd1441589d30d96 0x16bc1da87010036) (w 0x288e4a5859906f6 0x266448b839b1511 0x20846d54a2b859a 0xb8c6e787990d8e))) (q (q (w 0x7642ad80390076 0x1c0400d890b1212 0x288c515824d059a 0x363a01dc1a71296) (w 0xec0eccbd1117a 0xee2cc837b0e02 0x1eec4429079122d 0x3284174824d93ee)) (q (w 0x14b4294852120e2 0x69c4a58a230076 0x934172403b8d12 0x1a2416685c520e2) (w 0x14842948ca10a5a 0x98c30885c885c7 0x16bc38084dd05c6 0xb8e01d859906f6))))) (q (q (q (q (w 0x1e5c10b81ed0f6d 0x8c44a8866d1dd6 0x230c13185c904ce 0xdda118c5af0e02) (w 0x41c40ed909b1e16 0xd141358a2d01aa 0x1a044c486cb0bd2 0x35cc4d386670cd6)) (q (w 0x1a242d787011186 0xec1718231059a 0x99e345859906f6 0x1ee40da83eb10a1) (w 0xfae1dd8a891782 0xe4c244850b122e 0x2c430e82811562 0x13341fa801103da))) (q (q (w 0x96c15580cd0982 0x230c47d890d045a 0x6c485855b0ac2 0xb342d78909036e) (w 0x1a24449803b0462 0xdec13384570bd2 0xb8c38086c70b32 0x93426581b28163)) (q (w 0x41c419a82e50cf6 0x1a2446183770466 0x6c2b08267059a 0x16641bd803b0462) (w 0x1b1c2f585e90d96 0xfaa0d9c2e30e02 0x122428589170736 0x1304008861d1562)))) (q (q (q (w 0x2c400382db0cf6 0x6cc116825b0556 0x23ec48686c70bd2 0x242c2ad85611186) (w 0x99c48481b70036 0x8c416687010b5e 0x16641bd803b05c6 0x1eba003c6891126)) (q (w 0xc4be8851140e 0xe6c1dd810d0f72 0x1c34a86a1122e 0x23ec484855b036e) (w 0x224c00d890b0222 0xb8c11882cd0d12 0xe2cc837b0076 0x22bc7ad825b0fa5))) (q (q (w 0x6dc1aa834706a6 0xb340ec89090006 0x243401d82e30462 0xdec38088c311f6) (w 0xe34488930b32 0x1b2c3338c450d19 0x224c05b87f30e02 0xc474862d0d12)) (q (w 0xdec6f587fc800f 0x4400e8c448023 0xd14845838320e2 0x23a405b89a7000e) (w 0x1a24449862d0006 0x74845876c800f 0x2dc622866d09ba 0xc47486891126)))))) (q (q (q (q (q (w 0x4200ec0070c5a 0x422c362907105ba 0x2dc3f98701068a 0x1c316800311d2) (w 0x463448893003a 0xee34483cf1125 0x4401d87b10d19 0x23a43f989170e02)) (q (w 0x1a24449862d0006 0xe003852d003a 0x14b4003c1831ec5 0x4c38288c30706) (w 0x762588be28023 0x1a5400e8a1310f9 0x230c4c786cb122e 0xc488801b1216))) (q (q (w 0x18ea00ec0130e0a 0xa742588dad0e3a 0x17f44c5898d10fa 0x224c46186a1122e) (w 0x242c00189110d12 0xee00987050036 0x2444357804f122d 0x224c00d890b0006)) (q (w 0xcb4449404f8d12 0xf941bd89110d12 0x19f41d38c0b04e6 0xec36385cb009e) (w 0x422c1b88ba720e2 0x230c483801d0702 0x1c141bd80030d12 0x18a00ec0110026)))) (q (q (q (w 0x1a2444990710a9e 0x21f414e8f088077 0x2f3c50a85fd0ed6 0xdec461803b2116) (w 0x6c48580031222 0x4448380130e0a 0x7428986891126 0x12ac7ea40118fc2)) (q (w 0x1d3a00ec5fd0536 0x2cc408f85811eea 0xee14d806f15f6 0x245c46185390a15) (w 0x6c48581e312ee 0x44474837b0006 0x1bc663404f8a4e 0x224c058c4ab00c7))) (q (q (w 0x13c483837b0d12 0x4447480031222 0x3d7c2e581a48023 0x27b2027c3b5071a) (w 0x224c16682e515d6 0x21f445790710d12 0x23a4009898d1546 0x2d3c48384ab009e)) (q (w 0x89c48886891186 0x1b9413985fb045a 0xd1400d8c530d42 0x3dcc0018d0b020e) (w 0xe4c027c6ef0cfa 0xec42938d98816f 0x1a8402786ef1186 0x241c4158c10834b))))) (q (q (q (q (w 0xec46cc8513034a 0x244446183b5009e 0x2dc37786a10006 0x1bbc33e9004816f) (w 0x13a0d2c0b711d2 0x6946a78107078a 0x2dc47480131d9a 0x44001801b1186)) (q (w 0x3d7a027c6ef0d42 0x17ec4c380b78b96 0x3dcc083c6e504f2 0xc48884ab0d42) (w 0x19f437789c3120e 0x257426e8924834b 0x13c13181a50762 0x4446186a10dde))) (q (q (w 0x13dc46e8906809f 0x244402789170bfa 0x69600d890b0006 0x71c42941b38726) (w 0xe6c46e41d98e22 0x245c2fe908b11d2 0x244400d890b009e 0x8c627b89070006)) (q (w 0xacc4e386a50ac9 0x6941cd88e907be 0x6cc11881d91e96 0x13c48b80031186) (w 0x277a0d2c01104c6 0x255c14b88450952 0x251c70a827b0c6e 0x156c2fe8a071912)))) (q (q (q (w 0x303c1f6887c8367 0x7663e188291fee 0xbc800896f1711 0xa0c43e81db0816) (w 0x25147fb8b95181e 0x21dc43887c31052 0x2782017c9110bfa 0x8c613185ad038e)) (q (w 0x2ec427f82970241 0x394090ce150956 0x281c64489470cba 0x23ec486802f0dae) (w 0x242c1cd82630bfa 0x762017c9110036 0x110c43b887103da 0x69c0e282d70366))) (q (q (w 0x249417f82f904b6 0xe6c1188909005e 0x242c46188fb121a 0x245c00189110036) (w 0x23a40088263009e 0x69438189070e0a 0xeec4dd81b2805f 0x69c0e389090736)) (q (w 0x6c48588fb121a 0xd1448388e9122e 0x16b42bb40e584b6 0x6cc09089088367) (w 0x1a7c3dc897d128e 0xe6c38f83bb0d3a 0x17f447d890d0d5a 0x6ce131801b1216))))))))) (q (q (q (q (q (q (q (q (w 0x1ee44be89470241 0x1c7c1dd869d0d3e 0x15f2090c5fd0736 0x48448485ad09be) (w 0x6c48588fb121a 0x19fc12d80e50366 0xbc1a286c31186 0x1c144748703120e)) (q (w 0x440278917034a 0x242a017c0031222 0xc488801b0342 0x336a072c04f122e) (w 0x48600189110956 0x27b443e898b1319 0xe0400987050242 0x22bc01788c306e2))) (q (q (w 0x224c07288e90706 0x2a32072d0bb0d12 0x212440b863517d6 0x27b4255874f0ea6) (w 0x3bec50988af10fa 0x4434488931186 0x244402789170bfa 0xbc00d890b0006)) (q (w 0x241c009870501ca 0x68447440118fc2 0x6c48589170022 0x42ec0018911009e) (w 0x462578ea88007 0xdea017c64306f9 0xdd417f404f843e 0x48684582f881cb)))) (q (q (q (w 0xbda0d9c67705f1 0x71c1bd41d9834e 0x22a41ba895e838f 0x3b416b82fa843f) (w 0x9361bc89e28463 0x2ffa07ec1cf01f9 0xb5419f4267996e 0x87c25383e707c2)) (q (w 0x1e9210fc309031e 0x12cc3f840ed81da 0x1f24643887a84f7 0x3f3c4ff42db967a) (w 0xfe474d84e3125a 0xb8e2a68ad31016 0x144c0b1895b12d1 0x24dc258806d05c6))) (q (q (w 0xf740c982af17be 0x23241198691123a 0x1c320c9c18f1152 0x64a156c8c9055a) (w 0x1abc10f82ad074e 0x8cc07e80ed120a 0x19e40d988891192 0x22d207ec30905f2)) (q (w 0x422c49e8375159e 0x25bc4824193927e 0x9344e8821f9d8e 0xc240c382c51aa6) (w 0x271402e42ad9192 0x1c344e881231d8e 0x152c464876b055a 0x64c3488309030e))))) (q (q (q (q (w 0x8cc137859a855b 0x7342fd840b1aa6 0x1747ea8a53125a 0xdec14e806d1c9a) (w 0x24dc09182d50962 0x61c46484d70242 0xc240d9888912be 0x2204348893f0a96)) (q (w 0x19142cb405d855a 0x134025892d0b36 0x248c36c8129003e 0x9340e68393120a) (w 0x1c3415d8d5307ba 0x25bc47e82d51b2a 0x257c0c3811b1192 0x152c18481b31112))) (q (q (w 0x17449e86970d22 0x5ea02ec91d127e 0x3f407689931e26 0x4a44fc89c50092) (w 0x48c1bd821f17f2 0x1bcc83983dd048a 0x290418483ad07c2 0x257c0cf818700ba)) (q (w 0x1242fc81288093 0xbe2024c1870612 0x2e141ef40ed8ce6 0x12207ec3a70466) (w 0x13ec4af819f032a 0x13e427d805c8093 0xc244db40498092 0x1241b682bb00bb)))) (q (q (q (w 0x11d45b1412190ae 0x2d8a0cac51d0d7a 0x1af46388f7108fe 0x20344078965149a) (w 0x24dc28e84b11e8e 0x13ec48e88b51102 0xdd41a2811b111e 0x96c27c908b20e6)) (q (w 0x2efc090837b0506 0x419402e836d138e 0x64a02ec04910ae 0x17427c83d309f6) (w 0x64c48e405d8092 0x48e27c81228243 0x24dc49185cd16c1 0x104c6428bfe8327))) (q (q (w 0x12ac0c9855f125a 0x1a442ac86ad034e 0x48c1bd83450612 0x41cc1ba88b50a3a) (w 0x48437e89372116 0x64e02e804909f2 0x5cc0bd80d10db9 0x652068c6831cae)) (q (w 0x1f5c3ed89651022 0x3444968413159a 0x46c447812900ae 0xbbc45a825b09ca) (w 0x33ac49640d1868a 0x22041f78fa10b72 0x219c50288131e8e 0x248c2e686bd10ba)))))) (q (q (q (q (q (w 0x14741bd834509ca 0x18444e68f39116a 0x1bf449b819301a2 0xf541e383d70246) (w 0xdb4845907300ba 0x4194184869106ea 0x12427c812110ae 0x15dc18685b6832b)) (q (w 0x654217896d1bc6 0x64c06889cd0f3e 0xdb41ba83090d22 0xf5c1e3908b20e6) (w 0x24dc42b90650246 0x12427c81210dfa 0x13e41e984fb00ba 0x17603b837a8093))) (q (q (w 0x2ab2024c1010091 0x2d2c35a407783c6 0x1e4c2e5839f00b2 0xb747298a5710ba) (w 0xb340fd81e31d36 0x2032068c697097e 0x86c1bd41219076 0x256433790568247)) (q (w 0x119400541938a82 0x56476d80c70a1a 0x2441e883d902c6 0x24fc46e89368017) (w 0x32601280c882b3 0x6564f382bd04b1 0x3c609a80f102b9 0x520cfc6a1180d)))) (q (q (q (w 0x1b320d9c53b0a82 0x13ec482421b976a 0x91616c83a4843f 0x33ea126c48908bd) (w 0x1a14851426f831a 0xabe2c18468855b 0x3e1215dc00f16dd 0x1a0c3e642dd8882)) (q (w 0xbbe3508f6e85c7 0xb2184c6850a5d 0x16ec418402d8012 0xcd600d8414865b) (w 0x265a1c6c6090da5 0x60450543a58b7a 0x55684f8154874f 0x7a2130c26112f1))) (q (q (w 0xd5c23541e98036 0x8e0718022878b 0x4262017c583005d 0x12c472e43c78312) (w 0x26004875c879f 0x2f12138c6f104e1 0x16bc1bd43d5835e 0xace159837a87af)) (q (w 0xdea15ac2b506f5 0x7041bd42b7856e 0x6fe0df837a8383 0xdea153c2a706f5) (w 0xb041bd42bf857e 0xf9e2d6837a8583 0xdea1f5c5ab06f5 0x16941bd43ed8b42))))) (q (q (q (q (w 0xc5618a837a87df 0xdea183c30706f5 0xaac1bd42c38586 0xaa6154837a8557) (w 0xdea03fc07f06f5 0x1ec1bd407d80fa 0x1d603a837a80f7 0xdea0e2c1c506f5)) (q (w 0x7bc1bd41ed83da 0x7c60f8837a83df 0xdea0e1c1c306f5 0x84c1bd41c98392) (w 0x836106837a8427 0xdea131c26306f5 0x8541bd4217842e 0x87610e837a842b))) (q (q (w 0x7da10cc21906f5 0x7ec58f41f783f6 0x7560fd81d486f7 0x75a0e8c1fb03a1) (w 0x7ec0e941d783f6 0x21e0fd808683a7 0xb22191c1fb0645 0x7ec2dc42c983f6)) (q (w 0x10be0fd85b6882b 0x20a221c1fb0b65 0x7ec042408383f6 0xc860fd8320810b) (w 0xc7218dc1fb0635 0x18b44eb41fb83f6 0x117e2a28448863b 0x742234c1c70af1)))) (q (q (q (w 0x9462ba857904a2 0x22420fcc1f90431 0x9d41bd446b8626 0x11fe1f5846888eb) (w 0x39c2253c357084d 0x1fbc7058e69008a 0x11603781b1144a 0x1c241eb83150d25)) (q (w 0x12be33e8db48953 0x31a258c5e719c9 0x130604982b500f6 0x7a21fbc2c307ed) (w 0x194227fc3b10c42 0x6c494450b87d6 0xc1c1ef45279266 0x14e627d88988a5f))) (q (q (w 0xaac119454f8036 0x12ac7d54559856e 0xed448e893713ce 0x15d682289d28acb) (w 0x24f205cc1470171 0x51e289852d1d3e 0x35bc2e88eaf0449 0x24f467c89a50c7a)) (q (w 0x2e445a8147198a 0x1cfc4278dfd01aa 0xd144fb896312fa 0x1dc43b787770ef2) (w 0x18b414e8e0b1466 0x12b403682cd1266 0x2b9a05cc1b10ac6 0x11c7ac41479442))))))) (q (q (q (q (q (q (w 0x30042514047945e 0x100c2be42258882 0x3c4459d44a38bca 0x13c44f445819102) (w 0x30e56880c28b07 0x22042c08d611aed 0x12862ff84a08b33 0x11dc127803503a1)) (q (w 0x240407244778af6 0x16864ee84e281cb 0x161e70c839b0b0d 0x28144348dfb17fd) (w 0x30622d2c7930f3a 0x2ffc2fd86611896 0x78c4b18a051d7a 0x157c0e48a988b57))) (q (q (w 0x99c70741c987da 0x16b62d484a284cf 0x2e2215bc2b7009d 0x5ec09a81371efa) (w 0x1de453e45af82ee 0x3e8481c83b7105e 0x42ca1dbc1e3183a 0x16ce2af859d0966)) (q (w 0x4a22dbc2a70465 0xd3c80145b980fe 0x17163e283e88b77 0x1f410982311711) (w 0x192c372421380ba 0x141c5b345c98c8e 0x3b0473545f98726 0xcb2147c28f193a)))) (q (q (q (w 0x196435b463788c2 0x19161eb8d728c87 0x12ba0ccc0750331 0x18245d544af87ae) (w 0x18e45cd439d873a 0x280c2af859d1cf6 0x236a31cc6870bc6 0x1a141b44647890e)) (q (w 0x19fc232852486d3 0x1a842f4819f0d8e 0x10a6214844888cb 0x12c11981bf009d) (w 0x13410c452583da 0x1ffc2958c5a8c97 0xbdc33988d68ca3 0x1976845830705fe))) (q (q (w 0x19861f781ef1d9d 0x25ea345d08b0d91 0xbbc13c853b1392 0xdc406642efa0b6) (w 0x20544bd86cb08da 0xcf229dc6a10e72 0x71c2be42e385c6 0x2a44582433d87d6)) (q (w 0x85a346c613189a 0x70c25846b58a4a 0x17c40e185768963 0x1b1e03e8b888d8b) (w 0x1c947d646d380ba 0x16e606a85b88daf 0x10fa36cccbf087d 0x8e43a046dd9c62))))) (q (q (q (q (w 0x347408686d68e07 0x2f605e8ed68daf 0x1f4a382cd690029 0x190460c4711a00e) (w 0x216433783091dae 0xfac2a28469067a 0x1ad4363804e8c83 0x22a407c83730556)) (q (w 0x71c188823107d6 0x1b1e05580148463 0xf7415982a710f5 0x16da38ec3ad0306) (w 0x1b9c1f186a90566 0x1860308b808b6f 0x30620c5c00f0315 0xa9c6df8a9f0bf6))) (q (q (w 0x1c7e1ee82830566 0x145428c86b31751 0xad40ed82148e7f 0x3c1c98ed7145e) (w 0x3ee426980148e83 0x6fc15b475d830a 0xab40cf8014856f 0xab600786f320b6)) (q (w 0x1c761ba83070e39 0x12e23b8c53f0029 0x31c246825908ce 0xf4c44a4467812e) (w 0x1e9615a84668f2f 0x1a344ac84b50029 0x1bec29a8d270cde 0x64c00a44b58a66)))) (q (q (q (w 0x64e30986fd0b4e 0x52299c6211269 0x30a437884650b4e 0x1984337830c88cb) (w 0x7bc10e45358d06 0x64a2d3c3ef0556 0x1bf430983ef165a 0x1d475641938582)) (q (w 0x4a2211c42303e2 0xaa4140468d81f6 0x18840f783b10152 0x1ebe2368d5e8df7) (w 0xdca370c18d0dc1 0x9d41198203034e 0xdbc11947b183b6 0x40c5cc82fc8f6f))) (q (q (w 0x52e1c2814a8207 0x52a3e6c2d5157d 0x377a371c6e30ce6 0x31d43f6811d0ec6) (w 0x6f61b381bc823b 0x11d64878a3508e9 0x225a3b1c2cd1489 0xd3c5e647ed8092)) (q (w 0x119430d867e8fdf 0x23b23fec6851956 0x190c46747ed8fda 0x4c2321c9df065a) (w 0xe641ca879d06ae 0x2403c87048263 0x7f61ab81fc8e0b 0x1c46166874d0e21)))))) (q (q (q (q (q (w 0x3ce41bb841f074d 0x14b435084c90d0a 0x20a60358e769043 0x20ae03a807b1711) (w 0x3b5c2ec81bf0f49 0x42a3d2c00f0762 0x148400a410b82a6 0x1354614906b0a43)) (q (w 0x4d45c448318d0a 0x26403a807b02b6 0x21461618d690a56 0x545c480990331) (w 0x101c320485789da 0x22f672084ee9123 0x230e0e383eb0431 0x2fa2464c18110ad))) (q (q (w 0x397c0bd48d78de6 0x1a1437988be91b7 0x17cc00a48bf8992 0x9e468b80cf1412) (w 0xb8a067c55f0d42 0x302171c00f0de6 0xfda0b2c4c102ca 0x41483343f78132)) (q (w 0x237616f811e8be7 0x12d600783ef0969 0x7f245fc8bf11ad 0x25c43db41318262) (w 0x2a43ff80150abe 0x13bc0bd8c991cbe 0x7f600784c90d0a 0x260c0800909d9)))) (q (q (q (w 0x383427780bd03f9 0x1f240c080091712 0x144438584c90d0a 0x3ec3704009801e) (w 0xbbc2b0853a817b 0x135429486f305c6 0x7f600784c90d0a 0x35a229dc7ff18b5)) (q (w 0x1cfc167418d831a 0xb3e2dd84ab20a2 0x6046b486c70189 0x1b8603f82c30d8f) (w 0x3c189818709ad 0x1ede25980148627 0x235e1618d690d8e 0x23f65228a4b0659))) (q (q (w 0x243e30282891b7d 0x24966b2872b1efd 0x24404b8ed70b5d 0x1e748034947801e) (w 0x60446b494b8f86 0x11424a8c05711af 0x1b6c5c8887704ba 0x2202228c39b0c16)) (q (w 0x182e7b4811f12a2 0x254624f86071ac9 0x20bc43b8c7d119d 0x1b8444048cf902e) (w 0x1b12370c49d095a 0x178c3668c2b0cde 0x257e00783771246 0x19bc30e90350029))))) (q (q (q (q (w 0x2fb24b6c6570c9e 0x3c342906b09aa 0x18fe070863e92ef 0x2dac3058353068e) (w 0x1d4c40983bb077e 0x21dc43a810d0f86 0x18b42808a071862 0x25e616681110736)) (q (w 0x43477b882914d5 0x2a9c40983bf0e9a 0x208c3e187a90f3a 0x208e1668c4f104a) (w 0x13bc1dd86671291 0x220409787df0f86 0x187428584b311be 0xaac0cd89cb0fe2))) (q (q (w 0x248c1f585e312be 0x115422e84611046 0x24b44a889790f56 0x240c49981450d5e) (w 0x13d4450862d0992 0x144c4bb893f0736 0x15547188a84825f 0x147c24f8451100e)) (q (w 0x18fa228c39b0f56 0x2dac1a9834704ba 0x204c1dd83bf0c16 0x43408887c30ea6) (w 0x281c52b887710ea 0xb3431685010d3a 0x1074277450b8736 0x66c4e587f10c7f)))) (q (q (q (w 0x114422a8687100f 0x514357812f0a16 0x24fc26489031266 0x13d4450851312ee) (w 0x3c442568c72825f 0xa0c464450b9102 0x1d563aa8bb11102 0x54c187853b1245)) (q (w 0x343aa839306ce 0x144422484291cbe 0x24cc49685ff0a8a 0x364008479126e) (w 0x8942f7845718b5 0x383400a8fcd214e 0x342a2851109fe 0x1a14264854b076a))) (q (q (w 0x147c00784790d42 0x51435785130f56 0x3609789031266 0xfb42af8959019d) (w 0x22047978010819f 0x228428880151042 0x3c5f6893709ea 0x3422a845d08c2)) (q (w 0x1d02006c12f127e 0x2af403a8199067e 0x5404c84291e7a 0xc7c2a288210302) (w 0x1a8434284f5076a 0x205c3d48011801e 0x142c49b84ab0aaa 0x3bb2112c4f51142)))))))) (q (q (q (q (q (q (w 0x151437d8e0d214e 0xc3e00786850992 0x13d4450850b044a 0x144c0068501127e) (w 0x1f0c7ab400d825e 0x1eac28f88cf0fa2 0x6860d0892c844b 0x1abc2288455100d)) (q (w 0x13244818933028a 0x142a19fc687001a 0xcfc0d043678846 0xcfe006812f126e) (w 0xfe462d8423214d 0x29347ab87cf0086 0x205c407892d0f86 0x1a742aa850b17c6))) (q (q (w 0x1394255833f087a 0x13d445089330a26 0x13cc006812f126e 0x89434e8be2801b) (w 0xe5438840438956 0x41e43fb87c0825f 0x13946f280df044b 0x24fc1aa89031266)) (q (w 0x1c9219fc8b512ee 0x51c0db810d0222 0x248c06f8355059a 0x22d449b89031266) (w 0x1e7409783ba828f 0x205c03287c30f52 0x37c1aa855519ba 0x12ac4818933125a)))) (q (q (q (w 0x13946f288b5126e 0x51c2a280cf067e 0x24fc2728de50d0a 0x232067c4c9067e) (w 0x3d5c58d873d0196 0x1f0c3a987611296 0x337440b805b00ca 0xd5406f877d0aaa)) (q (w 0x24cc2728de50956 0xcfc49b80cf1206 0x144c45a851b116a 0xd54135400d801a) (w 0x36279800c80b7 0x182a046c4f51141 0x1f5a065c16715d6 0x2bb421986b10cca))) (q (q (w 0x103c29d89230ab6 0x131c1fc8479093e 0x2ad43948c5b0fca 0x32c06c80d501c2) (w 0x139416681110a22 0x145428c89031266 0x1474046892d116a 0x24fc289800d127a)) (q (w 0x85c0ed8a968197 0x33e1668f83034e 0x33c1cc83950fa5 0xed418f82cd036e) (w 0x46c49e89031266 0x8d4258892307de 0x2bdc29a85590466 0x23406586130a8a))))) (q (q (q (q (w 0x3c006893f0d0a 0x32e1cd8ea4811b 0x236006893d011a 0x14ec1fc8c691245) (w 0x1b9c2fd861f1b9e 0x35fa067c6850dd2 0x429c06783931362 0x12ac26483571c1a)) (q (w 0x15142888685126e 0x16c4139821c819f 0x14ec3138e41009a 0x117c0a984910852) (w 0x1ba46d185450a22 0x2594513412f8a8a 0x3645e081e713ee 0x2a5c11a87bb01c2))) (q (q (w 0xe4c76b8d7f1516 0x33c4968111025e 0x24cc1da831f059a 0x46c49b83571206) (w 0x15da067c00f1aaa 0x2f8c496412f87da 0x54e065893e828f 0x22d40468715019e)) (q (w 0xed4289893d0a3a 0x1f4a006c00d0a96 0x59c1ca8297004a 0x35fc1e0874d14e6) (w 0xd5c3e187a90f3a 0xf9c3494025859a 0x36279800c811b 0x1fc2067c1b71781)))) (q (q (q (w 0x26ca0f3ce7b05ba 0x20bc43486430352 0x4c41cc8395102e 0x79c49681e3152e) (w 0xd5c28883f11246 0x240c861893700de 0x22d46aa81531266 0x147428c851509e6)) (q (w 0x150c8094131801a 0x6a6659881682a7 0x8764bb8827126d 0x24fc481893308a1) (w 0x34098893d043a 0x1fa4776426b8a26 0x60404c84b701aa 0x248c0d8850b17a6))) (q (q (w 0x1bc453893703ce 0x24da16ec00f0336 0x35426f8fa92142 0xc7e0c0809911a2) (w 0x272c16e83450a16 0x4c449e892d116a 0x1f7a19fc513001a 0x316c1fc8e7903d6)) (q (w 0x24dc853829b0956 0xd1418f41eb80de 0x142c649801505ba 0x1324706819b03d6) (w 0x144c496833f0d0e 0x22d4098893d001a 0x30ac0eb819483d7 0x42843f4815306ee)))))) (q (q (q (q (w 0x10c49b85e9096e 0x60427684550132 0x24fc28585431396 0x152c1da8513043a) (w 0x4c449e89031266 0x3c0f5800d116a 0x24f4289821c8087 0x2120cac00d0262)) (q (w 0x1874363849b009a 0x419c15880b30966 0x3c0cd8eed0a76 0x42c4be8e64810b) (w 0x47c5c48749014e 0x46c06a810501e6 0x248c0d88af28167 0x21662d808507f2))) (q (q (w 0x2cc7d284a504d5 0x7449b808501aa 0x24f408d85130a16 0x65449f806f116a) (w 0x3409881eb0086 0x1f045ed8936803b 0x69c49187511406 0x1bc5e98c5f023e)) (q (w 0x68a021c0df06aa 0x25dc3e0893f119e 0x47c49b87510ea6 0x240c499806f0076) (w 0xd5406f8043125a 0x144c00e851b0a2e 0x3554098893d001a 0x762a284fe801b)))) (q (q (q (w 0xd1440888490ac9 0x12ac2a588a70aaa 0x13cc0064043926e 0x2e2401c8466801b) (w 0x57c0cc81351056 0xe2c11381811dda 0xe60078097056a 0x34042c4f11239)) (q (w 0x1fc1fb400d89e6 0x255c4b280448167 0x38406c87790f3a 0x2dac66e8817101a) (w 0x178c4b6410b895a 0x78c1d5413197a2 0xca43d18e6c82bf 0xb342dd82e713be))) (q (w 0x1d8c34b8db303c6 0x68e1548ee8832b 0x35442dd836113bd 0x103c20b8e6683af) (w 0x3d7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,139104932773974),(3,633901772789642016570379354269),(4,631422266265784424690617557044),(5,5213057168912366278167256118657157),(6,118203741642805),(7,163),(8,28319437912706022954853820043815019679383313358888),(9,1121513967912951894),(10,14631420108),(11,63475837256996001871011892),(13,2040039),(14,77077876478042664127168687),(15,115759333264102050753077272),(17,15384854802590412783621),(18,8782592877547060216401835063681049),(21,4828476134962264234462901205556925385846882309),(22,72845455315073572302602373),(23,631425893670459576589214711860),(27,108313439338637),(28,626470203692711528907632943144),(29,34155954870277359087591444),(32,37728668508700704392643821735495566170989969915948),(33,76473708756670718595833897),(34,34714633838531342776260611281638668154468535779332),(35,51509734947890912404950546965856403460),(36,12953264180),(39,8560118009300698333224),(40,999908531435208839),(41,74357719601440902302081201),(44,114859316620756203868667949),(45,571992890360963092),(46,84121834545192),(47,15385039450175134900229),(48,1477242804748034053),(49,4169401053807041126425),(56,99135717629535927224434704),(58,79723788034088),(59,3800389605640485806088),(61,79723788017704),(62,84121834528808),(63,84122371432488),(65,648593671881523241),(66,16644759648),(67,83572548509737),(68,131956429430928),(69,25636626491),(70,9445854497301805334568),(71,436899744141484052),(80,572017632325894206),(82,515044717463179285298995593348),(88,508960088569225241),(89,72845344517513891003113512),(91,1067415241476546640),(92,5030433756674066670127401337692177),(94,8117490733720444018833),(95,1873559574641500228),(97,4462645154196358473610754666889351),(100,166648580986281990),(101,69827377504309),(102,619044376919515665840421158965),(103,14647169694375189299225),(104,23386802968141918349281942140558639806289027702825),(109,130870131137938629264220189),(114,869295894159401012),(116,9445818439365111021713),(117,999920074092650643),(118,1130506872912248884),(120,8117414157133615882292),(122,10000425012),(123,8117414155484079988869),(124,55617007907890002828402740),(126,42540468498610614810766361070618902690),(127,136349710721158),(128,10268876852),(129,66497856856305024539598900),(131,348491518001475305788168711197196873900112),(132,10000310324),(133,20771337619650504413168325064204099592),(142,732890728837639915922471985173),(144,13023964319322235707412),(145,8560118003803140194344),(150,105563317526592),(151,8707903660214080274472),(152,5192923329041046983426479872147631),(160,9224358429639392583858),(163,74961886890405145694969936),(164,11806335077677747380245),(165,8449410521610939695156),(167,10478448742390829391884),(169,125909048418501),(170,7121294481852439077005),(172,9372063014100818206782),(175,765085331584311425039440617497),(178,4219177004745136744132275436822568),(179,1387177409069359124),(180,8228238752157111845004),(182,572025878662881309),(183,544756488549490770724594622609),(188,8191340761509778399374),(197,1148541614467588280),(198,72845344589571485041041544),(201,9408924972110090608680),(202,3434487644787449425136089327407378440407687188),(204,6493974569610130808872),(205,139102919516317),(206,3689794720588882346055),(207,1153061709319610556),(208,9150620958300805275713),(209,6457081081462711713832),(210,9445872513348574822452),(212,106690101896437778190868488),(213,4611978777144930140165),(217,140202699579596),(219,454892702778204165),(220,10773132750418941878276),(221,10773348923201055662084),(222,262473513872351468957003456516),(223,95118829191208),(224,95118829854760),(225,125905692565544),(226,90718635196456),(227,125905154768936),(228,127008962027560),(229,95118829854772),(230,125905692565556),(231,125905155432500),(232,774709854475821097),(233,1026915284113858601),(234,1026915284114505769),(235,51177813401390209603075898020060315668),(236,846777896961212453),(240,209460992057364),(243,9150670555079096615127),(244,631421964366411451708906930366),(245,2150190460838805019495259122638869),(246,96218475716648),(247,127005338427432),(248,127004801294376),(250,391833510425591829),(251,126455515504681),(252,574473697957081919180745261096),(253,1116998273119723561),(254,1148557007630475457),(261,633902378359595187678180262087),(262,91820295004200),(263,4686022496006420693039),(264,16644251744),(265,8597011484801921089576),(266,6789194543930004275240),(267,8560118009300832780328),(268,8560081975006121230376),(269,76473265985273360310304932),(271,84122438516868),(272,324018750575533299625196843059971100861293675057135622),(274,2576128492270977033099029749374996),(276,1787976885251129348),(277,309517048790809822844986531844),(279,15385147569556372815908),(280,72846229970236628315570216),(281,102266259734690),(287,307041168638452088749129244700),(288,1657386790648389669),(290,139101174456467),(294,136354408931537),(296,70126147164355527891656745),(297,130869429976997551679963160),(298,633897844408075202315341512864),(303,11363433067675876794373),(304,14094924830806597050415),(305,136901613223976),(306,170427658133519),(307,3800470670434718097449),(308,999885439275049102),(310,129359121261711106125381646),(311,828748653367795845),(312,5172640920948884669455339540160674),(316,16980353230),(317,9150670547930928742545),(318,117658213384217),(327,122112945239820544485171238),(336,61146779990770190921103793021832724496),(337,277330607474187983474303238160),(339,106114751782952),(340,97318524297256),(341,132503030849576),(342,631425893449107674697244876988),(343,9335137974922450968628),(345,106114751766568),(346,97318390079528),(347,72846340749789057327202344),(348,114860054490519156277485576),(349,9335137995816192049345),(351,106114751537192),(352,132504104607784),(353,132503030603816),(355,6789203555527171481652),(356,8855234388183684874281),(359,33618529911249951626432171977823152672423033511956),(360,1319612969298419756),(362,12550823988),(363,12013690932),(365,5172611198900231597101911209214004),(368,1387141674136010772),(369,1148557008704299201),(373,936832844864520327),(374,101716839407668),(375,77380661434350473288622242),(376,103916265316404),(377,103916265185332),(378,103914923008052),(379,846777896962129972),(380,846777896961998900),(381,828760198978109492),(382,846774597487591476),(383,846777896022474804),(384,584376917884796147473044504628),(387,106115287646248),(388,9445881516149850865826),(389,136902151184436),(390,1148555359436914863),(391,631425893117021237673725141032),(392,101715093651496),(393,1139543209829146664),(394,136902151184424),(395,14362132566),(396,252565762797351157964002607108),(397,864792843481686057),(398,911223011752837792163388792849),(400,1116994422614433833),(401,1116998273120534569),(405,1720444884831576111),(406,33853944789819433645621292),(407,2576145827664243249198766473338924),(408,10920981455023158665252),(409,74357498236007317843329157),(410,139653479407679),(412,4169401060401426366472),(413,623994323761687709795039846486),(414,8892393618947298459688),(416,7895909093815544946774),(417,9187564022332774432925),(435,614088083069167101760437026841),(436,9408924963312520937629),(437,1603350193599430733),(438,106115557187636),(439,9408947487359112798260),(441,842263300809064500),(442,106115556941876),(443,1139514621251829917),(444,106115557072948),(445,95668719894569),(446,631425893449098647704700092468),(450,103915459944500),(451,139100905906228),(452,139100905775156),(454,572024229798387759),(455,77078208564454941185540148),(459,16644841496),(462,14093884498193162969135),(465,9445602263833278414911),(466,277332120254960645426268094510),(467,990895282651799686),(471,14942159957622517809158),(473,1144045709878091962),(475,3800484190579650371625),(478,3579028674008131797040),(482,15385147566805177770004),(483,544751954929962656136533475464),(487,508960088569380881),(489,15033639008),(490,262469584605138265085242023954),(491,136905372803112),(499,136904835899432),(500,1459221259950268420),(501,132506789388328),(502,128108608659496),(503,132506789404712),(504,37782843027600088183939097),(505,126458200121478),(506,950348591616016516),(512,193520556802127),(516,125358017388676),(520,38388006895661207953580057),(522,1117024664621449257),(525,70126147029240944149037108),(527,9076798001593970188423),(529,1040449721154461736),(530,69521130762137517467697287),(531,572025878327337020),(532,9408875427566387314822),(533,1144046262788145326),(534,14056914439506230026321),(535,1117024664621465641),(536,4612235510913610252317),(543,15053020595190753755202),(545,1080992019110461481),(547,77078356160951919358484642),(548,140202632470726),(549,15089999660526313381934),(550,572025878662783005),(551,99143871261571439259156550),(553,572025878327336989),(555,130307430326404),(556,871547570499917299768749309996),(557,14021110831815758454861),(559,17114521798),(561,563003285305827357),(562,631425893670518148125462642740),(563,39881383598817348051967330852317307016),(564,8560320698773867495464),(565,633902376256351068415522447400),(568,16644751385),(570,9408924972111030116393),(571,4787215711312213236697871264686121),(573,1148536115432759443),(574,210015244754991),(575,8892362092100639424552),(576,1860056472676393039),(577,15054263609028738867262),(578,69826572509271),(581,10335969332),(582,7637744768020833730696),(592,1657386792527913039),(593,1085495068914720932),(595,572025878327337013),(596,1121531563320287272),(599,1148554810351878184),(600,1085494519158644776),(602,9408924972110761877544),(606,1071984270166769830),(607,1148554810352246968),(608,7674624745369370665000),(609,140203907473601),(610,9408965512752537256096),(615,140202431144134),(616,986406527840714899),(617,1148531717184946321),(618,140204713058509),(619,9335137974922450845856),(629,9408965508355027689662),(630,968387180119597189),(638,123159664394265),(642,1843225),(643,1148548762098712766),(644,614056042955797040141665804313),(645,9150575970685123567641),(648,17114554525),(656,139103053660364),(658,4705979597358883408195119844065320),(659,876646),(663,77378373754336014173110312),(664,1148557009912447198),(665,77078097843478997297913991),(666,9408924972110560223272),(667,124833028320445410897633318),(668,136904633532440),(669,8449599697538193670292),(679,16710942744),(681,235851754471504),(684,1085469776657268776),(686,262463237744544753136515039236),(688,15436906723),(691,71946615422696261560994911438455848964),(694,77078245480472634096861318),(698,9335137994716076277824),(704,12102181084233474818073),(705,2031841),(706,1603336999258169389),(707,38387527307363277749952537),(708,279807698139001511263187812377),(709,235853633560605),(710,3579082717203525869585),(711,1441220604597764125),(712,9335137994714264248482),(713,176480005660701),(714,567611759503734255397161606097245829398557),(716,74958713987345482345054233),(719,68725987041340),(720,8117450199125244149812),(721,4685936913316963663932),(722,93394131715169874986106921),(723,8892371076208741384232),(725,1022615550695096493853028958249),(726,1121528813736009892),(727,67102393526068135914086532),(729,5192905997880718358043662117970065),(730,37782510824075525559132180),(731,42540468488699840941574639393667547176),(732,6789122479187864911893),(735,1139543211641413805),(736,106389383272716443484102660),(737,1657386790648406055),(738,1787984032748314628),(739,1589797059492626440),(740,77078245480487479785537713),(743,4612194980717128024093),(747,7674566190327542120583),(748,851275997957562420),(750,13429734148748914294828),(751,13429788193594314162220),(752,37480722248663321169739820),(761,1031445275376590981),(762,3209859582810577223684),(763,1135039063399170220),(764,631423777755140872549398274111),(773,693321384292941575513459335188),(774,115465919361883271978598478),(775,13503584176538181550126),(776,1112490274037334068),(787,1080995317645164718),(788,563009333559517264),(789,5152328798668263857952305454391436),(791,21104029974472660097447307751385874456),(792,4686022494356817584169),(793,54504352029562670621589363097424175112),(795,33853944789828779494457388),(796,9335137995816192106548),(799,9076838537839242789071),(800,631422266265752889048200282152),(802,9335174032860353331240),(803,9445818463005751959728),(804,636374026570292702559656312968),(805,70125040134514633423773736),(806,7896071240446439505981),(808,69219046921740840957354132),(814,9445872482558893522984),(815,828760199582089268),(816,9076883578784056729640),(817,314474552969025094856703647780),(818,1878068121400131634),(820,9150657044827888492583),(826,124809335308436),(831,1139514621251829812),(832,136905774579798),(836,14362550358),(837,9445872513899807907892),(838,828750302903738504),(839,1022420481855488052),(840,1253462),(853,1072088114281993257530836820006),(854,1022418281489924148),(858,4705979597358883394684320961953832),(861,4340792219695872951287995519500353),(866,9335097462319832473640),(873,84122438541352),(874,999905232900202638),(875,6490650879656345607374818617901060),(876,2292174755704676234238833057022001),(878,2150158270771006118245676865724462),(879,3579082725450198794288),(880,614091105309667963155753082920),(881,42540468488704677973162778158857093172),(884,1153061708313116862),(885,13023973341918680359004),(891,1112493574183149725),(895,1076487318427664544),(897,1657386790648520749),(898,42374030966153729269535117724626231348),(901,118208037281844),(907,1751936540138848260),(908,1148557009375043636),(909,16710893592),(910,9408708761390932197416),(911,33617381305830048516290899672118703036419306954792),(912,9335097462319832473764),(913,262473513872351464558688509956),(914,1823994134176776196),(915,8153969846717652795440),(916,1842008532686258180),(917,4685981954811802279998),(918,990910128676118580),(919,139652339056665),(920,65799361937179488462671738836804452414),(921,138555176222745),(922,68916889231285581740482612),(923,1445717610041311280),(924,1148557007965921332),(925,15089733919008555704326),(926,3318029),(927,500916415587222887709215670744273933254700),(929,3252501),(930,2435204420304856203268),(931,2398355979150169522201),(934,1396172513696170031),(936,3514649),(937,3547417),(939,1139542110049198132),(940,3318043),(941,3350811),(942,9408758316379996889233),(943,3514653),(944,3547421),(945,1387177408263987241),(946,3252517),(948,3350821),(949,9445602261633315512372),(950,9187347846801478811700),(952,140202699505868),(953,14362001432),(954,3481897),(956,3547433),(957,8620969961438410949266135018946574),(958,4169256927621164466193),(959,1783483730447679532),(960,126035017979635242799349786),(961,1819512527466643500),(962,1842030525603495980),(963,14352044320389790793794),(964,59485508672314747789346716269643661378),(965,13577312604387119865903),(967,4686022494356817559590),(970,15385147558008749203476),(971,15033171992),(974,3547445),(975,828760198978150452),(976,86321596096564),(977,3137847),(978,42374010698603939561112807536918429736),(980,3547447),(982,14942340130748496445506),(983,1135039063399112893),(984,49185310210178036911083786879453495337),(985,123314344715807602564980802),(986,119697677108564913964982318),(987,1085487370991141009),(993,3547457),(994,3252549),(996,77077913128302342915104820),(998,9076816018191838306356),(1001,32038969451239472898449412),(1004,3023177),(1005,3481929),(1006,4169401060402500149268),(1008,15101247574),(1009,140754468184116),(1010,14610298737421724516418),(1011,463893304023654420),(1013,13134568224770857803817),(1014,1026875694917255192),(1015,1711436584052023349),(1016,136354073264332),(1017,1148535560240545856),(1018,309517048606306346713332465668),(1019,129661205300298055097196564),(1020,3514711),(1021,3023159),(1022,77078356138427325628039220),(1023,125908712800453),(1025,17613609726801040847736056702350442500),(1026,4612194980714644938793),(1028,1153061709319733421),(1033,3514721),(1034,77380587633869427754893516),(1036,77078282130749906077515828),(1038,896305396288897076),(1039,14020097521898996146268),(1045,80274080735272),(1048,9408979020803647135906),(1049,13577312601638340780073),(1051,118210050556051),(1052,435607954930828453739312696836582212255750),(1053,15385147560757058314260),(1054,1148554809747972148),(1060,3481969),(1061,13577366650332836798481),(1064,72845344517513890667569192),(1065,1112492474402897972),(1066,34156139261143708042731537),(1067,4422097670079130550668317504446504),(1068,8892375604548789968948),(1069,33854018585804027250196524),(1071,77078356138423477672886324),(1072,115461677079162465094197310),(1073,631425893485965109305076252724),(1074,136904230830105),(1077,227057674493990),(1078,1153060608666992797),(1085,9408623198495906701364),(1087,77078356079875578777509940),(1090,1148557009912471759),(1091,16710893593),(1092,1112492474402766900),(1093,139100570230836),(1095,548888),(1096,631422266265752870354556452904),(1102,139104932306996),(1107,508960088569380905),(1108,86321931657268),(1110,138003474448453),(1116,74357830281905344559308935),(1117,1788082988123365396),(1118,74357424408490929508958375),(1119,77078356133924276226678977),(1120,1860048775423909967),(1121,72846230033291969760231464),(1122,7748194937403885985732850482200580),(1123,125358017388679),(1125,1153061709319864508),(1126,1261037034399662085),(1128,7564011834922329342097),(1129,279807093676109723846278717476),(1130,72541157559089942221217816),(1131,8892312514568165326888),(1132,633902378285772162791220944948),(1133,1035949973442117792),(1134,10330451429994159874056),(1136,594278926303732231058777817224),(1137,115463336817712947876102152),(1138,126454038577239),(1150,419248647505930095806747381927993737068585),(1152,10537312308),(1154,136349240836228),(1159,13577375657531822956585),(1168,176476985540616),(1170,172882219891452806934580258252613461950508),(1171,225),(1173,1843224),(1178,9076870068535266394247),(1184,9334737104521325355032),(1185,103365100068916),(1186,175930383802416),(1187,9408839364680615075981),(1188,76473782579684604398510133),(1189,1950094376336465940),(1190,2892057),(1191,911232072313303401007386591279),(1192,572013784035090494),(1193,210015244755006),(1194,1044961019980455988),(1195,3416421),(1196,9408884439714182652111),(1197,108313439240333),(1198,77380587633858429014261812),(1200,3383639),(1201,3383607),(1202,3416445),(1203,846777896962039860),(1204,990907379897016372),(1205,563017030879158364),(1207,103366442246196),(1208,8449626711987856973876),(1209,51510160965148391581751650419803832326),(1210,1071984270166614182),(1211,9408979024653212942551),(1214,3383679),(1215,8892375604550803234868),(1216,38388006967749042118557776),(1217,11363757328498918924313),(1218,101715093749800),(1219,1148557009912430812),(1220,1153060609405583580),(1221,106115691282594),(1222,77378373754334915199254673),(1224,4612235513111626752041),(1226,1157562001888608320),(1228,1148557009912299708),(1229,81922609283096),(1230,4169428084752466501714),(1231,3137889),(1232,25703489616),(1233,9445881521099733917889),(1234,141295700901952),(1236,1400652473018236964),(1237,436899746759098376),(1238,436899747228958790),(1239,2892097),(1240,21542740048),(1242,101709120864280),(1243,9445881489759491457177),(1244,210015244730433),(1246,563017030140919868),(1247,855770251199193230),(1248,107603732989098573951705156),(1249,1843414),(1253,136354408882380),(1254,1130504672546816052),(1255,3023207),(1256,136349710721076),(1258,1153060608666992819),(1260,4612194980717195272240),(1261,1139528916379344948),(1262,950360687451996212),(1263,262470492037476332793191841836),(1264,8560320677882342178868),(1266,1085494519158644788),(1267,626472622134718654160500687036),(1269,1139543209829220509),(1270,1261037034668236817),(1271,5192923322692747408753945948192913),(1272,175934678769712),(1273,436893148682633264),(1274,14943123743886230626310),(1275,3416373),(1277,227056064061503),(1278,1148557009912398008),(1279,14832746653),(1280,72543814110942078954512519),(1281,1139543212379906212),(1282,3383655),(1283,210015244476478),(1284,9335052421375286984858),(1286,891790800672841767),(1287,9335079406134445023319),(1288,4685981961958627721264),(1289,9445602263833815302289),(1291,76473413554704757569093789),(1292,1860056473280094255),(1293,3121509),(1294,1391681012522254396),(1295,14020097521897922011165),(1298,10920927384338228887577),(1300,435607955214782188190436114303638191620102),(1302,571992890830897190),(1304,4612235510912603635741),(1305,3726512548007251353608),(1306,1148550411634647175),(1307,2629929),(1308,5152286701149666042906179533938824),(1309,76775054650753708889211022),(1313,227062506512466),(1315,572024229395660862),(1318,3449161),(1319,53331683213320),(1320,1416267478904474746426018125508525269551751176),(1321,53331683229704),(1322,83572547723273),(1323,572024227046506534),(1324,11363649242107861958661),(1325,1031448572636569773),(1326,508966136084504593),(1329,4612235510914415722556),(1332,180333934338116),(1335,563003285842878534),(1336,1589839394113216572),(1337,169328817643556),(1338,11990861078954968186946),(1339,9371945894126522990734),(1343,1396185707835727910),(1344,23623245921),(1345,4612172460519632535612),(1346,194068164886588),(1347,436899745752399932),(1349,2398355985748044693524),(1350,193521630584924),(1351,123159664853088),(1353,1661854653530554376),(1354,4612235516959917588540),(1356,1044961022799282309),(1357,1441220604597739537),(1358,6936818032816577216652),(1359,1148555905367113890),(1361,9445602261634255175837),(1362,76169411036720840517574803),(1363,3514697),(1365,34155733378734739530481672),(1367,34155733387751284634075144),(1368,76473745654672370307825840),(1369,193521630584849),(1370,1787965337157812228),(1371,633901772789227611178028703764),(1372,633901471333153050184327233708),(1373,9298023808193461977243),(1374,1148539963320828061),(1381,63474551769304308966083993069517905969),(1382,1477242806694625288),(1384,66498041319243261519470732),(1385,436899746759081992),(1386,1477242806694625348),(1387,1612459097813557295),(1391,563012082002829357),(1393,4169450602750603296816),(1394,508960090381402120),(1395,14906410425567597305916),(1399,1010196854899879905402200621122),(1403,1148553160883421371),(1408,436899743067701265),(1409,3579082725447514095624),(1411,1108003719927685318),(1412,1108012516356276431),(1413,1148553160883396798),(1415,9445881522749001547966),(1416,990895282853224595),(1417,117661570228358),(1418,986391683225854100),(1419,180333933830214),(1421,122414069709916001290829830),(1422,153935184863237),(1425,703217044707567982593469292564),(1426,14020088513050473570349),(1427,1441187618913329169),(1428,1416263396679288190627311359769991481307529257),(1430,9445818464106941358256),(1438,8892267488468502978696),(1442,66497856833787026402869393),(1443,1085497268072390852),(1444,51177306242105847302383458256748167174),(1446,869298643609600157),(1449,1477242806694608904),(1451,1148557009039663292),(1452,34156213174254881468710950),(1453,572019280922140720),(1461,23623114769),(1464,9224227824150620029085),(1466,72845898068465885713244308),(1468,9076843046387410083975),(1475,130302598029444),(1476,9798992004),(1477,34156213151733582917926950),(1479,1135012671898640540),(1481,1153060609405583548),(1485,8707908163813708087502),(1486,7748791668936527646594459767537743),(1488,8781650092566125265041),(1489,9408924972108614082722),(1491,1139516821281816738),(1494,51177428023221085793878941840464576518),(1499,6247616059698279057990599152410644),(1501,9445881522749001416894),(1503,869296994543485073),(1504,218257487503364),(1505,13208440776058035019817),(1507,155037179543579),(1508,1387164214594281513),(1509,1139540462862303411),(1512,9445872513900143747292),(1515,1950093276489261064),(1516,37783101282018770190213128),(1519,1116998822943662096),(1521,4686022496006085288016),(1523,572024227247931452),(1526,1148554259388358860),(1529,999903581619495047),(1531,193520556793885),(1534,9445881521099734130863),(1538,24763965520),(1540,9445881522749135503548),(1542,14942159953224739758086),(1544,4169401060404111065148),(1545,1720545490481061935),(1546,9408924951217557602464),(1547,9445872508951535780027),(1549,13024392226159095652360),(1550,3800484190579449045033),(1551,9445881489759759892637),(1553,13577312604388260847633),(1554,277330607695589446404865884176),(1556,1148557009375387855),(1557,76473265944715673285705885),(1560,572013781887369263),(1561,4169450602750603173905),(1563,1265580220942393389),(1564,14020088501504192159789),(1565,1711436584052072507),(1566,1148550409084174481),(1567,139104865722574),(1568,77078097884006443927306402),(1571,69823149596710),(1578,14499438108649850052614),(1579,1333122117302255641),(1581,120960709066900),(1582,120960708673605),(1587,1441221708136063035),(1589,1477234009930588168),(1590,108312969494662),(1591,1612350795918622799),(1592,4169459609949858037808),(1594,1333088032240345093),(1595,15385147562958698979373),(1597,120960708026389),(1601,9408924951217289167001),(1605,9335178527112722612397),(1607,4888607949871806898032869645623431),(1608,8892262985418631422092),(1609,1085494518219399313),(1610,1148557009375428796),(1611,572025876515250217),(1616,981902380337037398),(1617,1445725305884565583),(1618,176480140083262),(1619,120960977502356),(1620,2398292928205630521352),(1621,1148557009375502524),(1623,1085469776657268881),(1624,572025878663102524),(1632,21542740060),(1633,77078356174462170833584300),(1634,13577366650332836921392),(1638,1080987069898653895),(1639,193522435891229),(1640,74357719601440902302130351),(1641,140204712665245),(1644,1108007568553951303),(1645,18858385488),(1646,436893145997934600),(1649,1121502421094473780),(1652,1711436585126035547),(1654,4685936901221194735624),(1657,572024230268117084),(1658,210015244755054),(1659,9445854497302611009720),(1667,1720444884832100431),(1668,1585335795895246877),(1670,58337681405932864185581713),(1671,226504764604424),(1673,563012082338471996),(1674,210015244632123),(1675,9224480049372071608498),(1676,4612194980714980483113),(1678,67),(1679,1153061708514443439),(1680,314468809833471633322033012780),(1681,1153061707238989984),(1683,9445881521099398504670),(1685,1153060608667033757),(1686,1153060609606557853),(1687,1153061708514320574),(1688,1139548160517439645),(1689,1148557008569901229),(1691,139648178307159),(1693,138554573168781),(1696,1589806406750773265),(1697,210015244755009),(1698,1080994217999245484),(1699,9335137996365948010660),(1704,169328817643540),(1705,58337607600936672474448025),(1706,1761304),(1708,76473745681695617339662520),(1710,66498484090639526938230929),(1711,1135039063399170237),(1713,53332153065480),(1714,572017632325795902),(1716,72845344589573134576918664),(1719,1396185707030372393),(1720,1148557009375502556),(1722,238057085739056),(1723,1441214007528095761),(1727,1441220604597878837),(1729,1144046262788145329),(1730,16711680064),(1731,58488567378209362966962027421277470764),(1733,8892375605649576943782),(1737,4612194980717128286268),(1739,114859759342613973703311405),(1740,77380587633858430155210914),(1741,37783433282871452972195881),(1742,8449347462419258081413),(1744,15385147558008279416877),(1745,131957436235919),(1746,107599010140683813456879657),(1747,828746454008995976),(1748,563017030140698653),(1753,572024229797994543),(1759,1657386792662081584),(1760,1585335794821365789),(1761,193520556802065),(1762,16643702808),(1765,131957302001805),(1766,15385147558008749203492),(1767,138003474841748),(1768,13577312604387119996969),(1770,42540448193913860576834153861061484706),(1771,9445881515600564813984),(1772,14906410421716554948637),(1773,4612194980717128286244),(1774,13503584176538181550119),(1775,732948758531360015135107252228),(1776,16710811672),(1777,140204377366732),(1778,704536),(1780,136905304703000),(1782,9445881522749135691999),(1783,8818115686514758762544),(1784,136905774579814),(1785,262470492037476332790507159556),(1786,14906410421716555104297),(1787,1477234009930588228),(1788,5608377720134768689176),(1790,11363649242107862130708),(1793,1153060608667254963),(1794,927853683961716870),(1798,9076838537839242788999),(1800,32039855025576994484535300),(1802,279807395833728110513388732462),(1803,9408965514403885097150),(1805,1333091880732491801),(1807,4685936921012739637289),(1808,1477237308465479748),(1809,1391638675888308232),(1810,9445881521099197178046),(1813,10773348923201055662093),(1814,10773132750418941878293),(1815,188023401308247),(1817,1860056472005304382),(1818,53174799185892145231849694438059352070),(1819,2535563670948496279326200072478766),(1821,572013783363887145),(1823,227056064061478),(1825,279808000370424893023302664236),(1829,572025879736934497),(1830,572019281996030039),(1832,1612476699126849623),(1833,572025879535607895),(1834,436899745752383536),(1835,9076838540038198648975),(1837,235852828254300),(1839,15436669071),(1840,2080894),(1841,1387212592636117012),(1846,1720444884832018511),(1847,1477290084553531417),(1850,193522435891277),(1853,1085494519158989007),(1854,11806425149670295044137),(1857,9445881489759759958192),(1858,1842020080779730948),(1861,119688342123810798424244268),(1863,1657386792661942317),(1865,1477236209624916038),(1866,262474118076930293647676858374),(1867,14905541226988472623148),(1869,227056064061481),(1870,218258897125380),(1872,1711436585125814331),(1873,10920981420936351916049),(1875,7121240438656910631054),(1877,9335137989766461898914),(1878,891803995416363143),(1880,1148550411634647238),(1881,14610330271413866733609),(1883,11363433064927097757716),(1884,9445881521099398504638),(1885,1441221704109383721),(1888,1819512527936544812),(1890,626473226597592412882832957588),(1895,74357830281905344559308966),(1896,8892262976621531725960),(1899,140200551743650),(1900,59243416400319521383055493),(1903,14905446628856040955950),(1910,76472675441733133644497041),(1921,4612122918172804685860),(1923,628947897750361596845895303334),(1928,136349105725449),(1930,572019280922140680),(1931,77380587539282836839481501),(1932,9371945894126724317326),(1935,3023169),(1936,37783101282035265012547652),(1937,37783101264017565485015076),(1939,9335174030110970650808),(1940,8117436690524915531916),(1941,1612350795918622767),(1947,14906410425567597305885),(1948,1148555360443424943),(1949,9187564042126802657476),(1950,631424986976148929156377723040),(1951,5192928284428497916926314138050640),(1952,4612122911576070422557),(1953,1603372184301789285),(1955,1585329197751697425),(1956,986376289861664908),(1959,1441214007528112145),(1960,34156139261156903927382064),(1961,7674777876553801015432),(1962,508960088569397265),(1963,122113314269304002955452469),(1965,77380587593326032367927453),(1967,508967238280945744),(1968,486445391383273513),(1971,117661570228367),(1972,153933305774097),(1973,1477234008655208465),(1976,12101573072442370629649),(1980,1033125766064871907334),(1987,77380587593332631518183569),(1989,77078356138423477672886429),(1990,9445881516149313994914),(1991,614084758006532751171349880980),(1992,9445818463007429484711),(1993,14905446628856175140881),(1994,69823350931494),(1998,17046904958),(1999,512560070679870683213390626860),(2000,1612345298226176041),(2001,1153061708514320559),(2003,119687567306487366479626277),(2004,508960086958481428),(2006,122113314206249757130080309),(2007,4169401036213244305413),(2010,9150274191577006022788),(2015,4169401060404111065105),(2017,8560320695475333529748),(2019,1153060608063275196),(2020,1603336999258103813),(2021,12101573074643205824517),(2025,9150665977799572135956),(2026,508967237542608944),(2027,14020088508101261893661),(2029,136902083346496),(2030,9408979015305954599074),(2031,136354475475031),(2032,626464762382690031313962139793),(2033,77380144655278989490118816),(2034,1459221261091119108),(2035,8117414157133615865989),(2036,999912929481719953),(2037,67405252188283597323616392),(2038,7637807827212716613768),(2039,1139536614974398628),(2040,135804451586196),(2044,14905446628856040898589),(2045,14905446626656480772125),(2046,125358352932996),(2047,1441187619047596049),(2051,11807303351597028188180),(2053,8117288054694178087052),(2054,1261037034668236808),(2055,16644243543),(2056,136902083084312),(2060,15053020599039849799746),(2061,846783026726225685025485504516),(2062,193520556679197),(2063,572025876515201041),(2065,13208377720165559361615),(2066,1441187617906696221),(2067,1000348642941646050462498267156),(2068,1365185175439622160390),(2069,6490650879657268016648745269075997),(2071,9445818463007429754929),(2072,12102523333613684621382),(2076,463926290983329833),(2077,2150098845719558013830939430526982),(2078,1153061708849963198),(2079,5152286701149666038394332562653319),(2082,141304224686144),(2084,2924897),(2085,8892253977669620867212),(2086,9445818439364708155549),(2087,9445818439365110669373),(2089,1787965337627672585),(2090,9408924972111030304974),(2095,76170812710020874381303895),(2096,32039854985043497655148548),(2098,869298643609600052),(2099,1031445275376517253),(2100,77380661434359819607441570),(2101,77078356160951921304895650),(2102,4612194980717128065053),(2104,7895909108658213396501),(2105,16912687228),(2106,828746454008995975),(2108,175930383802428),(2110,188030649032774),(2112,23623114831),(2113,9408924972111030304961),(2115,126455515504777),(2117,139101174472756),(2119,1603340847750594565),(2121,1878070867628875802),(2125,8412706204991989383300),(2126,136904499298328),(2127,869299744127860893),(2131,10537312390),(2133,128462463042712374295805999),(2135,16912449560),(2140,138555176222744),(2142,37783101282034714921148469),(2143,4686036006805437251664),(2146,8412152194057900466201),(2147,386283236050378982394293657624),(2149,136904230830166),(2157,4612194978515957301277),(2159,563003285842821180)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743052 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x248a10ec00f13d5 0xe0c003426b956e 0x13ba003c00f0a26 0x1a8c3ff81530c8e) (w 0x16445e88bb71312 0x3f4c00784c90bc6 0x1bc08f874b13ee 0x22d406f826b01be)) (q (w 0x24742898321000e 0x13cc450800d11ea 0x9ae20f8b88800f 0x199c0bd8c8b1315) (w 0x14ec5c4841f015e 0x60c0cd8b1102a6 0x3f4c06a8c5b20ce 0x23d41c184c90a26))) (q (q (w 0x3572158c00f001a 0x383468689cb02e2 0x60c34383a7142e 0x2f0c751892d1102) (w 0x1e4c3cc8a050eea 0x6c449b83830992 0x2b2a0b8c00f1246 0x22044e087eb0322)) (q (w 0x1f5414e895712fa 0x1bc5a98aab0fae 0x37f406a8c5b07f2 0xac449181b102e2) (w 0x144c1c18321059a 0x24dc45088f5123a 0x13cc0068007208a 0x22d406f8fa882e3)))) (q (q (q (w 0x1c822893702e2 0x13cc450891d001a 0x60c1d483e2800f 0x23d41c18f17054e) (w 0xd9c4964171801e 0x429c289819197c6 0x23d428984ab1e52 0x372c49b8695001a)) (q (w 0x8746968d2b0706 0x3447a851302e2 0x262c7f6885682e3 0x66c15f882b0072) (w 0x3c0c183831622 0x2474289850b0563 0x24740b8904511ea 0x1a8c0984171801a))) (q (q (w 0xb045e883eb0263 0xb7600790451d56 0xa8218fc02907d1 0x1cc43f283a10c06) (w 0x22c032806b1782 0x213443a84ab19ba 0x37c48189330fee 0x145c28d891d126e)) (q (w 0xb7448e8171116a 0xb76289800d11ea 0x304c13285c304d9 0x1e9c4ef8d210c0a) (w 0xd345ce8875109a 0xb9c17281b5068a 0x1fdc42688750f36 0x37c48189330956))))) (q (q (q (q (w 0x144c16689371246 0x5c445a85170a36 0x2474450800705ba 0x27dc81341b589e6) (w 0x403423c874b0f5a 0x1a8c2f48f110fe2 0x24cc36586cf01d2 0x3aac12d80df1206)) (q (w 0x9b600785bf1316 0x2cf40bd84b71395 0x220402b81890152 0x1e6c3a889ed023e) (w 0x262c136834505ca 0x3c75585bf01be 0x146c47a8513059a 0x247400690450a2e))) (q (q (w 0x22840038171116a 0x2052003c4f3036a 0x25dc0b8c2ef03fa 0x1c49f89a50d42) (w 0x13cc00688f50a26 0x5da003c00f0d5e 0x6d609a8b11213e 0x2c9467a832f12a5)) (q (w 0x2034405896512fa 0x145454081fd8d2e 0x24dc49989030a32 0x60c0da426d927a) (w 0x1c13641b5801e 0x2e22136c4f3123a 0x13243438e0d0392 0x33e16680ce85bb)))) (q (q (q (w 0xc8624f89a11cd9 0x75c3cd87511175 0xc8421f87e50e76 0x75e34b81111b66) (w 0x7244c5853d0b5d 0x3c0c184b103ce 0xca40eb892c8653 0x1f920ebc9031266)) (q (w 0x22c3e94329819e 0x25944be8a1900b2 0x205c406880b0f3a 0x6dc194849f0aaa) (w 0xf1a02cc2cd0d2e 0x60c7f3809100f6 0x5540ad41b7801e 0x60c07981351622))) (q (q (w 0x164491432f801e 0x2474481893303ae 0x146400688f5127a 0x24f428e88b50a2a) (w 0x1a1c7064059923a 0x97c1cf880283af 0x36cc52b8763032a 0xb3434b81e302be)) (q (w 0x79c29e81d682bf 0x26406141958992 0x30e0078183096e 0xfc0ca815f1259) (w 0x316a0afc9031266 0x2e2407981b502a6 0x294a0afc5f302be 0x1bc194849f19b2)))))) (q (q (q (q (q (w 0x24cc2c3892d0d0e 0x248c31684c91206 0x145428e88b502be 0x144c00688f50a32) (w 0xf4825808684bf 0x5a45a6837f03a6 0x60c082809f080a 0x1a40854087801e)) (q (w 0x21c5c480c31102 0x240c499825f1396 0x9b402c815f1246 0x146428a851d116a) (w 0x23d44508007127a 0x13cc289891d001a 0x272c23780cc80b3 0x56c33686730cee))) (q (q (w 0x4d441b80d3036a 0x144c0c1805901e6 0x147445a800d11ea 0x2474003893d0992) (w 0x125c7f5405989e6 0xfe46e786ec80d3 0x3c447af8a4f0bf6 0x1a142a283ad036e)) (q (w 0x24dc2558105127e 0x164450800d11ea 0x17cc49b89230b9a 0x1c49e851d116a) (w 0x21e28984f3123a 0x60c5c480510891 0x1462a283ad08f6 0x22d402c893f010e)))) (q (q (q (w 0x2474003893d0a3a 0x21e279800d11ea 0x24f428e83691169 0x24fc043891d000e) (w 0x13cc00688f500b2 0xe9c4404087801e 0x6c44028855068a 0x142f989230b9a)) (q (w 0x24f449b84ab00a2 0x22d400688f50a26 0x23d2066c93d0a3a 0x21c066800d06d2) (w 0x24fc28e88b51142 0x2474003893d00b2 0x1e278800f09e6 0x363ba87db0c65))) (q (q (w 0x1c02cc11b1aa9 0x21e171893e800f 0xe8413285c30ef5 0x1c941728ffb0c0a) (w 0x47c0888065021a 0x213443a879b0ea6 0x1fdc40b88110f4e 0x24cc00384ab151a)) (q (w 0x24dc16680df1206 0x247445088b5010e 0x3364068a8c810f 0x1c043893d1076) (w 0x22d406f891d126e 0x396c43340879142 0x27b415040f3943e 0x20b456b87531a2a))))) (q (q (q (q (w 0x205c3d3884d10ea 0x42e54687f718e2 0x24cc00385fd0956 0x5c20afc0df1206) (w 0x57c49f89a50d42 0x1abc4968937076a 0x247445088b5001e 0x253c4ef415f810e)) (q (w 0x28144248c6f1c86 0x196434c869b0baa 0x298c541880b1022 0x24cc2558a8d1a26) (w 0x24b400381719206 0x57c49e893706c6 0x21e45a891d010e 0x12ac06f85fd0215))) (q (q (w 0x57e2a088be8217 0x24fc48189330215 0x24b41da800702be 0x228445a8279126e) (w 0x2c1a085c087123a 0x9e420e84c90d0e 0x332043c0870216 0x24f41b180df0f2a)) (q (w 0x228400388b5010e 0x2b4a043c937123a 0x22047888f471836 0x24dc00384ab0562) (w 0x3fa2066c91d0a5a 0x334450410b8306 0x23345e040cd810e 0x2864086877f20a6)))) (q (q (q (w 0x202c1a783610ea6 0x12ac5468a63102e 0xcbc5c4415f8d2e 0x18fa0dac1b70363) (w 0x14ac4ff81b79396 0x1a1c4408423036a 0x1c0af41d38992 0x228449b89031266)) (q (w 0x57e48e80cd127a 0x2d42c0840b0891 0x2204415800a84bf 0x2934424871f04be) (w 0xd1440788110b6e 0x1440828171151a 0x15141d6847b0306 0x1c0078685126e))) (q (q (w 0x33449e8087125a 0x57c49f88a1123a 0x376c3a988dc8017 0x3d1c49188171b26) (w 0x11ec0e982dd00d6 0x24dc45080070a8a 0x21c0af800b127e 0x2e48e80cd127a)) (q (w 0x22047fd81891645 0x1d8485589ed1636 0x24cc40b88110ea6 0xb3408880df1206) (w 0x3a40c48fe0810f 0x21c2ab84ad1102 0x21d43d383b5208a 0x37c48189330fee))))))) (q (q (q (q (q (q (w 0x398c3674087801e 0x150c4e58c3f0bd2 0x21a066c3b5208a 0x2e4a043c8b5021a) (w 0x30fc32384ef174e 0xea44c58eab0bd6 0x1fdc3cd80cd010e 0xb044818933000e)) (q (w 0x37c1da9045059a 0x21e00784c9116a 0x272c323866709dd 0x17ac2948c3f0d92) (w 0xea44c58ba71d56 0x3c26483b5208a 0x111c6148c08819b 0x4114043893f0d0a))) (q (q (w 0x3c42043c00f076a 0xeb409581770312 0x1d7c08f814d0a8a 0x260c49f879b0ea2) (w 0x21c49e83630822 0xb3445a80df000e 0x2c450891d125a 0xa0405484ba810f)) (q (w 0x185c6c58b2d0caa 0x30fa082c3ef03de 0x4147558529036e 0x411434384c9019a) (w 0x21c00782c1076a 0x78450f40cd8016 0x24fc066893d06c6 0x22d406f80870326)))) (q (q (q (w 0x21e005891d1142 0x3c04389eb0015 0x41650e8d50819b 0x220478884ad1605) (w 0x148c05381b4829b 0x272c085801502f2 0x30c0da410b8306 0x136c0da40c38a56)) (q (w 0xfac2f381c30afa 0x33c04b89230332 0x534061810b1316 0x60c1608903000e) (w 0x148c0da40cf801e 0x33c3bf410b802a 0xd3c4968db306c2 0xda449f8697020a))) (q (q (w 0x228448e800b010e 0x24cc066893d000e 0x30c08540cf801e 0x534061cc930846) (w 0x2c04388a1000e 0x2202067c0cf123a 0xd843bf40c38186 0x2ad44de810b869e)) (q (w 0x53634b8db30222 0x155c4058a190455 0x57e34b84ad14c6 0x1c0a6892d0186) (w 0xda449f89031266 0x33c07080d9001e 0x24f4005891d1142 0x20e2005c087019a))))) (q (q (q (q (w 0x44408687c30ea6 0x2a3460888170732 0x240c499800706aa 0x3eb2043c9371142) (w 0x43403287251d82 0x1f0c4a5811f0222 0x19654688170ea6 0x30e1cd81110dad)) (q (w 0x10d41818353008d 0x22047888fbf1aee 0x205c3d487c30956 0x384546880f149a) (w 0x23d449b806501b2 0x42023c9331206 0x46296819b061e 0x442968c5d008d))) (q (q (w 0x384061893f01aa 0x2a3440b87c30f52 0x247447a893700ca 0x4600389331206) (w 0x2b7c79187231afd 0x4449e8357217a 0x205c3e1806501c2 0x240c4998007151a)) (q (w 0x22d448e88f5126e 0x2c47a88a1010e 0x8f47604011923a 0x1d2c2848b1b0b1e) (w 0x414088810d0f76 0x20c449e85b51076 0x1c112893f0a8a 0x23d41aa89031266)))) (q (q (q (w 0x3c45088b501be 0x30a461f8976808f 0x2474005804680cb 0x129436e40478022) (w 0x25142ab840104ba 0x205c53f8a070776 0x1d4c4b1897d0f82 0x21e1cd87490ea2)) (q (w 0x1f4a061c39b150d 0x1ea44be89451826 0x154440b880b0f86 0x3840618353068e) (w 0x129c49e819b0c16 0x240c4998007010e 0x33629689768187 0x1e543a585110c15))) (q (q (w 0x1c2a840cf86ae 0x1fbc1cc87d2820b 0x1f0c4b28da11afe 0x3840828817101a) (w 0x24fc066893d019e 0x240c49980070186 0x30e166891d11ea 0x11a067c3571961)) (q (w 0x228400580110186 0x22d406f87dc8017 0x2c48e88a1000e 0x31ec5694011926e) (w 0x14b4255806f0fba 0x2c48e88a1000e 0xae42e28eb2808f 0x25945268ddb1c36)))))) (q (q (q (q (q (w 0x203c1a782df0ef2 0x298c0708817101a 0x24cc3ee8a8d15a6 0x2b42061c4ab00de) (w 0x3a9c05d80ab13fe 0x1a5c06140bb801e 0x1c49f8047127a 0x247400889370016)) (q (w 0x150432840479142 0x1124267892317da 0x1e744ab8965008a 0x205c406840b0ef2) (w 0x2b9406a80e101b2 0x24cc00387dd151a 0x334c49e806f1206 0x2c48e88a1008e))) (q (q (w 0x4647a8011126e 0x1f7403781a91519 0x2c49b80110536 0x4600388a1123a) (w 0x24740058007011d 0x11645a88a101be 0x2a023c6851345 0x1c450891d011e)) (q (w 0x13b429181b0811f 0x30e64981e7032a 0x1dfc5128a190edd 0x37e06c80e10aba) (w 0x88c1a782a51465 0x315455a878d01be 0x24b406189230222 0x57c0a68d9b1102)))) (q (q (q (w 0x240c4998007059a 0x1bc06c80e10c5a 0x24fc4f5893d0d2e 0x247400788f506d2) (w 0x4446608a288187 0x24fc4818933010e 0x52043c007019a 0xfc464889230ca2)) (q (w 0x15144a38abd195e 0x604067893f0a22 0x24f41ab858d1102 0x3c4998007010e) (w 0x23c06a80d90186 0x2c48e88a1008a 0x8ca003c4f10022 0x3c4c5400b801e))) (q (q (w 0x1160078aa28023 0xdda043c00f153d 0x3c2ec408f801e 0x33600790648187) (w 0x284a067c00f1699 0x3c5d340df801e 0x536007867e820b 0xfd20afc00f177d)) (q (w 0x3c6204179801e 0x65600782c68327 0x34320ccc00f1745 0x3c6cc41a9801e) (w 0x6d600787c88363 0x354a0dbc00f1855 0x3c40e41c3801e 0x786007885e83a7))))) (q (q (q (q (w 0x21ea111c00f10c5 0x3c07c422b801e 0x8ce0078f5a81f3 0x3aaa11ec00f1fb9) (w 0x3c776425d801e 0x99600789ee84bf 0x3b5a136c00f12b9 0x3c8354281801e)) (q (w 0xac600785908543 0x32ba15cc00f20d1 0x3c6ea42c7801e 0xb7e007904c85bb) (w 0xf1a171c00f16e9 0x3c0aa430f801e 0xca6007909e82ab 0xc220b7c00f02dd))) (q (q (w 0x3c1c74309801e 0xd0e0078342867f 0x135a1b3c00f0ed5 0x3c1384377801e) (w 0xe2e0078f8a84e3 0x3f21c7c00f1319 0x3c16d40fd801e 0xe9e0078f8c85b7)) (q (w 0x8c21d5c00f0b5d 0x3c1774231801e 0xda6007836885df 0x11aa1e3c00f0e39) (w 0x3c2ac43e3801e 0xfde00786b487eb 0x1492200c00f0c81 0x3c232441d801e)))) (q (q (q (w 0x10f600787b08847 0x2242223c00f0ff9 0x164003400f801e 0x78c5498dbe800f) (w 0x1fec48740598bfa 0x30fc2df44499ade 0x115600883e088a3 0x1176036829d00b1)) (q (w 0x24fa1f1c6fd07c5 0x9bc482436986d2 0x2a740054465a0ea 0x119a235c1a3011e) (w 0x11ac04782b50382 0xc72047c0910346 0xc763bc8a4d1092 0x31c440885fb0019))) (q (q (w 0xa6c255806d1b86 0x11ee68a878288cf 0x1140c182b308a9 0xa240ef8a9288ab) (w 0x98410342899066 0x1be404641df83be 0x17c4140408d862a 0x1f0c4f88b0e84c3)) (q (w 0x155c63888170bf6 0x1e27980068923 0x173440f842d1301 0xd5483c442d8bfa) (w 0x85c843804e892f 0x99c32c8a568937 0x2284003847084cf 0x145428c8b28894f)))))))) (q (q (q (q (q (q (q (w 0xc7c21d44b18d2e 0x211c3bc8a4d0412 0x5c218fc63b109e 0x157c09744bb8a3a) (w 0x131e39b83c0825f 0x133e0c180cf07b9 0xe2e26a8de30715 0x135e02b88d71e21)) (q (w 0x1f048038bad0c6d 0x1d444fb8795078a 0xf161ab811f0e96 0xf821c5c52d0715) (w 0x61c1d682a7020a 0x2e2227fc6f3136e 0x7bc0f8800b048a 0x7242af84bd0e42))) (q (q (w 0x834094424587da 0x61c1f68245097a 0x3bc0f8821e841b 0x7241f6820d097a) (w 0x28ec2498f6681df 0x29605580a4841b 0x87e47a8313094d 0x193c30b84db04b9)) (q (w 0xac42f18b470b3a 0x3ce28e80f2848b 0x11422a82a7019d 0x1c3407988b5008b) (w 0x1426159800a8a03 0x1a0c186866f1cad 0x113c2ff8a748a3f 0x256a227c63d0c76)))) (q (q (q (w 0x2c44271815b06fe 0xf8a0adc135099a 0x2bc5c4437f8582 0x2c0b18f8f013a) (w 0x2af40bd851f019e 0x3ec1d6818701d6 0x148e1e18b4487c7 0x133c005824902c5)) (q (w 0x5ec55e851f019e 0x92607d83ad030e 0x202c35b845b11f9 0x194a267c85d0f26) (w 0x373c202846d1ffa 0x3ec28889ff0fe2 0x24f228fc6830dca 0xa9c08244ff89fe))) (q (q (w 0x2e6a1f2c3e107ca 0x188c0bd81730a1e 0x157c08286c304fe 0x126424a817a84ff) (w 0xf9413f83dd1b06 0x1b14008820d01de 0x3be0c3855f07da 0x29cc114808b1f4d)) (q (w 0x202c3ce805f12fa 0x8a65598817101a 0x220213fc07f1471 0x41412d827f0452) (w 0x152c499890307ba 0x46427f893f127a 0x129c0038913030e 0x18f42e887828453))))) (q (q (q (q (w 0x17c42486050e4a 0xc9440688111faa 0xacc440800b1566 0x240c14182bf054e) (w 0x4a213fc4ab1266 0x3fe03f8a0101fe 0x17c4be86051189 0x2acc406880b1aca)) (q (w 0x4411a80ff1102 0x22d413f82290726 0x45c25589331206 0x3bc49181870232) (w 0x24dc49f8e4d125a 0x152c49e891309fe 0x4a2114c007094e 0x3ec58882bf8da6))) (q (q (w 0x8a41c1852d064b 0xc4c49e84a7030e 0x129c4c288f5127a 0x152c280893e8453) (w 0x2672189c9370d5e 0x1266255854d14e2 0x4a4369807f02b5 0x144c28e88b501f6)) (q (w 0x24b20adc4a7030e 0x244c49b815b0932 0x4fc0bb44ff800e 0x645cd8b890a7e) (w 0x1f942cb8e9d03e2 0x102c206855f07da 0x174c26284e91246 0x1a5432d85cb0b9a)))) (q (q (q (w 0x25944b086b90d7a 0x437c2a6880d1016 0xc4c1d684ff0d06 0x24cc48189370956) (w 0x2614114815b030e 0x1c48988f5094e 0xb942dc888082ef 0x1e74409854d095a)) (q (w 0x1a5c35c886910ce 0x5dc1608c83127e 0x8a40ad8187059a 0x5de47a84a7130a) (w 0x203c408831d1245 0x8a655980b9102e 0x17bc00581410fe1 0x199c33686cd1916))) (q (q (w 0x12f420a855f0b36 0xdec0828c3f0856 0x24f45008a391fda 0x1c9a0a0c187041a) (w 0x1a9436482650b96 0xa0c0af83cd07b2 0x24f40c3854b0282 0x24fc726892d0956)) (q (w 0x3c1a0a0c9371226 0x3f1c33385f1082a 0x21820afc1b10d9e 0x3144be86c9090e) (w 0x1234055880b04ae 0x57c2898c3f151a 0xf0c1e48a0106f6 0xe4c1d483cb0022)))))) (q (q (q (q (q (w 0x152c11488810282 0x129c47a818702ee 0x24fc726892d127a 0x50649b80071226) (w 0x1f1c2e58fe514b9 0xd420387170436 0x17c4051415f8032 0x424c2f040a38bde)) (q (w 0x297411a87d708c2 0x373c1fc895b16a6 0x248c0af80a31a62 0x240c440806d0172) (w 0x5dc2248119022e 0x3ec0ae812b02c6 0xe0c2538913030e 0x24f4003852d11ea))) (q (q (w 0x95e51c825e8453 0x1de484989730411 0x2a3440b880d0f52 0x2204114806d053a) (w 0x46408b89331206 0x3ec0ae812b02ee 0xe0c2538913030e 0x24f4003852d11ea)) (q (w 0x97c1d48a388257 0x14b407d812b0176 0x23d40c3854b0282 0x24dc003893d094e) (w 0x1e40bc412b927e 0x49c095414180e6 0x37b46eb412b894e 0x24b20bcc6f31a66)))) (q (q (q (w 0x134c7d08c3f047a 0x2e406d8881105e 0xeb445a81791246 0x24cc49b812b19a6) (w 0x129c47a818702ee 0x4ae0038913127a 0x2f2449682451245 0x205c405879d1d36)) (q (w 0x8f60038913127a 0xb140748a390209 0x104c0f18266820b 0x12cc7a94265859a) (w 0xb14082801108a2 0x2dac440812704cf 0x152c2538187047a 0x97211ec007127a))) (q (q (w 0x130c6f18c3f1a3e 0x4ac822823d09aa 0x4ae49e88f502ee 0x254c5e3909310dd) (w 0x10fc69089df0eb6 0x259428c86b8847b 0x437c540880d03fa 0x320fec4ab0d2e)) (q (w 0x24b42fd86830abe 0x2dac24c8c711022 0xa7403684ab0a3a 0x3a6c3ea8f70863b) (w 0x188471243c38826 0x34ec0b483d1019e 0x378c20184771b9e 0x3ec1d6800707c6))))) (q (q (q (q (w 0x20421e4c55f094e 0x27fc546861f001a 0x1a0c2af83c90a26 0xc7445a83c3125a) (w 0x2d4036829d0112 0x248c255854b0d5e 0x1c4898937100a 0x1ca43d984e8863b)) (q (w 0x1af4071865b0ba6 0x259441d89610d72 0x1474546880d1016 0xc3a1e1c4ab21be) (w 0x27fc4688099024e 0xf0c45a80fb0eba 0x240c18e888109a6 0x61c08c81171266))) (q (q (w 0x244c25383ad126e 0x24dc0fe893f000e 0x23d40bb89331206 0x3a6c687431d8256) (w 0xf36256806d0826 0x199441f886f0c19 0x1034273819d0f5a 0x1adc045832c833b)) (q (w 0x25944be8a190ec6 0x1f7c3eb87d50f3a 0x1a5c166819d0872 0x1f6c635823c87a3) (w 0x28cc3cc8291050e 0x113403683d11792 0xa1e1e684ad21be 0x6bc1d083a50cc5)))) (q (q (q (w 0x1f943348e9d14ae 0x24cc48184790c2a 0x1c489862d059a 0xcca148c92d0d2e) (w 0xa1a199c4071fe2 0x18b449989030a32 0x298c0038913127e 0xe9649f8697095a)) (q (w 0x20fc3c9897d0c19 0x10340ce87ad1792 0x4e44df419d859a 0x9445c487ff014e) (w 0x152c10682910666 0x1a5c0ce84a701f6 0x24fc48189330c5a 0x16742af80071226))) (q (q (w 0x148c0084251925a 0x1adc2ed80408523 0x28643ed88690116 0x1e4c3cc879d12fa) (w 0x67412889231792 0x244c31689331206 0x10649f8697000e 0x9946d9839f099d)) (q (w 0x67634b82cd1d36 0x3ec19782910081 0x145428c851d116a 0xe9444081870a26) (w 0x129c316893f033a 0x25ca128c0071226 0x1e744be8a730116 0x1ae4434885d0f52))))))) (q (q (q (q (q (q (w 0x24fc34b82510667 0x46408b89331206 0x147a128c0071226 0xeb426186fd2106) (w 0x61c60a80cf0c36 0x2204093818c874b 0x1fc41d2892d079a 0x22d407d851105c6)) (q (w 0x130c48985130a3a 0x1a5450e8bc8874b 0x1c8418eb91246 0x1ca480c43d18dfa) (w 0x1ae463a854d0d32 0x21743b7880b1aa2 0x104c0f18e9b0b4a 0xeb41d283d1125a))) (q (q (w 0x45c499890304a2 0x1c48984a70232 0x4ac47a8177063a 0x29cc04583d48257) (w 0x25f43ba88e284a3 0x38c17487930f32 0x1f9474e8067035e 0x119218ec51b0a2e)) (q (w 0xe0c07d82291622 0x23d40c3893d0256 0x29ca114c513094e 0x3c545ad87930402) (w 0x388c75b42018902 0x19c0d780e30526 0x1eb434f8e9d0f06 0x145c100831d0fca)))) (q (q (q (w 0x240c11488b50a36 0x112400389131266 0x25f4128420182ee 0x2a3440b880b0f3a) (w 0x5dc49984490402 0x8060038913022e 0x248c1b880b917bd 0xeb40bc89b707c2)) (q (w 0x61c100893f134a 0x4ac0bb88f5094e 0x3542100c93d126e 0x1de43ce82050192) (w 0x104c0f184390fbe 0x188431942298232 0x211c0678779149a 0x34ec31e8169109e))) (q (q (w 0x22414e84770b96 0x138c26681411102 0x157c1248de30806 0x15c114892d0d06) (w 0x147445a80fb0252 0x12ac2a5811b0a26 0x248c25381870d5e 0x1c4898937100a)) (q (w 0x24cc48183c2819f 0x1c4898119022e 0x1e540648dcc8283 0x46c0a08a8d101a) (w 0x244c2538119126e 0x7f449f80cf000e 0x5dc47a89331206 0x33e10089370256))))) (q (q (q (q (w 0xa1c440832f0081 0x18b40ce89331206 0x22d428985190a2a 0x24fc1bb893d0a3a) (w 0x129c0038913030e 0x77423c823c8083 0xca452b82351f1e 0x3ec02083930022)) (q (w 0x145428c851d116a 0xb3449989030a26 0x61c1bb893d0d2e 0x1a5c199893f094e) (w 0x45c4998903127e 0x61c1bb893d0232 0x1060038913094e 0x66444083cd1259))) (q (q (w 0x10464182c50283 0x33c0038913094e 0x106095817711ea 0x202a067c6b30961) (w 0x145c2aa87ad0902 0x4ae2558ffb0a36 0x240c07b815f1101 0x2aaa0afc9230a26)) (q (w 0x1b414e8d31115a 0x22020b4c8810146 0x58c07b815f0172 0x1041a284a701f6) (w 0x2bc50640f78a26 0x1ffc093820d14ae 0x1a546e783cb064e 0x5a469886cf047e)))) (q (q (q (w 0x220405c89230146 0x3ec0b18b15059a 0x46449e80f71712 0x4ac45a8b11022e) (w 0x240c49989370892 0x152c4c28513030e 0x129c47a8041068a 0x2be49f80071226)) (q (w 0x2ec148807304ad 0x2c4407b8b89015e 0x144c09588b501f6 0x1041a289331206) (w 0x24dc224854b030e 0x46408b8985127e 0x1c48984a711ea 0xc0c24140af927a))) (q (q (w 0x2b4c1028acd07fa 0x1e0c1ea872500ce 0x212404587030f0a 0x20443bc897d149a) (w 0x2a3440b880b101e 0x46408b84490956 0x33c30190be82bf 0x2bc1a783610d66)) (q (w 0x240c49b84ab02be 0x244c49f80411266 0x2be2538985000e 0x16fc12e80111fc5) (w 0xaec132892c819f 0x3a42598a0f0726 0x24fc003891304ce 0x248a074c4a7030e)))))) (q (q (q (q (q (w 0x24b440b824501b6 0x3a444083cd16d6 0x87445a80cf187e 0x1041a28933208a) (w 0x244c2a58985030e 0x2bc25388f5000e 0x1fc404f83aa819f 0x348423c85491f1e)) (q (w 0x24fc49989030726 0x9c21a409f82c6 0x6bc173840d093e 0x1e7452689df00ce) (w 0x21dc43881dd0fea 0x27c4a98a57022e 0x240c28985150a32 0xd3c34b82cd1266))) (q (q (w 0x22d407d8b1506c2 0x152c1a284a706c6 0x27e0038913127e 0x183206dc85b19e5) (w 0x12b41e6854d133e 0x1cc81f800a81d3 0x3a44408291012e 0x210439280191712)) (q (w 0x24cc48187850f06 0x244c07d81870a96 0x1e8c6b74177927e 0x441d5419988fa) (w 0x5dc23c85491f1e 0x2c440b1815d026e 0x61c07d8b150a96 0x24cc3c187250032)))) (q (q (q (w 0x440b941379206 0x324404b80ab02ae 0x11e40748881058a 0x1e14420813713fe) (w 0x27c08b81190332 0xd8c1a78361116a 0x18b4067893d0d2e 0x24cc4c28187015e)) (q (w 0x1041a288f5094e 0x2be0038913127e 0x146c28b83a11249 0x12ac1a6835f0256) (w 0x4ae19284a6819f 0x144c06788b5031e 0x23d425389331206 0x24dc0578041068a))) (q (q (w 0x4de49f80071226 0x17c36d8e9d1d15 0x3fc1ee88810726 0x24cc48188b504fe) (w 0x22c08c8117068a 0x3bc3818923030e 0x2bc405897d101a 0x152c47a8e4d125a)) (q (w 0x212402084ab094e 0x24dc09b8a8d1022 0x17e0038913127e 0x61c02f852d0255) (w 0x1041a288f5094e 0xc4c49e405f815e 0x17e05788f500be 0x2c54370815b0a99))))) (q (q (q (q (w 0x204c1b188b501f6 0xf741c9895310ea 0x23d416084a7030e 0x24f40578041068a) (w 0x17e49f805f043e 0x199c1938def0b35 0x28c0b48d31047e 0xa7405c89230abe)) (q (w 0x2204041804d0096 0x464232812901ee 0x3ec5888163022e 0x240c28980cf116a) (w 0x2bc02083451266 0x112425388f5030e 0x244c726892d00be 0x57c49e893f000e))) (q (q (w 0x244c02089331206 0x20e02f893f000e 0x24dc041809f02bd 0x61c02089331206) (w 0x1c489893f00be 0x3a2041c4a711ea 0x70c4408f8f08f2 0x18b458882e308ca)) (q (w 0x61c1bb893d0d2e 0x25c0e140cf81f6 0x3a444082c51922 0x210406789ff08f2) (w 0x27c0cc88b50f0a 0x1a5c1b1834f06c2 0x20c3168377127a 0x23d42538933030e)))) (q (q (q (w 0x244c49f8041068a 0x17e02f80af000e 0x61c1d6817904a9 0x26945ab819f094e) (w 0x24f402083450da2 0x3024261805f11ea 0xd1447a893d134a 0x20e02f86d10082)) (q (w 0x2dc416c86d30d19 0xa9c15980870016 0x17c1a283ad07ba 0x20c1b188b5031e) (w 0x129c4c288f50082 0x2be28983e2813f 0x22405c83c91245 0x2bc6f180bd1102))) (q (q (w 0xd142a580070a26 0x22d40c786af00be 0x24dc020808306c6 0x22625388f5013e) (w 0x24b474d88430e7d 0xd841a789030112 0x1c48980410106 0x22649b809f0956)) (q (w 0x82410381dd07a9 0x2f2057c06d053a 0x134c3ae80bd93fe 0x205c3bc80af1102) (w 0xeb408b8089151a 0xd3c02f83451266 0x20c1b188b5031e 0x27c00389130082))))))))) (q (q (q (q (q (q (q (q (w 0x22625388f5126e 0x96c1fc8a5b0591 0x146435989df14ba 0x220449b89331206) (w 0x2af40d440cf8abe 0x33a074c18f075a 0x45c05740cf8a2a 0x31aa057c8170ef2)) (q (w 0x1acc067863d0fb2 0x248c49680af151a 0x220403680b9079a 0x63c1b0834f1266) (w 0x1040418363116a 0x1c48984a711ea 0xa0c49b809f0956 0x378c2a380bc813f))) (q (q (w 0xeb41ee809f01d2 0x22d40c7805f068a 0x23d4020808306c6 0x502044c089094e) (w 0x2241bf8c15187a 0x20c1b188b5031e 0x129c003891300be 0x106020834511ea)) (q (w 0x2e2202fc9b1092d 0x121c2448ead01d6 0xaa40f780c511c2 0x2a40c2807f011e) (w 0x15c4668408384be 0x26fc33686771c06 0x4d40698a0f09c6 0x119409485fb099a)))) (q (q (q (w 0x20c14d81fb1422 0x14b407d825f0152 0x22040c2805f116a 0x39342558f55125a) (w 0x24f449f839b094e 0x1c4c49b80071226 0x20e2a58041076a 0x1294071869d1be5)) (q (w 0x17c02d8be71946 0x45c1cd8355092e 0x2a145b5405b8232 0xb847bc843480bf) (w 0x104c71987930faa 0x26a453f40898736 0x8843ef408f859a 0x12f4205808f0866))) (q (q (w 0x8640d38089125a 0xfe4204856307d6 0x24424e84cb09c6 0x2cf446b83b304ea) (w 0x95c116825b0346 0xb0c12f80b300fe 0xb3408d805f1102 0x46408b80830736)) (q (w 0x5fc49e80fb0a5a 0x240c499805b116a 0xed400389130a96 0x17e253893f0082) (w 0xefc53f828b1d29 0x202c3e187a91c66 0x235c4408b6b102e 0xd1c5888b150da6))))) (q (q (q (q (w 0xe6c02f834506a6 0x3ec29681190106 0x16c45a817f127a 0x1c48989031266) (w 0x17e253893f0082 0x283c11381d11405 0x4a4296825f04de 0x2daa044c17f01f6)) (q (w 0x24b404488811a82 0x22d402f8e3b03f6 0x129c499890300b6 0x1041cd8913076a) (w 0x20c003893d127e 0x17c1ab862e80bf 0x129c08d82cd0736 0x1c489893f0082))) (q (q (w 0x20e296804280bf 0x2265b589af164d 0x2822047c0791f69 0x34bc00587f1066e) (w 0xa840d888090cd6 0x347c26a86a1192a 0x101425c409f8de2 0x24c0e0848d007a)) (q (w 0x31a057c2b50982 0x145c0a8409b8136 0x1d941748e2b0266 0x1dfc0718a590046) (w 0xe641ca82970e4a 0xf0408b81190eb2 0x1e743b08ae70776 0x155440b880d0f86)))) (q (q (q (w 0x8e16683550956 0x30fc54383931a5d 0x13546f1809f0a26 0x1aac5a4409f8de2) (w 0x46418182370f3a 0x39547818817022e 0x24f428e8ccf150e 0x240c0118937013e)) (q (w 0xb341aa805f1266 0x2ce00389130082 0x45c1cc81af0acd 0x2a1c781869b102e) (w 0x24f428e8da9199e 0x2cc4538937013e 0x1c489805f1266 0x26b204fc04106aa))) (q (q (w 0x11aa059c51d08c6 0x14b401c80fb128e 0x28a05cc07f02fe 0x58c76287250032) (w 0xd141a989491d82 0x240c44083cf1eaa 0x24dc020817f1266 0x14b44898119022e)) (q (w 0x1c07d805f0d42 0x28e253809f116a 0xe46f1809908d5 0x3ec051807f0172) (w 0x5fc02f854b0a5a 0xe6253809f116a 0x59c53983af15cd 0x46401c893d06ae)))))) (q (q (q (q (q (w 0x205c3e1879d022e 0x244c49989030aaa 0x10449b84ab000e 0x27c04188b48073) (w 0xe2041c0410072 0x24f41ab8937114e 0xf0201cc0410106 0x20e1ab8d7f1f26)) (q (w 0x28e0b381f514e5 0x1b842aa88170f3a 0x17c253811b0a22 0xd5c01c809f116a) (w 0x2e602080071226 0x37d43dd89f70145 0x402c23240a386ae 0x11e43f889ff0132))) (q (q (w 0x1e5204cc0fb02fe 0x3c0c40681190192 0x2643d685191cea 0x28c044859f1102) (w 0x46c49989030a22 0x2e40fd8357094e 0x22d401c838b127a 0x1c02f8913013e)) (q (w 0x129a01cc041076a 0x1da01cc0390422 0xacc2fb40418826 0x1e5a02fc04f0aee) (w 0x4542a7407789fa 0x22c472688b68133 0x4543cb409f9166 0x2e608a889e8147)))) (q (q (q (w 0x244448b80f3115d 0x33e24289188193 0x113449884991275 0x32404f83630a3a) (w 0x27e01c801b000e 0x24e2064c0c91229 0xe400d809f20be 0x250204fc0070192)) (q (w 0xc72680d3822a 0xc05c8039000e 0xc69b8039000e 0xa071c039000e) (w 0x3a601c80070146 0xf9406f83810021 0x38c07440eb862a 0x32404f8d3681c7))) (q (q (w 0x33a04fc00701c6 0x246c48f89070036 0x27e01c8007013e 0x27c064c4fb0071) (w 0x28147288e16813f 0x155440583ad12c2 0x33e25586a10132 0x226c4468e9b0045)) (q (w 0x34c2aa81151016 0x2e406784ab1a3a 0x27c00380390006 0xc08a88828047) (w 0x3240118039000e 0xe400380030146 0x12ac0908dc08047 0x24443449071122a))))) (q (q (q (q (w 0x147424c409f800e 0x239408a88a306c6 0x27c01c84fb0036 0x4546f440b98046) (w 0x8c04f80b90193 0x1c13e40238072 0x27c27d8882813f 0x1da011c0390046)) (q (w 0x2292011c023000e 0x13ec44d407789f6 0x8c27b8038813f 0xe00189148047) (w 0xa05cc1152021 0x26601c80070132 0x1c067c1150005 0x334c03b40d38072))) (q (q (w 0x34c3cb90b91c9a 0xe400180230132 0xe400180b9000e 0xe400180c9000e) (w 0x2c743924099800e 0x1f0c3a98f57021e 0x12ac0898555102e 0xeec1c98f3e8193)) (q (w 0x172c2aa88170f86 0x1bbc4cc8987068a 0x12ac0648df11262 0x14e400d892911fe) (w 0x6c48c892f0a5a 0xc0c7aa80708193 0x202c4078e3f149a 0x32425585550956)))) (q (q (q (w 0x1e5c01c80230006 0x32604c800701a6 0xe2071c54f0071 0x394458740e980ee) (w 0x210c1c98961140a 0xd142e5863d1ea2 0x19f43778999130e 0x38c72684ab01d2)) (q (w 0xe400180230a5a 0x34c3cb80c90536 0x34c85c8099000e 0x34c6f440998072) (w 0xe427b80390132 0x32634b8be28133 0x245c022c6f90089 0x4c04c80231c96))) (q (q (w 0xe400d890b11d2 0x4540038907000e 0x1554012881681a7 0x23ec486890b0956) (w 0x34c04c80390036 0x1282012c115000e 0x13f2069d023139e 0x2442012c025000e)) (q (w 0x3a600380e3822a 0x344c1f44025804a 0x255c3e5810b1b4a 0x105c406873b156a) (w 0x294c2aa80e101b2 0x243447d8fa9149e 0x242c255806f0512 0x26400380390036))))))) (q (q (q (q (q (q (w 0x1c27e8025022a 0x146425289aa804b 0x9601280e881df 0x22944da80451119) (w 0x11600d88991c9a 0x3a616682530fbd 0x210c74781bb14e5 0x1da446085ff0f26)) (q (w 0x843e387cb0f0e 0x3a456a84392062 0x104c44d888f028a 0x126428c84ab21be) (w 0x6c02283571132 0x26400387970ee6 0x9401c84fb0046 0x3a61ff8e108043))) (q (q (w 0x156c2e68f2101a6 0x104c44d888f0042 0x126428c84ab21be 0x6c44c804506ae) (w 0x26400387970ee6 0x9401c84fb0046 0x15c0aa830e8043 0x134c5668c1f13fe)) (q (w 0xf343ea88790176 0xeb40c184131d36 0x223437c8e4d114a 0x6c44c8e4d114a) (w 0x210c4608786808b 0x12ac818844f0f8e 0x3ebc2fa40bb8826 0x38fc42682cf03ca)))) (q (q (q (w 0x1f54553879d140a 0x126428c80bb0fbe 0xd5c255888f21be 0x11444d8d190536) (w 0xe400d84fb1132 0x2643b98023028a 0x8400380250f2e 0x13dc01c80251bd2)) (q (w 0x19f404640218072 0x961a188ae8047 0x13dc48382cd0822 0x1fcc47489170026) (w 0x8400380030c5a 0x3d2446b40138072 0x4a022c07b0122 0x1c01c80030196))) (q (q (w 0x1ed446b8340811b 0x3da402b905310fa 0x1eec434903d078a 0xe4c1ca83990ea2) (w 0x4343cd89f70f3a 0x23ec31681671516 0x44401086f5121a 0xe40018357059a)) (q (w 0x24840414091800e 0x604428409980d6 0x127c00a809910fa 0x14540f5843f08f2) (w 0x144406a890d0a32 0x1c94001811b20e2 0x24439d80d901c2 0x1a0427b89070222))))) (q (q (q (q (w 0x23448b801b1216 0x23ec00980390042 0x26bc6e14099800e 0x151c5d040838106) (w 0xfcc00a86190966 0x235c0c0807510a2 0x1c9404c808310fa 0x41c407080d90a22)) (q (w 0x241c088809101aa 0x23448b868109ee 0x23ec08d80210026 0x1c001801b121a) (w 0x12fc48440838072 0x243408d83f10636 0x4c1da80830006 0x8401c808d122e))) (q (q (w 0x89c24d4013800e 0x4e08a80128107 0xd0a046c18901d5 0x1145c44091862a) (w 0x2660988bd0808b 0x14c415c86190a41 0x3cea05dc4d50cfa 0x193a065c0150ffe)) (q (w 0xaf42f380970c56 0x4c2a74097844e 0x356467b40d98072 0xe4384901081c3) (w 0x38ca075c0130042 0x21e45b5880b13f6 0x220c22690b9011a 0x3ac27d888d0122)))) (q (q (q (w 0x36401c802100ee 0x23600380130ee6 0xb34172902914e5 0x1c942e5908e8123) (w 0x2441a28edf10da 0xaac04c88970ab6 0x226c447852d0466 0x841eb84fb1106)) (q (w 0x24204cc0130072 0x206c04c88a306ae 0x38cc08b81190f26 0xb341cd8c3100b6) (w 0x223c27d889b114a 0x1dcc04680d90072 0x42e202dc0070026 0x8401c87010026))) (q (q (w 0x4643c980908133 0xd5c1cd8e33022e 0x4c3b984130166 0x26401c8077000e) (w 0x4c06c808d00b6 0xe7c1d08c2480b7 0x3d8460e8e1f0486 0x843169039079a)) (q (w 0x1dcc01c854f013e 0x412046c0070026 0x178c16e8657162e 0x16a4384801b01c2) (w 0x413a04cc189058a 0x42e4068819d05ba 0x3a6c43c87d50132 0x23484e85a9079a)))))) (q (q (q (q (q (w 0x18b400d888d0e12 0x104c2a5888f0042 0x1dcc01c80770a9e 0xe427d80070026) (w 0x38ec44c408d80b6 0x16c01c801b0133 0x1c0098773011a 0xe403b803909f6)) (q (w 0x26d4257405b8026 0x2ec4428770811b 0xe401086f509aa 0x1eec18183ba81a3) (w 0x2443c989f71c7e 0x2cc1ab81170232 0x104c04680d11146 0x13ec00387730a9e))) (q (q (w 0x16c00980390042 0x42740d385ac811b 0x30f41a2903914e6 0xf3474d88790f26) (w 0x130c1d6903d002a 0x153c33e80210dea 0x223400387730072 0x12b44d540918026)) (q (w 0x220c52a88790a3a 0x34620982df0312 0xe402d84fb0121 0x12fc44b4091811a) (w 0x8401c83b70636 0xed400380130ee6 0x24401c805b09f6 0x4c38d80d9011a)))) (q (q (q (w 0x34743fb40078072 0xe04008838e8027 0x107a010c0df06e2 0xa9c28440398a86) (w 0x2360eb8b8880b7 0x1eb2048c7f3122d 0x36680e8bf72102 0x9aa06fc5431fd1)) (q (w 0x13243ff906702a6 0x3ce0538b8881d7 0x33a407bc51915dd 0x369a07dc78513be) (w 0x234400a410580fe 0x1ab46a3410b962a 0x1c0e383eb0622 0x5347d18278821f))) (q (q (w 0x44e3788cab1ae2 0x48600383891a61 0x17ec1f681ef12e9 0x39341cd8d65125a) (w 0x84c10a412b8956 0x1b0c3ab82730aee 0xa046f18bbb0dda 0x5341c38311038e)) (q (w 0x534095893f000e 0x13ec49b8211000e 0x184435689cd1fde 0xc4408782fb05fe) (w 0x43e0038101038e 0x199c30b893518d9 0xe240db817f01e2 0x3c600381210a5a))))) (q (q (q (q (w 0x205c42d87c31d75 0x154423c83590692 0x144c13c8a870142 0x19a432d8a428143) (w 0x3e545f386170f72 0xe6c1a2814d20f2 0xd247cf412b800e 0x2c28d851706b2)) (q (w 0x1a945238be70fe2 0x4ac36686950d46 0x100c07888b50142 0x157c4f28a03168e) (w 0x46c447892d0b3a 0x149c1cd85e30c5a 0x13ec003810f1c76 0x24b419a89f281e3))) (q (q (w 0x24dc14d84ab1c9a 0x13ec07886d1021e 0x13ec089893e81e3 0x251a089c00701e2) (w 0xe2446881631bc6 0x1c0c281010a5a 0x40940de83308257 0x205c3e18779077e)) (q (w 0x22d402185130aae 0x19c03688810256 0xa6c49985630082 0x44c49b810f0956) (w 0x4ae00380f1127e 0x187c40b8d7503d1 0x14a413c85571bc6 0x4ac49680430a26)))) (q (q (q (w 0x24dc49f829b0956 0x3c42a5810f0092 0x13ec00386890226 0x3c627c83d28087) (w 0x13ec47a40438086 0x12483984f50086 0x1c3e64043800e 0x11fc3ff800b021f)) (q (w 0x157c4f28e7b0cc2 0x2e22089c0070d0e 0x357c02f896f16f2 0x4bc0e4846908da) (w 0x71c343855f07da 0x197202fc007060e 0x138417e412b8e0e 0x250c35f8d168263))) (q (q (w 0x4c4366413385ae 0x1c0994131800e 0x7c45bc81228267 0x1d4461412387da) (w 0x4d600382ab03da 0x3aa09bc0070c71 0x24044ed82fd0cda 0x1c4a1819b0a5a)) (q (w 0x101c0a9808c81d7 0x3040cb408d8992 0x4ae003812a8183 0x422c17b80b71795) (w 0x24f205bc007038e 0x4074830414189e6 0x3744be8813140e 0xeec11287b90f82)))))))) (q (q (q (q (w 0x48409888b5068a 0x24b4337867712a2 0xfac089833d1a8e 0x23d449b839b0bc6) (w 0x1c68e81c71266 0x13cc49b8447127e 0x17f40ac4131800e 0x1b443168687125a)) (q (w 0x68409841518736 0x5046aa84f311ea 0x11a4099808c82a7 0x54c2af83ed025e) (w 0x23d40e384c902a2 0x13cc0a08d550262 0x71c0754151800e 0x98446540eb800e))) (q (q (w 0x192c22f41539776 0x15c448288bd04e6 0x316c8338f390dda 0x17c4360800b0502) (w 0x1a1427981c70992 0x279a0aac0070d42 0x54c0aa857b09b6 0x19dc16a8fef0366)) (q (w 0x1a14316854b05fa 0x13cc09881c71286 0x9cc0604153800e 0x13466688db0c4e) (w 0x2e1c14084eb1cbe 0x86c645845f0bde 0x151426f84dd083e 0x3ac0a98109120a)))) (w 0x71c26480431286 0x1a84342862d0a96 0x35540988151127e 0x3ae00384f30282))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,136903559970902),(3,53),(4,631422266265784424690617557044),(5,12483674284),(6,8620633219990898017962821345943560),(7,77077913362518658985132072),(8,12953575596),(9,15827783850131556868116),(10,14631420108),(11,63475837256996001871011892),(13,2040039),(14,77077876478042664127168687),(15,115759333264102050753077272),(16,1153060605781278865),(17,1148554809546645544),(18,75264524565530629607440412),(21,4828476134962264234462901205556925385846882309),(22,72845455315073572302602373),(23,631425893670459576589214711860),(27,108313439338637),(28,1108003719927685255),(29,34155954870277359087591444),(32,3800421136335435538440),(33,15369183356),(34,596735461761282129832096874536),(35,1153061709118365889),(36,12953264180),(39,8560118009300698333224),(40,1148536115432759428),(41,74357719601440902302081201),(44,38387564200849225810255880),(45,106115355779112),(46,84121834545192),(47,76171182113334441025216552),(48,1477242804748034053),(49,4169401053807041126425),(50,1148557009845362903),(52,8228180198765087563912),(56,99135717629535927224434704),(58,79723788034088),(59,139654687866904),(61,79723788017704),(62,84121834528808),(63,84122371432488),(65,70126183868681498597294120),(66,16644759648),(67,140204578291884),(68,436884902009708561),(69,25636626491),(70,1040457422433984658),(71,1116976830026489993),(72,963839597006733376),(75,42540448193913860576834142863864602769),(76,69518843010044571043569688),(77,62871706577759590912499848),(79,16710983704),(80,42041318093690995164755066004061888541),(81,15033172055),(82,515045625780875495203341926532),(87,4868332954305946075159262550597672),(88,508960088569225241),(89,4612122915424696803357),(91,42041480583249155458384495377862230056),(92,136902083272768),(93,9445881522749202899166),(94,7600981899656576573585),(95,1873559574641500228),(96,37222603098597377750958084809827647624),(97,103915527053364),(100,4686036006804967399504),(101,9187564042126802763982),(102,106115557081140),(103,136903559970841),(104,2854823449684989307136154416370653068137930776),(105,4169450606049742217295),(108,14943448025054197596189),(109,21103969164386584973547737618183471148),(111,968387732090126481),(112,77380587629366378151846072),(113,131955757547545),(114,869295894159401012),(116,262473817026251676986630512706),(117,569521637007412610159826706472),(118,1130506872912248884),(119,563003284903215112),(120,1253472),(121,80274080784516),(122,10000425012),(123,123315045764145496264917058),(124,6789185535630768283700),(125,517249969098023313576881591726301948264492),(126,5192928283521803565767378060378284),(127,41210936202290023142446977964160720936),(128,10268876852),(129,66497856856305024539598900),(130,828746454008995880),(131,348491518001475305788168711197196873900112),(132,10000310324),(133,7600905323069748445329),(135,1108009767845683387),(137,1085494519158988840),(142,732890728837639915922471985173),(144,139105000063133),(145,609136323244116540526045487144),(149,1139543209829236776),(150,105563317526592),(151,1062976521021718568),(152,626466878814540061021932159001),(153,626472017561105867153626923155),(154,8892362064059671044136),(155,1139543212379906263),(160,16913195132),(163,74961886890405145694969936),(164,11806335077677747380245),(165,8449410521610939695156),(166,139100905914420),(167,10478448742390829391884),(168,69218936137650171124916264),(172,9372063014100818206782),(178,4219177004745136744132275436822568),(182,572025878662881309),(183,66498594793639009963974801),(184,74958013011088825471696956),(197,1148541614467588280),(198,72845344589571485041041544),(200,337596666116507387925784946367904568639513),(201,9408947495606255362220),(202,828760199649271860),(210,9445872513348574822452),(213,4611978777144930140165),(218,9408924942419383951412),(220,10773132750418941878276),(223,95118829191208),(226,90718635196456),(227,125905154768936),(228,127008962027560),(229,95118829854772),(230,125905692565556),(231,125905155432500),(233,109411407282228),(234,1026915284114505769),(235,1040453574143393927),(236,846777896961212453),(239,945894399795930544750801002504),(240,9408979020803647176756),(243,9150670555079096615127),(246,96218475716648),(247,127005338427432),(248,127004801294376),(251,126455515504681),(252,574473697957081919180745261096),(261,633902378359595187678180262087),(263,4686022496006420693039),(264,16644251744),(266,6789194543930004275240),(267,8560118009300832780328),(273,77078356138423475256852532),(274,2576128492270977033099029749374996),(277,1148513574035103796),(279,15385147569556372815908),(280,8892362054164602585128),(288,1657386790648389669),(294,136354408931537),(305,136901613223976),(308,999885439275049102),(310,9445872513898734010420),(312,631425893670518148126872502461),(316,16980353230),(317,9150670547930928742545),(320,17114325164),(324,4169428075403597389832),(327,122112945239820544485171238),(337,277330607474187983474303238160),(339,106114751782952),(342,631425893449107674697244876988),(343,9335137974922450968628),(344,1139543212245393585),(347,72846340749789057327202344),(351,6789122479188067106856),(352,132504104607784),(353,132503030603816),(355,132503634845841),(360,1319612969298419756),(362,12550823988),(363,12013690932),(365,631422265490741918531276832820),(373,936832844864520327),(374,101716839407668),(375,9445881522747860508865),(376,103916265316404),(377,103916265185332),(378,103914923008052),(379,846777896962129972),(380,846777896961998900),(381,828760198978109492),(382,846774597487591476),(383,846777896022474804),(384,584376917884796147473044504628),(387,106115287646248),(388,1153061708514386092),(389,136902151184436),(390,1148555359436914863),(392,101715093651496),(395,14362132566),(396,252565762797351157964002607108),(399,6571780519281169461847835686543368),(400,572024229798355023),(401,1116998273120534569),(405,1720444884831576111),(406,33853944789819433645621292),(412,4169401060401426366472),(413,623994323761687709795039846486),(415,9408961006403191046196),(435,1153027619828146228),(436,9150670546280587174014),(437,1603350193599430733),(438,106115557187636),(439,9408947487359112798260),(441,842263300809064500),(442,106115556941876),(444,106115557072948),(445,95668719894569),(446,631425893449098647704700092468),(450,103915459944500),(451,139100905906228),(452,139100905775156),(454,572024229798387759),(459,16644841496),(462,14093884498193162969135),(465,9445602263833278414911),(467,1153061708514320556),(478,3579028674008131797040),(483,1148524018388074536),(489,15033639008),(491,136905372803112),(499,136904835899432),(501,132506789388328),(502,128108608659496),(503,132506789404712),(506,132503634845736),(507,574460400068223070638363279400),(512,77077913362518663212990504),(516,125358017388676),(525,70126147029240944149037108),(526,574460400068223072287630721064),(527,9076798001593970188423),(529,77078356160951922378596404),(530,69521130762137517467697287),(531,572025878327337020),(532,9408875427566387314822),(534,4686036006804967432284),(535,1117024664621465641),(536,4612235510913610252317),(542,6004066187765873623849580196397097),(543,15053020595190753755202),(545,1080992019110461481),(547,9408979020804116897844),(549,15089999660526313381934),(553,572025878327336989),(554,9445602263833815261224),(555,130307430326404),(556,871547570499917299768749309996),(557,14021110831815758454861),(558,4685981958111477702673),(559,17114521798),(562,74960189925075398016778385),(563,4990044759104938979264979693543441),(564,8560320698773867495464),(568,16644751385),(570,9408924972111030116393),(573,122115601665567493672255532),(581,10335969332),(584,42540468506038252094589711676367970352),(589,70126183868681498664402984),(593,1085495068914720932),(596,1121531563320287272),(599,1148554810351878184),(602,9408924972110761877544),(605,74958013011088825471434781),(606,1071984270166769830),(609,140203907473601),(611,4169450593402942357552),(616,986406527840714899),(617,1148531717184946321),(618,140204713058509),(619,74962293128621569949769737),(629,9408965508355027689662),(630,968387180119597189),(642,1843225),(643,1148548762098712766),(645,9150575970685123567641),(648,17114554525),(659,876646),(663,77378373754336014173110312),(665,77078097843478997297913991),(666,9408924972110560223272),(667,124833028320445410897633318),(668,136904633532440),(669,8449599697538193670292),(679,16710942744),(681,235851754471504),(688,15436906723),(694,77078245480472634096861318),(698,9335137994716076277824),(704,12102181084233474818073),(705,2031841),(706,1603336999258169389),(708,279807698139001511263187812377),(709,235853633560605),(710,3579082717203525869585),(711,1441220604597764125),(713,176480005660701),(714,567611759503734255397161606097245829398557),(716,74958713987345482345054233),(719,68725987041340),(720,8117450199125244149812),(721,4685936913316963663932),(723,8892371076208741384232),(725,1022615550695096493853028958249),(729,5192905997880718358043662117970065),(736,106389383272716443484102660),(739,1589797059492626440),(740,77078245480487479785537713),(743,4612194980717128024093),(747,7674566190327542120583),(750,13429734148748914294828),(751,13429788193594314162220),(764,631423777755140872549398274111),(775,13503584176538181550126),(776,1112490274037334068),(788,563009333559517264),(792,4686022494356817584169),(802,9335174032860353331240),(803,9445818463005751959728),(804,636374026570292702559656312968),(806,7896071240446439505981),(815,828760199582089268),(826,124809335308436),(832,136905774579798),(836,14362550358),(837,9445872513899807907892),(839,1022420481855488052),(840,1253462),(854,1022418281489924148),(861,4340792219695872951287995519500353),(874,999905232900202638),(876,2292174755704676234238833057022001),(879,3579082725450198794288),(881,42540468488704677973162778158857093172),(884,1153061708313116862),(885,13023973341918680359004),(891,1112493574183149725),(895,1076487318427664544),(898,42374030966153729269535117724626231348),(901,118208037281844),(908,1148557009375043636),(909,16710893592),(912,9335097462319832473764),(914,1823994134176776196),(916,1842008532686258180),(917,4685981954811802279998),(918,990910128676118580),(919,139652339056665),(921,138555176222745),(922,68916889231285581740482612),(924,1148557007965921332),(926,3318029),(929,3252501),(930,2435204420304856203268),(931,2398355979150169522201),(934,1396172513696170031),(936,3514649),(937,3547417),(939,1139542110049198132),(941,3350811),(944,3547421),(950,9187347846801478811700),(953,14362001432),(954,3481897),(956,3547433),(958,4169256927621164466193),(959,1783483730447679532),(960,126035017979635242799349786),(961,1819512527466643500),(962,1842030525603495980),(964,59485508672314747789346716269643661378),(965,13577312604387119865903),(967,4686022494356817559590),(971,15033171992),(975,828760198978150452),(976,86321596096564),(978,42374010698603939561112807536918429736),(980,3547447),(982,14942340130748496445506),(983,1135039063399112893),(986,119697677108564913964982318),(987,1085487370991141009),(993,3547457),(994,3252549),(1001,32038969451239472898449412),(1008,15101247574),(1009,140754468184116),(1010,14610298737421724516418),(1011,463893304023654420),(1014,1026875694917255192),(1016,136354073264332),(1020,3514711),(1023,125908712800453),(1028,1153061709319733421),(1033,3514721),(1036,77078282130749906077515828),(1045,80274080735272),(1054,1148554809747972148),(1060,3481969),(1061,13577366650332836798481),(1065,1112492474402897972),(1068,8892375604548789968948),(1069,33854018585804027250196524),(1074,136904230830105),(1077,227057674493990),(1087,77078356079875578777509940),(1091,16710893593),(1092,1112492474402766900),(1093,139100570230836),(1095,548888),(1102,139104932306996),(1107,508960088569380905),(1108,86321931657268),(1116,74357830281905344559308935),(1123,125358017388679),(1128,7564011834922329342097),(1129,279807093676109723846278717476),(1130,72541157559089942221217816),(1131,8892312514568165326888),(1132,633902378285772162791220944948),(1136,594278926303732231058777817224),(1152,10537312308),(1154,136349240836228),(1171,225),(1173,1843224),(1178,9076870068535266394247),(1185,103365100068916),(1186,175930383802416),(1187,9408839364680615075981),(1190,2892057),(1192,572013784035090494),(1193,210015244755006),(1194,1044961019980455988),(1195,3416421),(1196,9408884439714182652111),(1200,3383639),(1201,3383607),(1202,3416445),(1203,846777896962039860),(1204,990907379897016372),(1205,563017030879158364),(1207,103366442246196),(1208,8449626711987856973876),(1214,3383679),(1215,8892375604550803234868),(1224,4612235513111626752041),(1226,1157562001888608320),(1229,81922609283096),(1231,3137889),(1234,141295700901952),(1237,436899746759098376),(1240,21542740048),(1244,210015244730433),(1246,563017030140919868),(1248,107603732989098573951705156),(1249,1843414),(1253,136354408882380),(1254,1130504672546816052),(1256,136349710721076),(1258,1153060608666992819),(1260,4612194980717195272240),(1261,1139528916379344948),(1262,950360687451996212),(1263,262470492037476332793191841836),(1264,8560320677882342178868),(1266,1085494519158644788),(1274,14943123743886230626310),(1278,1148557009912398008),(1279,14832746653),(1282,3383655),(1283,210015244476478),(1284,9335052421375286984858),(1287,9335079406134445023319),(1293,3121509),(1302,571992890830897190),(1304,4612235510912603635741),(1306,1148550411634647175),(1307,2629929),(1315,572024229395660862),(1318,3449161),(1319,53331683213320),(1320,1416267478904474746426018125508525269551751176),(1323,572024227046506534),(1332,180333934338116),(1335,563003285842878534),(1339,9371945894126522990734),(1347,436899745752399932),(1350,193521630584924),(1351,123159664853088),(1354,4612235516959917588540),(1356,1044961022799282309),(1357,1441220604597739537),(1362,76169411036720840517574803),(1363,3514697),(1367,34155733387751284634075144),(1368,76473745654672370307825840),(1372,633901471333153050184327233708),(1373,9298023808193461977243),(1385,436899746759081992),(1393,4169450602750603296816),(1394,508960090381402120),(1403,1148553160883421371),(1408,436899743067701265),(1409,3579082725447514095624),(1412,1108012516356276431),(1413,1148553160883396798),(1417,117661570228358),(1418,986391683225854100),(1421,122414069709916001290829830),(1427,1441187618913329169),(1438,8892267488468502978696),(1449,1477242806694608904),(1452,34156213174254881468710950),(1461,23623114769),(1476,9798992004),(1477,34156213151733582917926950),(1479,1135012671898640540),(1504,218257487503364),(1507,155037179543579),(1509,1139540462862303411),(1515,1950093276489261064),(1516,37783101282018770190213128),(1523,572024227247931452),(1526,1148554259388358860),(1529,999903581619495047),(1534,9445881521099734130863),(1538,24763965520),(1542,14942159953224739758086),(1545,1720545490481061935),(1547,9445872508951535780027),(1553,13577312604388260847633),(1561,4169450602750603173905),(1563,1265580220942393389),(1564,14020088501504192159789),(1565,1711436584052072507),(1567,139104865722574),(1571,69823149596710),(1579,1333122117302255641),(1581,120960709066900),(1587,1441221708136063035),(1589,1477234009930588168),(1595,15385147562958698979373),(1607,4888607949871806898032869645623431),(1611,572025876515250217),(1616,981902380337037398),(1617,1445725305884565583),(1618,176480140083262),(1619,120960977502356),(1620,2398292928205630521352),(1621,1148557009375502524),(1633,77078356174462170833584300),(1634,13577366650332836921392),(1638,1080987069898653895),(1639,193522435891229),(1645,18858385488),(1649,1121502421094473780),(1654,4685936901221194735624),(1667,1720444884832100431),(1668,1585335795895246877),(1678,67),(1681,1153061707238989984),(1683,9445881521099398504670),(1697,210015244755009),(1698,1080994217999245484),(1706,1761304),(1711,1135039063399170237),(1713,53332153065480),(1714,572017632325795902),(1716,72845344589573134576918664),(1720,1148557009375502556),(1730,16711680064),(1731,58488567378209362966962027421277470764),(1737,4612194980717128286268),(1739,114859759342613973703311405),(1742,8449347462419258081413),(1745,131957436235919),(1747,828746454008995976),(1748,563017030140698653),(1760,1585335794821365789),(1761,193520556802065),(1762,16643702808),(1765,131957302001805),(1767,138003474841748),(1768,13577312604387119996969),(1771,9445881515600564813984),(1772,14906410421716554948637),(1774,13503584176538181550119),(1775,732948758531360015135107252228),(1776,16710811672),(1777,140204377366732),(1778,704536),(1780,136905304703000),(1787,1477234009930588228),(1788,5608377720134768689176),(1794,927853683961716870),(1798,9076838537839242788999),(1800,32039855025576994484535300),(1802,279807395833728110513388732462),(1808,1477237308465479748),(1810,9445881521099197178046),(1814,10773132750418941878293),(1815,188023401308247),(1817,1860056472005304382),(1818,53174799185892145231849694438059352070),(1819,2535563670948496279326200072478766),(1821,572013783363887145),(1823,227056064061478),(1830,572019281996030039),(1833,572025879535607895),(1834,436899745752383536),(1839,15436669071),(1840,2080894),(1847,1477290084553531417),(1850,193522435891277),(1853,1085494519158989007),(1854,11806425149670295044137),(1857,9445881489759759958192),(1858,1842020080779730948),(1865,1477236209624916038),(1867,14905541226988472623148),(1869,227056064061481),(1870,218258897125380),(1872,1711436585125814331),(1878,891803995416363143),(1880,1148550411634647238),(1888,1819512527936544812),(1895,74357830281905344559308966),(1896,8892262976621531725960),(1900,59243416400319521383055493),(1928,136349105725449),(1932,9371945894126724317326),(1935,3023169),(1936,37783101282035265012547652),(1939,9335174030110970650808),(1941,1612350795918622767),(1947,14906410425567597305885),(1948,1148555360443424943),(1950,631424986976148929156377723040),(1952,4612122911576070422557),(1953,1603372184301789285),(1955,1585329197751697425),(1959,1441214007528112145),(1967,508967238280945744),(1972,153933305774097),(1973,1477234008655208465),(1987,77380587593332631518183569),(1992,9445818463007429484711),(1998,17046904958),(2000,1612345298226176041),(2004,508960086958481428),(2007,4169401036213244305413),(2017,8560320695475333529748),(2020,1603336999258103813),(2021,12101573074643205824517),(2027,14020088508101261893661),(2029,136902083346496),(2031,136354475475031),(2039,1139536614974398628),(2044,14905446628856040898589),(2047,1441187619047596049),(2055,16644243543),(2056,136902083084312),(2061,846783026726225685025485504516),(2062,193520556679197),(2063,572025876515201041),(2069,6490650879657268016648745269075997),(2071,9445818463007429754929),(2077,2150098845719558013830939430526982),(2078,1153061708849963198),(2082,141304224686144),(2084,2924897),(2090,9408924972111030304974),(2102,4612194980717128065053),(2106,828746454008995975),(2108,175930383802428),(2110,188030649032774),(2112,23623114831),(2117,139101174472756),(2121,1878070867628875802),(2125,8412706204991989383300),(2126,136904499298328),(2135,16912449560),(2146,8412152194057900466201),(2147,386283236050378982394293657624),(2149,136904230830166),(2157,4612194978515957301277)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743052 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3cf4214804d0181 0x111401b84b908be 0x368c021853b18b6 0x151434282810dda) (w 0x85403a8880806f 0x424179877d120a 0x9cc01b80d501ea 0x3ce43768c3f0eae)) (q (w 0xe1c0a685450502 0x71c07583450712 0x3554098862d0a96 0x24fc350868511ea) (w 0x1c0a084f302a2 0x2c2998904806f 0x7241b787210266 0xdc2af83ed025e))) (q (q (w 0x13240a8893f0d0a 0x1c27981c70282 0x17f426e80b6806f 0x12ac49682ad127e) (w 0xc1c17f812b126e 0x1c0e3908b09e6 0xbfc08489050246 0xc1c4a1868f10a6)) (q (w 0x71c0a080372116 0x13cc042800709e6 0x1f9c81d8a2c806f 0xbfc17c81a70596) (w 0x78c0888ced050a 0x762026c00700de 0x35426e87e71796 0x472026c007009a)))) (q (q (q (w 0xd141129079146e 0xc8c44588b5009a 0x24cc021856303c6 0x178c6aa88f51206) (w 0x4dc4968447127e 0x13600380370282 0x23d402680b1126d 0x13cc0428d55006e)) (q (w 0x194c12684ee809b 0xc040e6800b0c3a 0x9e4333866f0c8e 0x15d460b868b13aa) (w 0x13242f190450562 0x2c6003908b076a 0x117444080df0215 0x24043f183db0796))) (q (q (w 0x249c48e908b1116 0x25f423d40b7800e 0x315c3f3876f181a 0x3fbc4e584ee8183) (w 0x3ae264866d0cee 0xbf406ac0d51f51 0x105c06081a701d6 0x78c14985890816)) (q (w 0x240c499908b00b2 0x1bc25582890bfa 0x24dc49680b7116a 0x2284493891d0162) (w 0x50401b804d0086 0x30fc29d40b7800e 0x3ae3438b088183 0x14f4504813f0119))))) (q (q (q (q (w 0x3ac61f80c118b6 0x2c449b80d50992 0x228405b8927123a 0x50402680370086) (w 0x2694177893e806f 0x1341da8141006e 0x10c807403789e6 0x33a026c0371226)) (q (w 0x13402188a3006e 0xf9c1318f268163 0x1e5c45288d5000e 0x98c1f384f713fa) (w 0x2de003801b1132 0x3841858e3b1119 0x6c44c87010b52 0x2262060c007016e))) (q (q (w 0x30446a40d59c9a 0x10c001801b1132 0x2c402684f70f2e 0x125413c40c1806e) (w 0x32ac6b880bb04e2 0x1bbc33e85e30b52 0x1b9440482808177 0x2e2c24885fb0a26)) (q (w 0x227c14d84130956 0x1bbc35081e30176 0x3044528df90cfa 0x10c44c80b70f2e) (w 0x13dc01b80030036 0x45400380b1009a 0xde02680370006 0xfac118897f0721)))) (q (q (q (w 0xe6c5f34043800e 0xd1447a804d8d2e 0xdc080831105fe 0x2c64508007038e) (w 0x228205bc3970f2d 0x1c05880bb8092 0x30600387a08163 0x4e459e818d04f5)) (q (w 0x6141348a771e32 0x12f421e86f681c3 0x1a42108283058e 0x279408586ff0b66) (w 0x12f2034c0070b3a 0x7cc59e83f914d2 0xbc406185790c2e 0x61405380e100d2))) (q (q (w 0x30404784650abe 0x1a6003859d0202 0x38600381cf1b39 0x1b442a5870f00d1) (w 0x3845c480370d5e 0x1c08080c1011e 0x39f43598dd080d3 0x1a449b84ab151a)) (q (w 0x38ec667892d116a 0x1de452688491026 0x21cc43a88810f86 0x350c80f887710e2) (w 0x3c447a80370736 0x1a645080b10d22 0x42a047c2d709a1 0x1a2058c00706ea)))))) (q (q (q (q (q (w 0x15e2034c0070176 0x1abc1f6812f0f5e 0x2ee00381c7006e 0x3ce43ff89ff12d1) (w 0x2774308851101f2 0x3c60038101139a 0xa7c440818501fd 0xe447a0824701f3)) (q (w 0x24fc25580f1116a 0xb5402188f5126e 0x1e7c35682ff07a6 0x1abc0e384f90622) (w 0x1240808069006e 0x6343db4043800e 0x3045c4807305b6 0x5fc08081b50e0a))) (q (q (w 0x3892078c0070a22 0x30c6e786210762 0x144408587ff13fe 0xa6402040ff800e) (w 0x14da091c4ad00da 0x78c1dd87b912c6 0x3c405988b48257 0x24fc20981231102)) (q (w 0x4be003804911ea 0x4c600381cf1531 0x5ec06081251031 0x124c2b68131120a) (w 0x1a0c82a859d091e 0x157c7588a3508ea 0x40401b812f125a 0x13941e9893f0092)))) (q (q (q (w 0x33347564125800e 0x30c0fb85d711a2 0x4ce0038d23128e 0x100c29582f11f85) (w 0x4cc6f18547017a 0x38406081291712 0x104217888100ae 0x1c54080857f0246)) (q (w 0x3d0445a817f0d5e 0xa6c01b83d30956 0x1c02488f5126e 0x3774654860e8083) (w 0x1eb43e2883f063e 0x358c28c85150fca 0xa6c68e806d08ce 0x1b8c46c40bd8956))) (q (q (w 0x3fc22085470c3e 0x157c34180bd1102 0x22d40bf8041125a 0x24dc14d84ab1e82) (w 0x158c1e981250e2a 0x24cc08080370d5e 0x1c49f804911ea 0x1a40218de509f2)) (q (w 0x250c04640419142 0x101c03d8ed88087 0x25c00581351712 0x240438583730302) (w 0x1a600383eb038e 0x1ee16b80f505f5 0x11a204bc30701c9 0x157c1f680bb0086))))) (q (q (q (q (w 0x25e00380968087 0x293a05dc67712fd 0x12b47b48745004e 0x44403488811e22) (w 0x10408986d11a3a 0x361a034c007116a 0xe745038c671b2e 0x25944be87c1102e)) (q (w 0x1d2c3a487510ea6 0xe6c4998d1d00d2 0x44c49686970642 0x39d471b4069806e) (w 0x205c1ce8a070776 0x1d443a9897d0f82 0x2f634b83210e92 0xe6c3878a3100d1))) (q (q (w 0x1a5c36886af076a 0x202034c91d006e 0x107413b89cb0daa 0x2554027822d0752) (w 0xc1c160849b042e 0x10408d806911ea 0x44c0e383eb0946 0x107c3f84069800e)) (q (w 0x1c2c0078511120a 0x2fb434284c9116a 0x1c0e383eb0946 0x5f411d814e801f) (w 0xeec2c783931d82 0xd7428e87c30ec2 0xbf455d817c8103 0x15dc11a86770502)))) (q (q (q (w 0x39d435e85cb0bba 0x137c040881710d2 0x2c6c72f8401106a 0x158c086811109de) (w 0x13244998d1d0d5e 0x128c5f686850226 0x1041da81c707d6 0x3c1ae851d028a)) (q (w 0x2060038037126e 0x39d41ca83990659 0x1f0440b86bd0776 0x1d443a98c3712ca) (w 0x14741ae80810e96 0x24dc01b8563001e 0xb040418192801f 0x2fb400788f5060e))) (q (q (w 0x44c034893f0d0a 0x71c49b83eb0946 0x51a007c007123a 0x11a2034c4ab0d2e) (w 0x1a42af83ed011a 0xe6c86d88b50e16 0x1c48e800f006e 0x375c0c0859880d3)) (q (w 0x19cc17e814b068a 0x151422f840b0416 0xed438a8041038e 0x1a1431680370d5e) (w 0x3c4808069127e 0x10a034c8b5000e 0x5c2021c007038e 0x24b4034851d06ba))))))) (q (q (q (q (q (q (w 0x3c01b862d0086 0x1b542c04043923a 0x151422f840b1cbe 0x2934064893f075a) (w 0x22d44968dc1101e 0x10c47a809700be 0x2474007862d0956 0x71c02080370d5e)) (q (w 0x3e48984f1000e 0x3a021c00700f5 0x2e22007c041022a 0x43c09d800b1172) (w 0xdd44ff853b02ba 0x167409889e51202 0x1c3438e7b0abe 0x474435876e80bf))) (q (q (w 0x34740f180bd023e 0x1a6003839b00de 0x3e4448285730085 0x2c30b8ecf126a) (w 0x27fc4aa810f194e 0x1a1c4f2859d03ce 0x1a4496855f1cf6 0x1abc2b186d10e1e)) (q (w 0x24744808933006e 0x3c1da832309e2 0x1ee00380410236 0x2f5c3ef8e6f09dd) (w 0x220425682990e8e 0x1bc0f185450012 0x13c448e84c9001e 0x1ec49f86850082)))) (q (q (q (w 0x1a9c2754009800e 0x79c758861308ea 0x24fc004892d0103 0x37a004c00f00f6) (w 0x23440588c8f02de 0x10ec440849d058a 0x9c5538b891ed6 0x4743a287770032)) (q (w 0x13c448e806f1a3a 0x240458a870b03c6 0x44445a83750306 0xe7c22c407b800e) (w 0x77c1038305046e 0x25f43ba88170596 0x1d4c17e8963140a 0x47c0d387490e9e))) (q (q (w 0x78c0378d1d0fce 0x2404499807b000e 0x22d4278891d06ea 0x1ee45a8369000e) (w 0x1ec496818300bd 0xdc2b1800911ea 0x2602088b5001e 0x12ac00780630081)) (q (w 0x13c448e8009126e 0x60c1d1878e80bf 0x1642fe870d0506 0x1bc35786d10d2e) (w 0x18e00381e306ea 0x73c54c867705f9 0x10bc031893f00a2 0x240400780370afe))))) (q (q (q (q (w 0x24dc02084f1123a 0x17c47a83750012 0x27fa004c007116a 0x1c2c046872d01d6) (w 0x2449688b50992 0x2c6c6ec4009800e 0x43468e87b90e92 0x3d40a140518222)) (q (w 0x16ac35486a71032 0x4ac1c9817d00a2 0x51422f840b1cbe 0x1c2a283b50afe) (w 0xd742298323127e 0x1474499811b076a 0x4742c5877680a3 0x78c0378d1d023e))) (q (q (w 0x1e44152405f800e 0x155c06c8237095a 0x205c0ef8c57040e 0x1d4c502897d0eea) (w 0x1bc68e87490e9e 0x17e28e805f03c6 0x543ff866f12e1 0x130c0238309207a)) (q (w 0x1c37e8685075a 0x14447a805f127e 0x24cc01b8563126e 0x11e00780410012) (w 0x30343bc87671bbd 0x2b4c40b8417004e 0x12ac5468ae51606 0x34742b181e3008e)))) (q (q (q (w 0x1474020800f00de 0x11e0038009006e 0x13bc0e9808f1711 0x79c098853d1c1a) (w 0x1a1c2af84c90b3a 0x341c18c4051800e 0x35c06e897d0222 0x2a3457283391016)) (q (w 0x347434b8051126e 0x1474020800f00de 0x11c4968009006e 0x102c22f40519226) (w 0x24fc040893715ca 0x1474023892d00a2 0x104007806f006e 0x244c04289130012))) (q (q (w 0x2e22004c041022a 0x13c10b89550096 0x71c02183eb0582 0x24040a5400f800e) (w 0x37840044041800e 0x1a42de8630808f 0x13cc004404b8d2e 0x3ebc20b8744809f)) (q (w 0x12ac01d8aaf1e82 0x12bc02689168077 0x1c0048263006e 0x100c6af8576809b) (w 0xdc357841b0d5a 0xa0c24d4051800e 0x22bc031cb8f1e82 0x244425580511202)))))) (q (q (q (q (q (w 0xf9c4f08345009a 0xdc35781c704c6 0x13dc48383b50036 0x136003804f0012) (w 0x242d480bb0081 0x19bc0654041800e 0x10411583a717fa 0x1c00486f50a22)) (q (w 0x195c24e8ad28083 0x179c42c82bd07f2 0x40bc72a4069800e 0x40f465084b70bca) (w 0x21f40348281074e 0x22bc326851d0b1a 0xed42d486f50082 0xea034c009006e))) (q (q (w 0x1a0403489110536 0x78c037804b122e 0x242c27b8907009a 0x6c01b8563009e) (w 0x1c0238d1d0012 0x98c00788e88077 0x12e003800909e6 0x13dc483805f0049)) (q (w 0x242c47480910616 0x18b4025804f121a 0x2400d80370ac6 0x96003803b008e) (w 0xdb406682a707ed 0x23a44aa8b8913c2 0x13cc13183e70086 0x12e0038009038e)))) (q (q (q (w 0x3dc4578c0d1605 0xf743c1878506ea 0x105c14182930312 0x162402c887d081e) (w 0x1bc48684ab08ba 0x1e3c1d0839f0726 0x1c34b81e30bfa 0x3b416a80fc809b)) (q (w 0x338c1ba81cd0eda 0x2437c830b1202 0x1de408e4059800e 0x14746848b03102e) (w 0x245c3408059115e 0x1bc48384ab009a 0x24440f1830b09ee 0x12c027890b11d2))) (q (q (w 0x158c023803b004a 0x3474004801b006e 0xe6c2d14025800e 0xf9c0e389e1068a) (w 0x13ec00d889904c6 0x220a01dc0070012 0x144255890100c6 0xec45284af113e)) (q (w 0x6c01b86af0f2e 0x71c4f084fb004a 0xed427b826307ce 0x9201dc0070012) (w 0x26201dc03b022a 0x2400d804789f6 0x9408a803b004a 0x10405988828097))))) (q (q (q (q (w 0x12c452867d0826 0x226401b84f70f2e 0x9400484fb0036 0x2a3474d880a8083) (w 0x19c2ff872901ee 0x37a414d8aaf1716 0x78c08c81170082 0x226c44c87970826)) (q (w 0x347401b84fb09ee 0xec004801b004a 0x3a5a01dc025022a 0x3a142258be70356) (w 0x3bc30487ad087e 0x1bc729832114de 0x2232020c6970826 0x2427d8263001e))) (q (q (w 0xa421b400f800e 0x1f543b78067040a 0x1ca407b85508053 0x3a6c303880b0052) (w 0x4640f184131ca6 0x20f4808404b822e 0x16a4007804b00ee 0x27c0128d1d006e)) (q (w 0x1c004803b0a9e 0x8c7268076801f 0x242a784fb111a 0x21e44058f468047) (w 0x220c1b38e3f0a3a 0x223418580590df2 0x393403b867d09f6 0x3c6f4802303c6)))) (q (q (q (w 0x2401280370a9e 0x9408a80070076 0x45438d8008801f 0x3762004c00f004a) (w 0x1f0c409800f81b2 0xa642e38dc28047 0x9044ef402580da 0x1c0c082da806f)) (q (w 0x12e00383848077 0xbda026c0070395 0x1c17d404f800e 0x16600382f880a3) (w 0xde202fc0070615 0x1c17e4063800e 0x1de00382fe80d3 0x3d203dc0071201))) (q (q (w 0x1c0844081800e 0x23600382d68107 0x39a047c0070371 0x1c1764099800e) (w 0x2ee00382d48163 0x422a05ec00705e9 0x1c1c440c9800e 0x33600389d08197)) (q (w 0x197a061c0070185 0x1c0a640d7800e 0x386003870a81bf 0x1c62072c0071031) (w 0x1c39a40e7800e 0x3d6003873881df 0x431207fc0070ead 0x1c0ca4109800e)))))))) (q (q (q (q (q (q (q (w 0x44e003848a821f 0x1f8a08ec0070369 0x1c41e411f800e 0x4ae00381e0824b) (w 0x37e2098c0070445 0x1c1154133800e 0x4de003887e826b 0x9b209dc0071111)) (q (w 0x1c44e413f800e 0x50e00389668283 0x5a0a2c00712d1 0x1c4b74017800e) (w 0x52e003899a828f 0x276a0a6c0071399 0x1c671414f800e 0x54e00382ae82a3))) (q (q (w 0x222a0aac00706f9 0x1c0804157800e 0x56e003833e8203 0x22a20aec00706cd) (w 0x1c1ba415f800e 0x5a6003859482cf 0x98a0b7c00706dd 0x1c0244171800e)) (q (w 0x5ce00383108093 0xc1a017c007005d 0x1c0d24177800e 0x3b600380ec82f3) (w 0x6fa0bdc0070389 0x1c297417d800e 0x62600383c6830f 0x16820c6c007056d)))) (q (q (q (w 0x1c716418f800e 0x65600387ec8327 0x108a0cbc0070f49 0x1c0814199800e) (w 0x40e0d38068800f 0x2f1a0cdc16700b1 0x10fc1a590930eb6 0x2ec005419d93be)) (q (w 0x6860468b88833f 0x1d40ba813911ad 0x291a03ac181014e 0x25441c6878501ee) (w 0x60408541398d2e 0x1164145888101d6 0x24b44a988751026 0x319c11c83450272))) (q (q (w 0x24cc26489450776 0x248c51888b500f6 0x329400486970736 0x142a085c6970736) (w 0x132429680ef0302 0x2f0209cc009127a 0x3fe43bf8b1b0002 0x1ea43a9810d1826)) (q (w 0xeec1a489450472 0x64c2b540018736 0x304c32c87a70026 0x20d47fc85df0656) (w 0x209406c901d0ece 0x251411c8001102e 0x1542000c39b0776 0x21d440980130292))))) (q (q (q (q (w 0x24cc09c88b50002 0xeec1a2810b1246 0x4e2000c0090736 0x1702086c93d0196) (w 0x4e409801301ba 0x1f04009810d1169 0x3474499810b0002 0x244c0048de50212)) (q (w 0x42e29680ee8003 0x42a000c00111e9 0x112085c0090196 0x116070807b00ea) (w 0x2e22000c0011239 0x14203ac0810106 0x362040c08302f6 0x36679b8e35129a))) (q (q (w 0x362009c0130f81 0x4c4a2828d0222 0x3dc37584588027 0x83c225834b06b6) (w 0x24f434b85cd152a 0x1cac00988b5023e 0x248c1cd8de50956 0x1b4431687131266)) (q (w 0x247400480011a3a 0x2034007400191ea 0x369c440400f8f76 0x267c045401380ae) (w 0x441ee40d98aaa 0x61a086c1670306 0x47e06482c10e0e 0x2e2409cc17b00ed)))) (q (q (q (w 0x4320a4c1470296 0x11540be870d0582 0x52e0be849a821b 0x20e5c480830271) (w 0x5dc04b81670219 0x4e603d819a821b 0x13a041c1470105 0x440be85eb13aa)) (q (w 0x3240bb8707023e 0x13e368810c8023 0x176c3a989f50f05 0x22c4b588170742) (w 0x24cc4818ccf12a6 0x12445089230d2e 0x39d2045c0090a3a 0x22a086c36b2092))) (q (q (w 0x333c405897d007e 0x26f201fc1770106 0x147434b803f068a 0x24f448e804f116a) (w 0x124450891d0212 0xe201fc0090002 0x132426e82790276 0x181430180368073)) (q (w 0xfec2e58f5f0ad6 0x196434e89c10d9a 0x212440689570d2a 0x64425585551022) (w 0x248c499890301b2 0x2404180390956 0x12445081770192 0x244c48e8011126e)))))) (q (q (q (q (q (w 0x22840848001007e 0x240008049123a 0x1162008c4f30003 0x204c02c82cb0e9a) (w 0xd141a5835b0f52 0x350c5f3887710ea 0x1a5c48688fb02e2 0x1ec1cd83170006)) (q (w 0xde00888e90002 0x22bc326851d084d 0xdc00888e90006 0xde00090cb0002) (w 0xd941a883ff0fa5 0x12b4035843115a6 0x22bc28e815d10fa 0x12a43368139071a))) (q (q (w 0x1dcc0b889110e12 0x243418b88fb006e 0x400189070d2e 0xe600480111212) (w 0x22bc4ab8f4302a1 0x10b431a851d108a 0xe42fe85cd0956 0xc18b8909120e)) (q (w 0x2400080370022 0x1a2408488928003 0x2400889070002 0xe00489228003) (w 0x522008c1731141 0x61483a8b3d01be 0x2dac24e8881141e 0xe6c719880b0aaa)))) (q (q (q (w 0x4008810111ea 0xde85788a10012 0x350a01cc16d1169 0xdc47a8001003e) (w 0x408a89370006 0x2c05d8142806f 0xfbc2d3818d01be 0x216c23c8b12807f)) (q (w 0x7bc30b8295097a 0x3646b283bd04b6 0x524256834501be 0xfc507805d1102) (w 0x23d4496839b07de 0x4008803709ca 0x24dc85788a10012 0x6340cf810e807f))) (q (q (w 0x2202027c3ef0b4e 0xe4027807f16d6 0x24b46a188751026 0xfc450893711ea) (w 0x408a80370022 0x46c7ef8000806f 0x3fc05e82168073 0xb0c7c38ab12136)) (q (w 0x144c24e88790d96 0x202c2a8855516d6 0xe6c04088991c66 0x199c335866d09f6) (w 0xf5c32287011b0a 0x240b880010036 0xfe01b90af1bd2 0xfa027c1150001))))) (q (q (q (q (w 0x226201fc001022a 0x350c27d8897003e 0x4044004801b0002 0x408a803f006e) (w 0xde20980b2803f 0x1a400385eb03a9 0x42c33886790242 0xfe00480cb0a5a)) (q (w 0x5142b586790205 0x270436683f90b96 0xfa03fc6950cb2 0x328c708403f82fe) (w 0xd1454383bb0a36 0x196434e807f1f92 0x3e00789570736 0x26e443b802310e9))) (q (q (w 0xfc45a80a1001e 0x248c499839b1c76 0x2400080cd126e 0x223c85788f51142) (w 0xaa007c039003e 0x1cf404c806707fe 0x1dfc3c187431d3a 0x672011c117111e)) (q (w 0xee428181ff18d6 0x311c16987811876 0x407c44780230696 0x1f0c6cb8871149a) (w 0x350c437896510ee 0x40a011c39b0d2e 0x30c52b82030596 0x8c12d828503ba)))) (q (q (q (w 0x1de44b2881308b6 0xe6c43b886f10ea 0x228406689331a86 0x1a5c4918da9116a) (w 0x7c47a80010012 0x3dc06d4023801e 0x29446b1834b0896 0x264464b806f0082)) (q (w 0x1a5c48189331246 0x8c47a80090002 0x752007c00f003e 0x11c000402381ae) (w 0x13c007801b003e 0x3f24717901a803f 0x1f5440d87f91d26 0x156c7d08e9b105a))) (q (q (w 0x7c05c402b8826 0x2282007c00f0002 0x1247ef401f8092 0xfe00780398002) (w 0x21e2020c17d00ed 0x38cc4058b6b0042 0x3240a983df0726 0x1c242a7805f0092)) (q (w 0x2ae4113814a8043 0x181c01582c107ae 0x848578e530bf6 0x27c447805f0036) (w 0x1c241da81950a9e 0x408a8de90012 0x1b62007c00f007e 0x385431e856907f6))))))) (q (q (q (q (q (q (w 0x21244dc8a070cb2 0x202c408895712fa 0x155406c8605101a 0x24cc25581590e56) (w 0x3c31686d10006 0x8647a839b1a3a 0x14e40078e4d0001 0x8602780210036)) (q (w 0xae00d84fb01a9 0xaa010c0390041 0x3c0008021022a 0x3c0518000801f) (w 0x244a007c4f10003 0x3c3f0402182f2 0x270c000400f8002 0x44a000c00f09ca))) (q (q (w 0x1d45c480d7154a 0x22aa007c0810106 0x752015c8830092 0x58c0038069049e) (w 0x3bc33c800900f6 0x240118050800f 0x7e00f88f48047 0x4201cc1111c69)) (q (w 0x13546f1401182e2 0xfe000893f0262 0x2b40f68f390849 0x17405d817d0016) (w 0x20c0a1813b00ee 0xa0c07c404782e6 0x33401f815709f2 0x41f4271404f82e6)))) (q (q (q (w 0x38842ab83f90a26 0x1f044b08a4d1026 0x104c25587b90f7a 0x11c1a2804f0782) (w 0x39448e803f126e 0x33427c893f02ae 0x371427288a102e6 0x4857857f076a)) (q (w 0x5429f812a807f 0x1bc407383a704f2 0x92c0fc404f89aa 0x35140028033044e) (w 0x53c09080b108ae 0x38d2028c00902ae 0x19e2558f2b19b6 0x1ea43a9874d0071))) (q (q (w 0x26c40888067105e 0xb2c2558051116a 0x19ec49b85b1123a 0x1584264806509e2) (w 0xc2ad8d1d0afe 0x24f43508933007e 0x449f89130d0a 0xe601f81150012)) (q (w 0xfe1a583950775 0x142a028c3991ffd 0x9c5e040658a26 0x1dfc0328b0115a6) (w 0x2d42568a9b00a2 0x112013c03f1266 0x9c022c8810302 0x3474288854509ae))))) (q (q (q (q (w 0x3794489893f0072 0x112028c001126e 0x1f044098b6b0a8a 0x24dc489893f00a2) (w 0x1ac01340458002 0x2bc3128134804f 0x2fcc3748b8909da 0x1ec4158181032e)) (q (w 0x9a028c0e10a8a 0x1444408c231e3e 0x11431685cd0e2a 0xe43578d1d076a) (w 0x152c001893f1226 0x30e2022c0011bca 0xe6415185851436 0xeec2c7803f004e))) (q (q (w 0x244c499855b1a3a 0x3794001835d0976 0xe402288b50a3a 0xe402288b50b26) (w 0x2ca013c913010a 0x3b402340458832 0x57c06082be808f 0x19600888a102fe)) (q (w 0x204c6e181051101 0x167c0868789105a 0xd1428e804520da 0x34740328047116a) (w 0x15fc27280390ab6 0x9c0018011127e 0x84400088a10202 0x9e01381151142)))) (q (q (q (w 0x1745c4808d001d 0x5201cc17300fa 0x96433b85ed12b2 0xfd40bd809d00d2) (w 0x2bdc5c481350186 0x144407081d70a6a 0xfbc341807b0a8a 0x24fc013892d0c26)) (q (w 0x11600089130992 0x1f0c4b28bc10f69 0x37440b880d0516 0x12b45808dc31e82) (w 0xe6415140478a3a 0xd741dd803f0782 0x2c11a80470b26 0x22d42a2853515ee))) (q (q (w 0x18b44998d1d008a 0x184c0cc893d1b8a 0x244c25a891d0d06 0x4013892d127e) (w 0x140758e04807f 0x372c22b846d02c2 0x14b40a781210196 0x1324013892d0d42)) (q (w 0xfc49f891300f6 0x5a022c0010012 0x3c446198bd907f2 0x15140eb80511102) (w 0x11449e87150b9a 0xed426484f1123a 0x9c496893f1246 0xfc49b8dc51226)))))) (q (q (q (q (q (w 0x3d3a00bc0010012 0x15bc440808f05a2 0x12e44ab8a0902ca 0x92c00c8033002a) (w 0x11b423c80bf046a 0x372c1fc8d4508ae 0x1b34271902b0b96 0x248c289851b0a2e)) (q (w 0xed400e80df0d42 0x151426481d700ea 0x22d449e84f1123a 0x24cc01f8937002e) (w 0x9c496893f1a3a 0x6600080091226 0x205c3a9811113e9 0x347479b8019151a))) (q (q (w 0x371400b88b51266 0x24dc48984f1123a 0x247425589b1007e 0x244c01f893709e2) (w 0xd742e789228033 0x640428009116a 0x244c01f8937002e 0x5ac0f88054802f)) (q (w 0x2cc094800f0816 0x63400580bb15ee 0x13c49e80390b4e 0x228408080110d06) (w 0x24b449f861307de 0x22d400b83b5004e 0x37da007c00100ca 0x42041ff880f149a)))) (q (q (q (w 0x46479b902b0e4a 0x26c428b851b022e 0x18400940198956 0x3cdc39283ff16a6) (w 0x205c40787c3149a 0x46408b80190aae 0x2449989230956 0x4445081011a3a)) (q (w 0x24dc00b8065116a 0x3f7c00b400f801e 0x2dc007811b0a96 0x13ec007c017022a) (w 0x4e00088a50023 0x5c425780411985 0x3ce408340178012 0x1bbc350867d0762))) (q (q (w 0x4fc26e8016803b 0x2254255801d01be 0x227c27b86a10dde 0x5e0078171095e) (w 0x138c00ecf3913fd 0x5f433c80bb0016 0x5c4076807700b2 0x740c7400b8cfa)) (q (w 0x212c038401d829a 0x69c11787d7108a 0x2c1a280c3003a 0x41b4790888307f2) (w 0x22642ad8de10826 0x5c85788970036 0x227c33e88950956 0x5c400984af0022))))) (q (q (q (q (w 0x431a00ec009001e 0x42bc44a801d00f6 0x4c257889f002e 0x4444b800f02e2) (w 0x4600784f70012 0x1cbc009c4f3001d 0x33a00bc0010022 0x76008800f09e6)) (q (w 0x20c46888c70015 0x240c0807b02e2 0xce27980e2804f 0x2c01383f90d75) (w 0x3c00d890b1212 0x2382005c00900f6 0x1ec06084d31056 0xa7c43e80a90302))) (q (q (w 0x30c26383b10506 0xcec2e6800b068a 0x152c35783b51212 0x12bc00e80330956) (w 0x3c0b88011002e 0x4408a80090026 0x2e0078011110e 0x624007c001127d)) (q (w 0x3f2008c00b11ea 0x25c339801382fa 0x5e0bb813902ce 0xeb41848063030d) (w 0x23d400782c10dfa 0x7c49b84710016 0x137407a401d8016 0x2447a893d02aa)))) (q (q (q (w 0x21243c58168804f 0x2b8c406881118ee 0x1734019cd090a3a 0x3c00888b5004e) (w 0x18b449189330956 0x2400588f502ee 0x3f5c0b44011803a 0x62c238401d92ca)) (q (w 0x7c47a891d02ee 0x46007800b0022 0x13cc27d812d0041 0x2c008899511ee) (w 0x13cc00840218002 0x3c841fd80e8804f 0x23a420980d30c52 0x156c47888e7004e))) (q (q (w 0x1734255801b11de 0x23cc475802111da 0x440b888f9095e 0x13dc00480010016) (w 0x473040218022 0x745028f2a804f 0x1474684880d1016 0x3d426e802e803b)) (q (w 0x84008867d02e2 0x2ec00b402f8012 0x1be433e81710272 0x4a00bc0110042) (w 0x16403b80ed0176 0x8437c867d02e2 0x45404840138022 0x2c44f803989e6))))))))) (q (q (q (q (q (q (w 0x9c0b884af0092 0xfe00080210022 0x13cc84e81151211 0x3a0a020c0090022) (w 0x4c26c816f00b6 0x1be433e801b0ac2 0x24010801102e2 0x4c1a28d928027)) (q (w 0x2c099802b0a3a 0x400b80210092 0xbc39980108017 0x4e01380410016) (w 0x156c486801d115d 0x5c00884f3022a 0xcc458400b8016 0x4c2e6800b0a4e))) (q (q (w 0x5c008801b0956 0x13cc5478041004e 0xfc00880210092 0x422005c01109ee) (w 0x1eda008c00b0012 0x60408e803b1ad2 0x3e7445240138a22 0x45408440178002)) (q (w 0x448f8017003b 0x2e2200bc0090016 0x49c03c80730086 0x1cc0d080228043) (w 0x8e005812700f2 0x373c33a85c900a5 0xbac053846f018a 0x12dc30986830202)))) (q (q (q (w 0xb1c23780c68057 0x1334089813d09c6 0x404094802b1712 0x4f4089402b896e) (w 0xbac0638b89058e 0x5425b802b08e6 0xae30986831616 0xbe15e84b70135)) (q (w 0x143408980f302e9 0x102400a853f194e 0x4040158281005e 0x12cc052402b8012) (w 0x84015c02b0882 0x101404a803c8043 0x24c32484bc805f 0x349c14082c706f6))) (q (q (w 0x1a9c5858af7061a 0x1a0c58980150a7e 0x5600580050c26 0x151c0558af70059) (w 0x1e401780150966 0x184c34181010042 0x404011802a8043 0x21c2e484bc8047)) (q (w 0x12dc59e80c706f6 0x184c3418b13002a 0x3b440058281000a 0x8c0188035009a) (w 0xd1404440058042 0x2400340158016 0x27fc00a80078016 0x1b7c0ed85f8802b))))) (q (q (q (q (w 0x12b403680251356 0x8600586830532 0xa043df85070019 0x1c1a2804b164e) (w 0x542a380210a26 0x48c49686830c26 0x1dcc03684ad0532 0x13ec27a8881123a)) (q (w 0x1e00580f102fe 0x1c9402b828f040d 0x4c3d487790052 0x20bc5028119022e) (w 0x48c7d0841310f2 0x6c44c81e31bca 0x225c44d88951142 0x24005888f000e))) (q (q (w 0x22040c28004800f 0xd74097858d125a 0x247445a87730a3a 0x13c85784fb09ea) (w 0x1dca002c0010016 0x6c44c84f3006e 0x1444a88831142 0x5c02790af000e)) (q (w 0x2400e800a800b 0x1c432891c800f 0x3446f04005800a 0x4cc446815b00be) (w 0x1bd427d854f112a 0x2c0028017003e 0xe448e400d8002 0x4002800d000e)))) (q (q (q (w 0x227c27d8936800b 0x1448d8007000a 0x14282892b000b 0x242968136800b) (w 0x20b400c8552800f 0x3600584ab1f42 0x3b045268fcb0e49 0x4642ab86df101e)) (q (w 0x12ac14d8019022e 0x24cc45383590016 0x1c009c8b50016 0x3c6e288a10006) (w 0x42bc68e8005123a 0x226400688828007 0x1e5c3b988971136 0x6c0a084f309f6))) (q (q (w 0x347400290af0006 0x55c00940038012 0x2474491893d0212 0x46c68e83b50646) (w 0x432a003c0090016 0x45400580090212 0x140018007001b 0x24084891c8007)) (q (w 0x301466240078016 0x12ac001829b1246 0x240058005123a 0x180475080fa801f) (w 0x2d640d689650bfe 0x78c469884513b2 0x22642e68cc50ab6 0x223c14d88971136)))))) (q (q (q (w 0x2254004800b0956 0xc007801b09f6 0x340074003800a 0x362c180038006) (w 0xe00684f70005 0x3f7c003400d803e 0x1e493800d0236 0x1c00180111fb5)) (q (w 0x110c092400d9bca 0x18b42798917001f 0x34003801b000a 0x6000800b0012) (w 0xc09684fb000d 0x18b400740018002 0x1c000801b000a 0x13800b0012))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h16 h27 h28 h36 h44 h47 h52 h58 h59 h64 h79 h91 h106 h108 h122 h188
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743052 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3742,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1001,(R Z1737 u42 42),Z2813⟩,⟨⟨(R Z189 u100 100),(R Z3915 u60 60),(R Z189 u100 100),(R Z189 u100 100)⟩,Z1180,(R u37 Z1971 37),(R u121 Z3028 121)⟩,⟨⟨(R u106 Z501 106),Z4091,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u27 (R u11 Z1355 11) 27),Z2276,Z3301⟩,⟨(R u79 Z805 79),Z1541,Z2613,Z3522⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3780,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1046 21),Z1810,Z2850⟩,⟨⟨Z293,(R Z3937 u60 60),Z293,Z293⟩,Z1203,(R u36 Z2017 36),(R u121 Z3132 121)⟩,⟨⟨(R u108 Z607 108),Z4141,(R u108 Z607 108),(R u108 Z607 108)⟩,(R Z1444 u91 91),(R u106 Z2361 106),Z3322⟩,⟨(R u85 (R u65 Z868 65) 85),(R u27 Z1571 27),Z2677,Z3574⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z3825,(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,(R u21 Z1083 21),(R u101 Z1889 101),Z2887⟩,⟨⟨Z402,Z3997,Z402,Z402⟩,Z1226,Z2064,Z3198⟩,⟨⟨(R u79 Z660 79),Z4167,(R u79 Z660 79),(R u79 Z660 79)⟩,(R u85 Z1493 85),Z2425,Z3412⟩,⟨Z921,(R (R (R Z1632 u16 16) u28 28) u64 64),(R u37 (R u21 Z2720 21) 37),Z3618⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3875,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u21 Z1133 21),(R u37 Z1913 37),(R u57 Z2927 57)⟩,⟨⟨Z473,Z4046,Z473,Z473⟩,(R Z1309 u28 28),(R u106 Z2161 106),Z3251⟩,⟨Z722,Z1518,Z2537,Z3458⟩,⟨(R u27 Z944 27),Z1655,Z2778,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1015 u28 28) u52 52),(R Z1761 u100 100),Z2824⟩,⟨⟨(R Z193 u100 100),Z3922,(R Z193 u100 100),(R Z193 u100 100)⟩,Z1189,(R u101 Z1986 101),(R u108 Z3084 108)⟩,⟨⟨(R u106 Z505 106),Z4125,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1432,(R u101 Z2304 101),Z3308⟩,⟨(R u79 Z811 79),Z1545,(R (R Z2619 u52 52) u59 59),Z3542⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3787,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1062 85),(R Z1814 u100 100),Z2856⟩,⟨⟨(R u79 Z334 79),Z3944,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1214,Z2025,(R u121 Z3144 121)⟩,⟨⟨(R Z612 u75 75),Z4148,(R Z612 u75 75),(R Z612 u75 75)⟩,(R u21 Z1452 21),(R u106 Z2372 106),Z3327⟩,⟨Z894,(R u79 Z1587 79),Z2684,Z3579⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3829,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1105 85),(R u101 Z1894 101),Z2902⟩,⟨⟨(R u11 (R u1 Z408 1) 11),(R Z4012 u60 60),(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,Z1231,(R u121 (R u106 Z2093 106) 121),(R Z3206 u122 122)⟩,⟨Z690,Z1503,Z2429,Z3432⟩,⟨Z925,Z1637,(R u101 (R u85 Z2746 85) 101),Z3635⟩⟩,⟨⟨⟨Z158,Z3879,Z158,Z158⟩,(R u21 Z1143 21),(R u101 Z1935 101),(R u121 Z2936 121)⟩,⟨⟨(R Z484 u42 42),Z4069,(R Z484 u42 42),(R Z484 u42 42)⟩,(R (R Z1314 u28 28) u58 58),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3261⟩,⟨(R u79 Z754 79),Z1524,(R (R Z2562 u52 52) u58 58),Z3496⟩,⟨(R u27 Z956 27),(R u37 (R u1 Z1666 1) 37),Z2793,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3761,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1023,(R u36 Z1772 36),Z2832⟩,⟨⟨Z284,Z3927,Z284,Z284⟩,Z1194,(R u101 Z1996 101),(R u108 Z3098 108)⟩,⟨⟨(R u27 (R u11 Z520 11) 27),Z4129,(R u27 (R u11 Z520 11) 27),(R u27 (R u11 Z520 11) 27)⟩,Z1436,Z2325,Z3314⟩,⟨Z817,Z1550,Z2641,Z3550⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3810,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1069 85),(R u36 Z1825 36),Z2869⟩,⟨⟨Z345,Z3954,Z345,Z345⟩,Z1218,Z2031,Z3166⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z4153,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,Z1470,Z2379,Z3333⟩,⟨Z898,(R u79 Z1599 79),(R Z2694 u100 100),Z3598⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3833,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1109 85),(R u101 Z1901 101),Z2908⟩,⟨⟨(R u65 Z450 65),Z4024,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 Z1245 57),(R u121 Z2106 121),Z3211⟩,⟨(R Z697 u16 16),Z1510,(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3437⟩,⟨Z930,Z1645,Z2766,Z3649⟩⟩,⟨⟨⟨Z162,Z3883,Z162,Z162⟩,(R u85 Z1157 85),(R u101 Z1939 101),(R u121 Z2940 121)⟩,⟨⟨Z491,Z4073,Z491,Z491⟩,Z1325,(R u108 (R u106 Z2250 106) 108),Z3292⟩,⟨(R u79 Z766 79),Z1530,Z2579,Z3509⟩,⟨Z972,(R u101 (R u65 Z1692 65) 101),Z2797,Z3706⟩⟩⟩,⟨⟨⟨⟨Z35,Z3773,Z35,Z35⟩,Z1038,Z1782,Z2840⟩,⟨⟨Z288,Z3933,Z288,Z288⟩,Z1199,(R u101 Z2000 101),(R u57 Z3111 57)⟩,⟨⟨(R u27 (R u11 Z532 11) 27),Z4134,(R u27 (R u11 Z532 11) 27),(R u27 (R u11 Z532 11) 27)⟩,Z1440,Z2343,Z3318⟩,⟨(R u21 (R u1 Z836 1) 21),(R u27 Z1558 27),Z2645,Z3568⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3820,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1078 21),(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z2883 u64 64)⟩,⟨⟨(R Z379 u16 16),Z3982,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1222,(R Z2058 u100 100),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u79 Z648 79),Z4163,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u85 Z1482 85),(R u79 Z2418 79),Z3341⟩,⟨Z904,(R (R Z1628 u28 28) u64 64),(R Z2699 u100 100),Z3614⟩⟩,⟨⟨⟨Z149,Z3866,Z149,Z149⟩,Z1128,(R u37 Z1907 37),(R u57 Z2923 57)⟩,⟨⟨Z462,Z4032,Z462,Z462⟩,(R u121 Z1280 121),(R u108 (R u106 Z2147 106) 108),(R (R (R Z3234 u47 47) u59 59) u64 64)⟩,⟨Z718,Z1514,Z2488,Z3447⟩,⟨Z934,Z1650,Z2770,Z3654⟩⟩,⟨⟨⟨Z178,Z3895,Z178,Z178⟩,(R u85 Z1168 85),Z1958,(R u121 Z2944 121)⟩,⟨⟨Z497,Z4078,Z497,Z497⟩,(R Z1337 u122 122),(R u108 (R u106 Z2262 106) 108),Z3297⟩,⟨(R u79 Z774 79),Z1537,(R Z2591 u122 122),Z3515⟩,⟨(R Z988 u91 91),Z1712,Z2804,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3746,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1011 u28 28) u52 52),(R u106 Z1755 106),Z2814⟩,⟨⟨(R Z190 u100 100),Z3918,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1182,(R u37 Z1974 37),(R u121 Z3036 121)⟩,⟨⟨Z502,(R Z4097 u60 60),Z502,Z502⟩,(R u27 (R u11 Z1358 11) 27),(R u37 Z2285 37),Z3302⟩,⟨(R u79 Z806 79),Z1542,(R (R Z2615 u52 52) u59 59),Z3524⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3782,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1050 21),Z1811,Z2851⟩,⟨⟨(R Z296 u69 69),Z3938,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1205,Z2019,(R u121 Z3137 121)⟩,⟨⟨(R u108 Z609 108),(R Z4145 u60 60),(R u108 Z609 108),(R u108 Z609 108)⟩,(R Z1445 u91 91),(R u106 Z2362 106),Z3323⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1577 u15 15),Z2678,Z3575⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3826,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1085 21),(R u101 Z1890 101),Z2889⟩,⟨⟨Z403,Z3998,Z403,Z403⟩,Z1227,(R u57 Z2076 57),Z3199⟩,⟨(R Z669 u69 69),Z1496,(R u79 Z2426 79),Z3415⟩,⟨Z922,Z1633,(R u101 (R u85 Z2736 85) 101),Z3619⟩⟩,⟨⟨⟨Z155,Z3876,Z155,Z155⟩,(R u21 Z1140 21),(R u101 Z1932 101),(R u57 Z2928 57)⟩,⟨⟨Z476,(R Z4047 u60 60),Z476,Z476⟩,(R (R Z1310 u28 28) u58 58),(R (R u106 Z2168 106) u122 122),Z3258⟩,⟨Z723,Z1519,Z2541,Z3488⟩,⟨(R u27 Z945 27),Z1656,Z2790,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1017,Z1765,Z2826⟩,⟨⟨Z258,Z3923,Z258,Z258⟩,Z1190,(R u101 Z1987 101),(R u108 Z3088 108)⟩,⟨⟨Z506,Z4126,Z506,Z506⟩,Z1433,(R u101 Z2307 101),Z3309⟩,⟨(R u79 Z813 79),Z1546,Z2630,Z3545⟩⟩,⟨⟨⟨Z61,Z3789,Z61,Z61⟩,(R u85 Z1065 85),(R Z1815 u100 100),Z2858⟩,⟨⟨(R u79 Z335 79),Z3946,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1215,(R u36 Z2028 36),(R u121 Z3150 121)⟩,⟨⟨Z618,Z4150,Z618,Z618⟩,(R u21 Z1456 21),(R u106 Z2373 106),Z3328⟩,⟨Z895,Z1588,Z2686,Z3589⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1106 85),(R u101 Z1895 101),Z2903⟩,⟨⟨(R u11 (R u1 Z417 1) 11),Z4017,(R u11 (R u1 Z417 1) 11),(R u11 (R u1 Z417 1) 11)⟩,Z1235,(R u121 (R u106 Z2096 106) 121),(R Z3207 u122 122)⟩,⟨(R Z692 u16 16),Z1504,Z2435,Z3433⟩,⟨Z926,Z1639,Z2753,Z3641⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3880,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1144 21),(R u101 Z1936 101),(R u121 Z2937 121)⟩,⟨⟨Z486,Z4070,Z486,Z486⟩,Z1315,(R u108 Z2201 108),Z3262⟩,⟨(R u79 Z759 79),Z1525,(R (R Z2563 u52 52) u58 58),Z3500⟩,⟨Z959,(R u37 (R u1 Z1672 1) 37),Z2794,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3762,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1031,(R u36 Z1773 36),Z2837⟩,⟨⟨Z285,Z3930,Z285,Z285⟩,Z1195,(R u101 Z1997 101),(R Z3100 u122 122)⟩,⟨⟨(R u11 Z521 11),(R Z4130 u60 60),(R u11 Z521 11),(R u11 Z521 11)⟩,Z1437,Z2329,Z3315⟩,⟨Z820,Z1553,Z2642,Z3563⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3813,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 (R Z1075 u69 69) 85),(R (R (R u36 Z1839 36) u44 44) u52 52),Z2875⟩,⟨⟨(R u79 Z346 79),Z3957,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1219,Z2047,Z3178⟩,⟨⟨(R (R Z644 u5 5) u15 15),(R Z4156 u60 60),(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,(R u85 Z1475 85),Z2411,Z3337⟩,⟨Z899,(R Z1601 u91 91),(R Z2696 u100 100),Z3602⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3835,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1110 85),(R u101 (R Z1904 u69 69) 101),Z2909⟩,⟨⟨(R Z455 u75 75),Z4027,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u57 (R u27 Z1248 27) 57),(R u121 Z2109 121),Z3226⟩,⟨Z698,Z1511,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3439⟩,⟨Z931,Z1646,Z2767,Z3651⟩⟩,⟨⟨⟨Z172,Z3884,Z172,Z172⟩,(R u85 Z1159 85),(R u101 Z1940 101),(R u121 Z2941 121)⟩,⟨⟨(R u106 Z492 106),Z4075,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1326,(R u108 (R u106 Z2252 106) 108),Z3294⟩,⟨(R u79 (R Z771 u75 75) 79),Z1532,Z2586,Z3510⟩,⟨Z981,(R u101 (R u65 Z1698 65) 101),Z2798,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3775,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1039,Z1791,Z2841⟩,⟨⟨Z289,Z3934,Z289,Z289⟩,Z1200,Z2009,(R u57 Z3112 57)⟩,⟨⟨Z565,Z4137,Z565,Z565⟩,(R Z1441 u91 91),Z2344,Z3319⟩,⟨(R u21 (R u1 Z842 1) 21),(R u27 Z1560 27),Z2646,Z3569⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3821,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1079 21),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z382,Z3984,Z382,Z382⟩,Z1223,(R Z2059 u100 100),(R Z3183 u58 58)⟩,⟨⟨Z651,Z4164,Z651,Z651⟩,(R u85 Z1487 85),Z2420,Z3352⟩,⟨Z906,(R (R (R Z1629 u16 16) u28 28) u64 64),(R u37 (R u21 Z2710 21) 37),Z3615⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3868,(R u36 Z150 36),(R u36 Z150 36)⟩,Z1129,(R u37 Z1908 37),(R u57 Z2924 57)⟩,⟨⟨Z465,Z4033,Z465,Z465⟩,(R Z1282 u91 91),(R u108 (R u106 Z2154 106) 108),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨Z719,Z1515,(R u57 Z2490 57),Z3449⟩,⟨Z936,Z1651,Z2771,Z3656⟩⟩,⟨⟨⟨Z179,Z3900,Z179,Z179⟩,(R u85 Z1169 85),(R u37 Z1959 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u106 Z498 106),Z4083,(R u106 Z498 106),(R u106 Z498 106)⟩,(R Z1338 u122 122),(R u108 (R u106 Z2265 106) 108),Z3298⟩,⟨(R u79 (R Z775 u75 75) 79),Z1538,(R Z2592 u122 122),Z3517⟩,⟨Z989,(R u36 Z1724 36),Z2806,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3747,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1013 u28 28) u52 52),(R u106 Z1756 106),Z2815⟩,⟨⟨(R Z191 u100 100),Z3920,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1187,(R Z1983 u47 47),(R u121 Z3037 121)⟩,⟨⟨(R u106 Z503 106),(R Z4098 u60 60),(R u106 Z503 106),(R u106 Z503 106)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u37 Z2296 37),Z3303⟩,⟨(R u79 Z808 79),Z1543,(R (R Z2616 u52 52) u59 59),Z3525⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3783,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 (R Z1059 u5 5) 21),(R Z1812 u100 100),Z2852⟩,⟨⟨(R Z298 u69 69),Z3939,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1206,(R u36 Z2022 36),(R u121 Z3138 121)⟩,⟨⟨(R u108 Z610 108),Z4146,(R u108 Z610 108),(R u108 Z610 108)⟩,Z1447,Z2365,Z3325⟩,⟨(R u85 (R u65 Z875 65) 85),(R u79 Z1582 79),Z2680,Z3577⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z3827,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,(R u85 Z1103 85),(R u101 Z1891 101),Z2890⟩,⟨⟨Z404,Z4008,Z404,Z404⟩,Z1228,(R u57 Z2080 57),Z3204⟩,⟨Z671,Z1500,(R u79 Z2427 79),Z3417⟩,⟨Z923,Z1635,(R u101 (R u85 Z2742 85) 101),Z3620⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3877,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u21 Z1141 21),(R u101 Z1933 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z481 u42 42),Z4049,(R Z481 u42 42),(R Z481 u42 42)⟩,(R (R Z1311 u28 28) u58 58),Z2170,Z3259⟩,⟨(R u79 Z752 79),Z1520,Z2551,Z3491⟩,⟨Z946,Z1657,Z2791,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1018,(R u36 Z1770 36),Z2829⟩,⟨⟨(R Z270 u5 5),Z3925,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1191,(R u101 Z1988 101),(R u108 Z3095 108)⟩,⟨⟨(R u27 (R u11 Z515 11) 27),Z4127,(R u27 (R u11 Z515 11) 27),(R u27 (R u11 Z515 11) 27)⟩,Z1434,(R u101 Z2311 101),Z3311⟩,⟨Z814,Z1547,Z2636,Z3546⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3791,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1066 85),(R u36 Z1819 36),Z2859⟩,⟨⟨(R u79 Z343 79),Z3948,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1216,(R u36 Z2029 36),Z3155⟩,⟨⟨Z625,(R Z4151 u60 60),Z625,Z625⟩,(R u21 Z1461 21),(R u106 Z2374 106),Z3330⟩,⟨Z896,(R u79 Z1589 79),Z2688,Z3591⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3831,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1107 85),(R u101 Z1896 101),Z2906⟩,⟨⟨(R u65 Z440 65),Z4019,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u57 (R u27 Z1239 27) 57),(R u121 (R u106 Z2100 106) 121),(R Z3209 u122 122)⟩,⟨(R Z694 u16 16),Z1506,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3434⟩,⟨Z927,Z1643,Z2764,Z3644⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3881,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1154,(R u101 Z1937 101),(R u121 Z2938 121)⟩,⟨⟨Z488,Z4071,Z488,Z488⟩,Z1316,(R u108 Z2204 108),Z3263⟩,⟨(R u79 Z760 79),Z1527,(R (R Z2565 u52 52) u58 58),Z3505⟩,⟨Z968,(R u37 (R u1 Z1677 1) 37),Z2795,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1036,(R u36 Z1774 36),Z2838⟩,⟨⟨Z286,Z3931,Z286,Z286⟩,Z1196,(R u101 Z1998 101),Z3105⟩,⟨⟨(R u27 (R u11 Z522 11) 27),Z4131,(R u27 (R u11 Z522 11) 27),(R u27 (R u11 Z522 11) 27)⟩,Z1438,Z2332,Z3316⟩,⟨Z822,(R u27 Z1554 27),Z2643,Z3564⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3816,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1076,(R (R u36 Z1840 36) u44 44),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z353,(R Z3958 u60 60),Z353,Z353⟩,Z1220,Z2051,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u79 Z645 79),(R Z4157 u60 60),(R u79 Z645 79),(R u79 Z645 79)⟩,(R u85 Z1478 85),Z2414,Z3338⟩,⟨Z901,Z1606,(R Z2697 u100 100),Z3610⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3854,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u85 Z1111 85),Z1905,Z2910⟩,⟨⟨Z459,Z4030,Z459,Z459⟩,(R u121 Z1268 121),(R u108 (R u106 Z2144 106) 108),(R (R (R Z3232 u47 47) u59 59) u64 64)⟩,⟨Z705,Z1512,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3445⟩,⟨Z932,Z1647,Z2768,Z3652⟩⟩,⟨⟨⟨Z173,Z3885,Z173,Z173⟩,(R u85 Z1166 85),(R u101 Z1941 101),(R u121 Z2942 121)⟩,⟨⟨(R u106 Z495 106),(R Z4076 u60 60),(R u106 Z495 106),(R u106 Z495 106)⟩,Z1331,(R u108 (R u106 Z2253 106) 108),Z3295⟩,⟨(R u79 (R Z772 u75 75) 79),Z1533,(R Z2588 u122 122),Z3512⟩,⟨(R Z983 u91 91),(R u101 (R u65 Z1703 65) 101),Z2802,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3776,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1040,Z1808,Z2842⟩,⟨⟨Z290,Z3935,Z290,Z290⟩,Z1201,Z2011,(R u57 Z3117 57)⟩,⟨⟨(R u11 Z567 11),(R Z4138 u60 60),(R u11 Z567 11),(R u11 Z567 11)⟩,(R Z1442 u91 91),Z2345,Z3320⟩,⟨(R u21 (R u1 Z849 1) 21),Z1562,Z2674,Z3570⟩⟩,⟨⟨⟨Z87,Z3823,Z87,Z87⟩,(R u21 Z1080 21),(R u37 Z1879 37),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z400,Z3989,Z400,Z400⟩,Z1224,(R Z2062 u100 100),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u79 Z656 79),(R Z4165 u60 60),(R u79 Z656 79),(R u79 Z656 79)⟩,(R u85 Z1488 85),(R u79 Z2421 79),Z3378⟩,⟨Z908,(R (R Z1630 u16 16) u64 64),(R u37 (R u21 Z2716 21) 37),Z3616⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3873,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1130 21),(R u37 Z1910 37),(R u57 Z2925 57)⟩,⟨⟨Z470,Z4040,Z470,Z470⟩,Z1288,(R u108 (R u106 Z2156 106) 108),Z3240⟩,⟨Z720,Z1516,Z2511,Z3452⟩,⟨(R u27 Z941 27),Z1653,Z2776,Z3658⟩⟩,⟨⟨⟨Z181,Z3908,Z181,Z181⟩,(R u85 Z1170 85),(R u37 Z1961 37),(R u121 Z3026 121)⟩,⟨⟨Z499,Z4084,Z499,Z499⟩,(R Z1339 u122 122),(R u108 Z2268 108),Z3299⟩,⟨(R u79 (R Z776 u75 75) 79),Z1539,(R Z2593 u122 122),Z3519⟩,⟨Z990,(R u36 Z1725 36),Z2811,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3749,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1014 u28 28) u52 52),(R u106 Z1758 106),Z2823⟩,⟨⟨(R Z192 u100 100),Z3921,(R Z192 u100 100),(R Z192 u100 100)⟩,Z1188,(R u101 Z1985 101),(R u121 Z3039 121)⟩,⟨⟨(R u106 Z504 106),Z4124,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1431,(R Z2299 u47 47),Z3305⟩,⟨(R u79 Z809 79),Z1544,(R (R Z2618 u52 52) u59 59),Z3540⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3784,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1060 85),(R Z1813 u100 100),Z2855⟩,⟨⟨(R u79 Z331 79),Z3942,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1213,(R u36 Z2023 36),(R u121 Z3143 121)⟩,⟨⟨(R u108 Z611 108),Z4147,(R u108 Z611 108),(R u108 Z611 108)⟩,(R u21 Z1449 21),(R u106 Z2367 106),Z3326⟩,⟨Z883,Z1583,Z2682,Z3578⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z3828,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,(R u85 Z1104 85),(R u101 Z1892 101),Z2892⟩,⟨⟨Z405,(R Z4011 u60 60),Z405,Z405⟩,Z1229,(R Z2086 u42 42),(R Z3205 u122 122)⟩,⟨Z688,Z1501,(R u79 Z2428 79),Z3418⟩,⟨Z924,Z1636,(R u101 (R u85 Z2745 85) 101),Z3632⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3878,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u21 Z1142 21),(R u101 Z1934 101),(R u121 Z2935 121)⟩,⟨⟨(R Z482 u42 42),Z4065,(R Z482 u42 42),(R Z482 u42 42)⟩,(R (R Z1312 u28 28) u58 58),(R u11 Z2185 11),Z3260⟩,⟨(R u79 Z753 79),Z1521,Z2560,Z3495⟩,⟨(R u27 Z954 27),Z1658,Z2792,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1020,(R u36 Z1771 36),Z2830⟩,⟨⟨(R Z271 u5 5),Z3926,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1193,(R u101 Z1995 101),(R u108 Z3097 108)⟩,⟨⟨(R u11 Z516 11),Z4128,(R u11 Z516 11),(R u11 Z516 11)⟩,Z1435,(R u101 Z2317 101),Z3313⟩,⟨Z815,Z1548,Z2639,Z3547⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3792,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1068 85),(R u36 Z1822 36),Z2863⟩,⟨⟨(R u79 Z344 79),Z3951,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1217,(R u36 Z2030 36),Z3158⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z4152,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,(R u21 Z1467 21),Z2375,Z3331⟩,⟨Z897,(R u79 Z1595 79),Z2691,Z3593⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3832,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1108 85),(R u101 Z1898 101),Z2907⟩,⟨⟨(R u65 Z449 65),Z4021,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u57 Z1242 57),(R u121 Z2102 121),(R Z3210 u122 122)⟩,⟨(R Z695 u16 16),Z1507,(R (R (R Z2457 u16 16) u44 44) u47 47),Z3436⟩,⟨Z929,Z1644,Z2765,Z3645⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3882,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u85 Z1156 85),(R u101 Z1938 101),(R u121 Z2939 121)⟩,⟨⟨(R u106 Z489 106),Z4072,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1319,(R Z2222 u75 75),Z3291⟩,⟨(R u79 Z764 79),Z1529,(R (R Z2567 u52 52) u58 58),Z3508⟩,⟨Z969,(R u37 (R u1 Z1678 1) 37),Z2796,Z3703⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3764,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1037,(R u36 Z1775 36),Z2839⟩,⟨⟨Z287,Z3932,Z287,Z287⟩,Z1197,(R u101 Z1999 101),(R u57 Z3106 57)⟩,⟨⟨(R u27 (R u11 Z528 11) 27),Z4132,(R u27 (R u11 Z528 11) 27),(R u27 (R u11 Z528 11) 27)⟩,Z1439,Z2333,Z3317⟩,⟨Z829,Z1557,Z2644,Z3566⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3817,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1077 21),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z378 u16 16),Z3960,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1221,Z2053,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u79 Z647 79),(R Z4162 u60 60),(R u79 Z647 79),(R u79 Z647 79)⟩,(R u85 Z1481 85),(R u79 Z2417 79),Z3339⟩,⟨Z903,Z1608,(R Z2698 u100 100),Z3613⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,(R u85 Z1112 85),(R u37 Z1906 37),Z2911⟩,⟨⟨Z460,(R Z4031 u60 60),Z460,Z460⟩,(R u121 Z1271 121),(R u108 (R u106 Z2145 106) 108),(R (R Z3233 u59 59) u64 64)⟩,⟨Z706,Z1513,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3446⟩,⟨Z933,Z1648,Z2769,Z3653⟩⟩,⟨⟨⟨Z175,Z3886,Z175,Z175⟩,(R u85 Z1167 85),Z1957,(R u121 Z2943 121)⟩,⟨⟨Z496,Z4077,Z496,Z496⟩,(R Z1336 u122 122),(R u108 (R u106 Z2261 106) 108),Z3296⟩,⟨(R u79 (R Z773 u75 75) 79),Z1536,(R Z2589 u122 122),Z3514⟩,⟨(R Z984 u91 91),(R u101 (R u65 Z1704 65) 101),Z2803,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3778,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1041,Z1809,Z2849⟩,⟨⟨Z291,Z3936,Z291,Z291⟩,Z1202,(R u36 Z2016 36),(R u57 Z3118 57)⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4140,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,(R Z1443 u91 91),(R Z2354 u42 42),Z3321⟩,⟨(R u85 (R u65 Z862 65) 85),(R u27 Z1566 27),Z2675,Z3572⟩⟩,⟨⟨⟨Z88,Z3824,Z88,Z88⟩,(R u21 Z1081 21),(R u37 (R Z1888 u5 5) 37),Z2886⟩,⟨⟨Z401,Z3992,Z401,Z401⟩,Z1225,(R Z2063 u100 100),Z3193⟩,⟨⟨(R u79 Z657 79),(R Z4166 u60 60),(R u79 Z657 79),(R u79 Z657 79)⟩,(R u85 Z1490 85),(R u79 Z2424 79),Z3397⟩,⟨Z920,(R (R (R Z1631 u16 16) u28 28) u64 64),(R u37 (R u21 Z2719 21) 37),Z3617⟩⟩,⟨⟨⟨Z153,Z3874,Z153,Z153⟩,(R u21 Z1131 21),(R u37 Z1911 37),(R u57 Z2926 57)⟩,⟨⟨Z471,Z4043,Z471,Z471⟩,Z1305,(R u108 (R u106 Z2158 106) 108),Z3241⟩,⟨Z721,Z1517,(R u121 Z2516 121),Z3456⟩,⟨Z943,Z1654,Z2777,Z3660⟩⟩,⟨⟨⟨Z184,Z3914,Z184,Z184⟩,(R u85 Z1171 85),(R u37 Z1970 37),(R u121 Z3027 121)⟩,⟨⟨(R u106 Z500 106),Z4089,(R u106 Z500 106),(R u106 Z500 106)⟩,(R Z1340 u122 122),(R u108 (R Z2274 u100 100) 108),Z3300⟩,⟨(R u79 Z804 79),Z1540,Z2594,Z3521⟩,⟨Z995,(R u36 Z1728 36),Z2812,Z3735⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
