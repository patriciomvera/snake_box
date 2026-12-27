import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s2752634 : Store4 := (node (node (node (node (node (lf 57349) (lf 434227) (lf 9076798002144061472918) (lf 2072801)) (node (lf 1207006484530069517) (lf 1564735) (lf 17114587351) (lf 3277117)) (node (lf 119859250946194) (lf 127007486189767) (lf 15638257893) (lf 3244399)) (node (lf 8560118009301034123428) (lf 14027448519) (lf 2023635) (lf 138552693194836))) (node (node (lf 2508919334607006007301) (lf 103916265447589) (lf 6241869907) (lf 3178761)) (node (lf 7674638256168252833928) (lf 35738356260897) (lf 15504023779) (lf 3227975)) (node (lf 29139809902597) (lf 44535120453641) (lf 16712016041) (lf 1376296)) (node (lf 4094009381) (lf 14027448521) (lf 16443547829) (lf 139653412798566))) (node (node (lf 4764917767) (lf 136902151184565) (lf 68725718605909) (lf 3195163)) (node (lf 3556941843) (lf 55531042086981) (lf 9003056068993060733092) (lf 3162451)) (node (lf 125906229436549) (lf 8560262138234951729288) (lf 69826438291503) (lf 117659019165736)) (node (lf 4228243495) (lf 14698586323) (lf 8523833403) (lf 4228243495))) (node (node (lf 40134925950983) (lf 35738222026805) (lf 69825498701911) (lf 3326247)) (node (lf 712727) (lf 1026937276964839556) (lf 8781695141208057757862) (lf 3342687)) (node (lf 95668787273862) (lf 6241755149) (lf 1908945) (lf 126456722931776)) (node (lf 26941055115281) (lf 8117540287063797563540) (lf 9335178535360133824700) (lf 26941055115281)))) (node (node (node (lf 1106053) (lf 417811) (lf 136903762043093) (lf 2040001)) (node (lf 1216014783430647814) (lf 8523358271) (lf 53332690051105) (lf 3244351)) (node (lf 855771900466610318) (lf 127007083520135) (lf 16712016103) (lf 3342703)) (node (lf 385069) (lf 13893165199) (lf 2056371) (lf 126458199326806))) (node (node (lf 10000375941) (lf 9002857885867424759956) (lf 8255168603) (lf 3195149)) (node (lf 5570207763) (lf 35738289143840) (lf 59930162520101) (lf 3162443)) (node (lf 55528894341157) (lf 360328107062231048) (lf 68726792429645) (lf 1736788)) (node (lf 11879686309) (lf 14027432081) (lf 16712130775) (lf 11879686309))) (node (node (lf 11208302727) (lf 1531963) (lf 68725718556749) (lf 3211553)) (node (lf 5704425477) (lf 11953940565911115702276) (lf 61029808365639) (lf 3293523)) (node (lf 3154452519) (lf 745549) (lf 17114718439) (lf 138549740404776)) (node (lf 7449600047) (lf 14698569875) (lf 17114816699) (lf 7449600047))) (node (node (lf 2751602697) (lf 68723839311925) (lf 12913153249393756520526) (lf 3260715)) (node (lf 14429642887) (lf 43435608825863) (lf 1908841) (lf 3309923)) (node (lf 22542605918217) (lf 15906480325) (lf 1007667) (lf 116561655005256)) (node (lf 11215908654132681342992) (lf 9003002018649834291348) (lf 69827176546398) (lf 11215908654132681342992)))) (node (node (node (lf 1089541) (lf 33538661720085) (lf 123709622493385) (lf 3187075)) (node (lf 44533509398537) (lf 11732696719620923932718) (lf 53332622934048) (lf 3178821)) (node (lf 6509830161) (lf 127008023044231) (lf 136904835915945) (lf 3342715)) (node (lf 1433773) (lf 53331750412305) (lf 9224480056518695862450) (lf 126458870415456))) (node (node (lf 13221666949) (lf 4228276247) (lf 16846135515) (lf 3211535)) (node (lf 3025491222364862709779) (lf 7121298999747529801888) (lf 486445941139456068) (lf 3293515)) (node (lf 10773348927599370608644) (lf 114912455614661) (lf 1639378441399271468) (lf 1884262)) (node (lf 15906218149) (lf 5839167571) (lf 2039929) (lf 15906218149))) (node (node (lf 11208417415) (lf 4228341811) (lf 139103053766869) (lf 3227941)) (node (lf 117110136283283) (lf 125908377215173) (lf 495453140528414758) (lf 3277149)) (node (lf 56627600613383) (lf 1794255) (lf 140203773452495) (lf 125356405981236)) (node (lf 12819226791) (lf 51132995510293) (lf 68727732019293) (lf 12819226791))) (node (node (lf 79791760605864921497911300) (lf 11658900736126696767532) (lf 123710025195735) (lf 3211569)) (node (lf 2214764553) (lf 56630687948871) (lf 66527500755017) (lf 3342697)) (node (lf 57727112241161) (lf 8707854109071898083468) (lf 67076786634802) (lf 126457259802696)) (node (lf 11879702673) (lf 51682885648406) (lf 9408965512754617893054) (lf 11879702673)))) (node (node (node (lf 1409392645) (lf 32988905898004) (lf 1117015867454570696) (lf 3260675)) (node (lf 2951695233922430500872) (lf 17114325179) (lf 8302034753247350751392) (lf 3293509)) (node (lf 12953329809) (lf 1646665) (lf 15638241449) (lf 123154966773776)) (node (lf 1417261) (lf 53331750363153) (lf 16980549861) (lf 126459138850916))) (node (node (lf 2617319431) (lf 4161159190) (lf 9224371956933029675162) (lf 3195157)) (node (lf 14161191059) (lf 42336097181701) (lf 130307497435301) (lf 3244369)) (node (lf 99517145063557) (lf 119310502109321) (lf 15906480301) (lf 98967321215016)) (node (lf 3288719399) (lf 5839151123) (lf 8523849851) (lf 3288719399))) (node (node (lf 1122313) (lf 16845873339) (lf 1826911) (lf 3162407)) (node (lf 188435) (lf 125907840311429) (lf 127008828350631) (lf 3211615)) (node (lf 10847144907794660253702) (lf 7315529805) (lf 1958097) (lf 116561118134336)) (node (lf 35737416622121) (lf 50583239688212) (lf 68727664902204) (lf 35737416622121))) (node (node (lf 110510650499205) (lf 106115557138605) (lf 140202699612375) (lf 3326257)) (node (lf 2147647496) (lf 12027736546106405347334) (lf 66527500738601) (lf 3309933)) (node (lf 468396903785332744) (lf 6375989319) (lf 2007251) (lf 123159530176596)) (node (lf 12953460905) (lf 9076798002144061571270) (lf 2089209) (lf 12953460905))))) (node (node (node (node (lf 155653) (lf 3959857203) (lf 9076798001593970114710) (lf 2072769)) (node (lf 1207006484530044932) (lf 4362592315) (lf 17114587343) (lf 3309885)) (node (lf 10805797015) (lf 113812943986823) (lf 136904835916005) (lf 3260783)) (node (lf 8560081976655523119240) (lf 14966989007) (lf 2023603) (lf 139652204838996))) (node (node (lf 10000343173) (lf 101716973625493) (lf 8255152219) (lf 3227913)) (node (lf 1543675923) (lf 35738356162593) (lf 15436906723) (lf 3260743)) (node (lf 55528894308389) (lf 57729796874309) (lf 15638012073) (lf 1474612)) (node (lf 3020201997) (lf 14027448465) (lf 16443416757) (lf 138555109113976))) (node (node (lf 4765048839) (lf 136901614280873) (lf 53332555767885) (lf 3244315)) (node (lf 5704425491) (lf 55531042021381) (lf 9003074085041038983332) (lf 3195219)) (node (lf 810742502202318980) (lf 8560262142083443769480) (lf 1648386740300070958) (lf 123156577386536)) (node (lf 3154436111) (lf 14295916691) (lf 8255135803) (lf 3154436111))) (node (node (lf 1140924421) (lf 68723839311931) (lf 69825498701903) (lf 3162411)) (node (lf 5838659603) (lf 1630279) (lf 9076843046387410583718) (lf 3162467)) (node (lf 126455515504774) (lf 14027432133) (lf 1071986469257216176) (lf 136352327729216)) (node (lf 35737416605713) (lf 9003002018649834406036) (lf 2089087) (lf 35737416605713)))) (node (node (node (lf 1204357) (lf 12550840499) (lf 123709622509769) (lf 1843393)) (node (lf 9731956871) (lf 69823350956079) (lf 53332689952801) (lf 3277119)) (node (lf 999887088542466190) (lf 127008023109831) (lf 15638257865) (lf 3252619)) (node (lf 483373) (lf 8781650092566125265038) (lf 1859795) (lf 138552827412566))) (node (node (lf 11074117765) (lf 9002839869819446395028) (lf 4501428942933745877018) (lf 3244301)) (node (lf 1812127763) (lf 35738289045536) (lf 55531981545509) (lf 3195211)) (node (lf 55528357404677) (lf 468414498119122952) (lf 68726792429613) (lf 1753174)) (node (lf 12685025453) (lf 15101206729) (lf 17114783975) (lf 12685025453))) (node (node (lf 13355786375) (lf 4228358203) (lf 12839366271999406669900) (lf 3293473)) (node (lf 5704687637) (lf 117111747322053) (lf 56631493189671) (lf 3342675)) (node (lf 56628003282983) (lf 745551) (lf 16040911055) (lf 139649252048936)) (node (lf 4058562945784431820814) (lf 1744981) (lf 16846119099) (lf 4058562945784431820814))) (node (node (lf 4899086345) (lf 68723839311917) (lf 12913288357932669026382) (lf 3309867)) (node (lf 2214780949) (lf 56630687899719) (lf 66527500755045) (lf 3342691)) (node (lf 57727112241189) (lf 13758931085) (lf 811091) (lf 117661166649416)) (node (lf 97318524493969) (lf 1761367) (lf 69827176546366) (lf 97318524493969)))) (node (node (node (lf 1409359877) (lf 32988906012708) (lf 136904298930389) (lf 3195139)) (node (lf 44533509529617) (lf 12953575611) (lf 53332622835744) (lf 3195205)) (node (lf 6510092321) (lf 963883583378350214) (lf 128108608430249) (lf 1179664)) (node (lf 1532077) (lf 53331750395977) (lf 16712114405) (lf 136354475212896))) (node (node (lf 13221798021) (lf 3422871575) (lf 14832853147) (lf 3244303)) (node (lf 10134659219) (lf 1613893) (lf 486445941139456036) (lf 3342667)) (node (lf 99517413531813) (lf 119310502125765) (lf 16980484325) (lf 2031736)) (node (lf 15906218125) (lf 6107603027) (lf 16711884985) (lf 15906218125))) (node (node (lf 13355901063) (lf 4228341787) (lf 123709890928845) (lf 3260709)) (node (lf 117110136283269) (lf 117111478853765) (lf 468430992672604198) (lf 3293533)) (node (lf 3154436103) (lf 14631420108) (lf 140203773452463) (lf 138550545711156)) (node (lf 11745419407) (lf 50583239802948) (lf 68727731888189) (lf 11745419407))) (node (node (lf 92918464454791) (lf 11658900734477227950124) (lf 123710025162959) (lf 3244337)) (node (lf 2147663892) (lf 47834057990151) (lf 66527500754985) (lf 3178861)) (node (lf 26940786647049) (lf 5436465223) (lf 2023669) (lf 138551887888456)) (node (lf 11879686313) (lf 47834259308566) (lf 2089213) (lf 11879686313)))) (node (node (node (lf 2483200005) (lf 103916265447603) (lf 1117015867454554312) (lf 3293443)) (node (lf 6493974569610265067656) (lf 17114325167) (lf 1859683) (lf 3342661)) (node (lf 1351717) (lf 44535120453701) (lf 136904835899561) (lf 125353990062096)) (node (lf 3288703013) (lf 12396576851988690042896) (lf 16980549845) (lf 138553766936676))) (node (node (lf 4764803079) (lf 3355754518) (lf 1810525) (lf 3227925)) (node (lf 10403111059) (lf 55531042054213) (lf 9003074085041039229124) (lf 3260753)) (node (lf 125906229469349) (lf 8560262142083443769540) (lf 1135037413527748780) (lf 105564391079976)) (node (lf 4228259887) (lf 6107586579) (lf 8389615707) (lf 4228259887))) (node (node (lf 1140924423) (lf 12550824091) (lf 53332690034775) (lf 3211559)) (node (lf 5838659603) (lf 125908377182341) (lf 131407143297191) (lf 3244383)) (node (lf 96218610196615) (lf 6241755205) (lf 1941737) (lf 117660629778496)) (node (lf 26941189333009) (lf 119311307415701) (lf 68727664771132) (lf 26941189333009))) (node (node (lf 110512261111941) (lf 139101174472885) (lf 14967070935) (lf 3178813)) (node (lf 155035032051730) (lf 12027736550504451858438) (lf 57731139051561) (lf 3342701)) (node (lf 468400752277372936) (lf 7449731143) (lf 2007219) (lf 125358553464916)) (node (lf 11879653521) (lf 8191327264458147414166) (lf 2089185) (lf 11879653521))))) (node (node (node (node (lf 155655) (lf 3557187603) (lf 123709622509781) (lf 16980385985)) (node (lf 112161729912964) (lf 69823350956091) (lf 1843297) (lf 3162431)) (node (lf 10805764239) (lf 127008023060679) (lf 128108608659657) (lf 3285391)) (node (lf 8560118005452542083208) (lf 14966972615) (lf 2056419) (lf 123159664394326))) (node (node (lf 11074084997) (lf 6936804533563976614036) (lf 6241869851) (lf 3326217)) (node (lf 1812111379) (lf 35738221944865) (lf 1876069) (lf 3293511)) (node (lf 55528088969221) (lf 44535120437257) (lf 136904835670185) (lf 1572928)) (node (lf 7315234853) (lf 123709085556937) (lf 17114800375) (lf 139654620758136))) (node (node (lf 9597689991) (lf 136352328261812) (lf 68725987057749) (lf 3293467)) (node (lf 46732801122323) (lf 11953868503918762827780) (lf 1892455) (lf 3227987)) (node (lf 1026915284316102788) (lf 8560262142083443753096) (lf 1648378493358686254) (lf 125355600674856)) (node (lf 7449468967) (lf 14698602707) (lf 13946306041455445753914) (lf 7449468967))) (node (node (lf 2751537157) (lf 68723570860085) (lf 69825364451415) (lf 3195179)) (node (lf 5838659591) (lf 47834058006599) (lf 9076870068535266164902) (lf 3195235)) (node (lf 1384489) (lf 14832771277) (lf 1007715) (lf 138551351017536)) (node (lf 35737416572945) (lf 9002984002601856041108) (lf 69827243532351) (lf 35737416572945)))) (node (node (node (lf 1204359) (lf 12148170899) (lf 136904298930391) (lf 1144052860462039232)) (node (lf 11745239183) (lf 8523341883) (lf 53332555735073) (lf 3309887)) (node (lf 1318945) (lf 118211393151111) (lf 15638257833) (lf 3187075)) (node (lf 483375) (lf 1712209) (lf 1859763) (lf 139652339056726))) (node (node (lf 13221601413) (lf 9002857884217955877012) (lf 14967087323) (lf 3260685)) (node (lf 3422740499) (lf 35738154827808) (lf 59930430971973) (lf 3244363)) (node (lf 55528894275589) (lf 468418346611163144) (lf 59930162339885) (lf 1835104)) (node (lf 12684992677) (lf 14027399313) (lf 17114783959) (lf 12684992677))) (node (node (lf 11208351879) (lf 4094124083) (lf 12839492372788973043788) (lf 3178789)) (node (lf 46732801122309) (lf 125907840344261) (lf 61029808136231) (lf 3178845)) (node (lf 2751782919) (lf 181425459019852) (lf 16040911023) (lf 105565196386356)) (node (lf 11879702695) (lf 51132995624981) (lf 1144052860663316666) (lf 11879702695))) (node (node (lf 40134926016521) (lf 68723570810925) (lf 12913288357932668993614) (lf 3326251)) (node (lf 1543675913) (lf 47833655336967) (lf 57731273498697) (lf 3211625)) (node (lf 26940786663433) (lf 14832738445) (lf 811059) (lf 123158724870216)) (node (lf 11879702697) (lf 52232641372183) (lf 69827176415294) (lf 11879702697)))) (node (node (node (lf 2483101701) (lf 32988906012692) (lf 136903762026697) (lf 3227907)) (node (lf 1771031555610981269512) (lf 12953575599) (lf 53332488618016) (lf 3227973)) (node (lf 53330676293649) (lf 1035941177416278150) (lf 16712016101) (lf 116557896908816)) (node (lf 1532079) (lf 44535388905489) (lf 16712114389) (lf 138553498501216))) (node (node (lf 1105927) (lf 4228177943) (lf 16846151899) (lf 3326223)) (node (lf 10403094675) (lf 46734412161093) (lf 468429893160960036) (lf 3178833)) (node (lf 95119098552453) (lf 119311039013063) (lf 15906676941) (lf 2064508)) (node (lf 8707709976289488437388) (lf 5704933395) (lf 9187586568371679461560) (lf 8707709976289488437388))) (node (node (lf 13356032135) (lf 8254906427) (lf 139103053717709) (lf 3309861)) (node (lf 98966046916740) (lf 125907571875973) (lf 495453140528185382) (lf 3342685)) (node (lf 6912598055) (lf 5436448837) (lf 1144045712428351662) (lf 139650057355316)) (node (lf 16040452263) (lf 50583239802900) (lf 68726792364093) (lf 16040452263))) (node (node (lf 110510650499207) (lf 106115557187765) (lf 15101321431) (lf 3260721)) (node (lf 1476558856) (lf 56630687883271) (lf 57731273269289) (lf 3195245)) (node (lf 216195324652584968) (lf 6376005711) (lf 2056437) (lf 139651399532616)) (node (lf 106114751766673) (lf 51682885550102) (lf 17114833121) (lf 106114751766673)))) (node (node (node (lf 4630683653) (lf 101716973740197) (lf 1794139) (lf 3326211)) (node (lf 7674638247921714299016) (lf 1581121) (lf 6913040483) (lf 3162439)) (node (lf 29140078370853) (lf 57729259987013) (lf 128108474212521) (lf 126453501706256)) (node (lf 4094042157) (lf 12396644407632502292496) (lf 16980549813) (lf 139653278580836))) (node (node (lf 1543626759) (lf 4161060886) (lf 53332555817045) (lf 3277077)) (node (lf 7748434236364146507923) (lf 46734143692805) (lf 9003074085041039229092) (lf 3293521)) (node (lf 125905424130181) (lf 7969930299079227113608) (lf 1957999) (lf 109962437656616)) (node (lf 3288719375) (lf 12470404365078758055954) (lf 8389615675) (lf 3288719375))) (node (node (lf 2751537159) (lf 16845856923) (lf 69825498701915) (lf 3227943)) (node (lf 188423) (lf 954875284611965060) (lf 9076870068535266394310) (lf 3293535)) (node (lf 127005338443943) (lf 7315497029) (lf 1941713) (lf 123158187999296)) (node (lf 35737416622097) (lf 121510330671253) (lf 563017030879117372) (lf 35737416622097))) (node (node (lf 110512261177481) (lf 139100905971885) (lf 17114587355) (lf 3195197)) (node (lf 155037179535378) (lf 12027736550504854511622) (lf 66527500509225) (lf 3162479)) (node (lf 468400752277356552) (lf 7449862223) (lf 2056439) (lf 126458065109076)) (node (lf 12953460881) (lf 9076798002144061571222) (lf 2089153) (lf 12953460881))))) (node (node (node (node (lf 141838207991812) (lf 483379) (lf 119311441764553) (lf 2040033)) (node (lf 1215997189231337478) (lf 4362592303) (lf 53332690051153) (lf 3211583)) (node (lf 14966595727) (lf 118210990497927) (lf 128108608659625) (lf 3309935)) (node (lf 8560118009301034107016) (lf 16040714439) (lf 2056403) (lf 125358687682646))) (node (node (lf 13221568645) (lf 9002857885867424759972) (lf 6376087635) (lf 3178765)) (node (lf 3422724115) (lf 35738289143856) (lf 59930162520133) (lf 3342663)) (node (lf 29140078338053) (lf 468418346611163204) (lf 1941613) (lf 1638472)) (node (lf 7315365933) (lf 14027432137) (lf 16712130791) (lf 139654889193596))) (node (node (lf 10134560903) (lf 136352328261800) (lf 68725987057741) (lf 3326235)) (node (lf 3556941829) (lf 11953940561512800755716) (lf 57731273252903) (lf 3277139)) (node (lf 1368103) (lf 647245) (lf 1648386740299874350) (lf 126455112319016)) (node (lf 4228243471) (lf 14430134419) (lf 17114816731) (lf 4228243471))) (node (node (lf 4899020805) (lf 35738221977645) (lf 69825364418639) (lf 3244331)) (node (lf 14429642899) (lf 56630151028807) (lf 9076870067985174806694) (lf 3228003)) (node (lf 26940786663461) (lf 14832738501) (lf 1007699) (lf 139650862661696)) (node (lf 11215841098488869093392) (lf 9003002017000365523092) (lf 69826438225983) (lf 11215841098488869093392)))) (node (node (node (lf 9798992004) (lf 1482805) (lf 136903762043081) (lf 3162371)) (node (lf 13892722831) (lf 8523341871) (lf 53332622934096) (lf 3350935)) (node (lf 4362346513) (lf 127007486173319) (lf 136904835915977) (lf 3219847)) (node (lf 163831125229612) (lf 53331750412361) (lf 1728691) (lf 125359358771296))) (node (node (lf 11074183301) (lf 9002857885867424645268) (lf 14832853203) (lf 3162383)) (node (lf 5570224147) (lf 12953526449) (lf 59930162274341) (lf 3260747)) (node (lf 10773348923201055662084) (lf 468418346611146760) (lf 1639370194458083372) (lf 1867876)) (node (lf 11611185293) (lf 1728595) (lf 16577781975) (lf 11611185293))) (node (node (lf 13355835527) (lf 8254890043) (lf 123709890978005) (lf 3195173)) (node (lf 10182981059645083369476) (lf 112713432342661) (lf 495453140528414790) (lf 3244381)) (node (lf 6912548903) (lf 1695949) (lf 17114718415) (lf 109963242962996)) (node (lf 16040468655) (lf 46734814781461) (lf 2072701) (lf 16040468655))) (node (node (lf 4899282953) (lf 11658630518499585720364) (lf 12913288357382577635406) (lf 3178801)) (node (lf 2214780937) (lf 56629748359175) (lf 57731273498665) (lf 3228009)) (node (lf 57727649128487) (lf 15906480269) (lf 679987) (lf 125357748158536)) (node (lf 106114751783057) (lf 51682885648454) (lf 69826371108926) (lf 106114751783057)))) (node (node (node (lf 4630585349) (lf 29140413874196) (lf 1008925627905638600) (lf 3252619)) (node (lf 2951623176328392572936) (lf 17114341567) (lf 15101304993) (lf 3260741)) (node (lf 1297089473536073744) (lf 1035945575865442438) (lf 15638241481) (lf 117657408552976)) (node (lf 12483674284) (lf 53331750395921) (lf 16712114357) (lf 139653010145376))) (node (node (lf 1543577607) (lf 4161159206) (lf 14967070875) (lf 3178773)) (node (lf 12013707411) (lf 55530505183301) (lf 486445941139210276) (lf 3211601)) (node (lf 125905692598437) (lf 114912455598217) (lf 15906676909) (lf 2080894)) (node (lf 1433647) (lf 6107619411) (lf 2056315) (lf 1433647))) (node (node (lf 7305658333200028598407) (lf 4501284810151336230938) (lf 1135030266232520908) (lf 3326245)) (node (lf 1237015) (lf 125908377247941) (lf 128108608413863) (lf 3162463)) (node (lf 6912532487) (lf 6241787981) (lf 1958125) (lf 109964048269376)) (node (lf 1450033) (lf 46734747664404) (lf 68727664902236) (lf 1450033))) (node (node (lf 110512261111943) (lf 139100906021045) (lf 15101321423) (lf 3309873)) (node (lf 2147663880) (lf 12027664488512367419398) (lf 66527500738633) (lf 3244397)) (node (lf 468400752277372964) (lf 7449747535) (lf 2007267) (lf 117661971955796)) (node (lf 106114751733905) (lf 135804653068487) (lf 17114833089) (lf 106114751733905)))) (node (node (node (lf 4630814725) (lf 103915996995749) (lf 6376104027) (lf 3350935)) (node (lf 7674638256168252850312) (lf 35738356260913) (lf 194620404039779) (lf 3211591)) (node (lf 55528357437477) (lf 40136939708425) (lf 16712016073) (lf 138548129792016)) (node (lf 7315267629) (lf 123709085573321) (lf 16443547861) (lf 138553901154406))) (node (node (lf 2617434119) (lf 106115288703145) (lf 68725987057755) (lf 3293461)) (node (lf 1220629) (lf 55530236715013) (lf 8707908163813707907236) (lf 3342673)) (node (lf 125906229502117) (lf 8560226109437932765320) (lf 69826438291535) (lf 116559507521576)) (node (lf 7449485359) (lf 14430150867) (lf 8523833435) (lf 7449485359))) (node (node (lf 4899020807) (lf 1548349) (lf 53332690001999) (lf 3309863)) (node (lf 5838659591) (lf 1026932878649892996) (lf 9076870068535266394278) (lf 3318163)) (node (lf 127004935774343) (lf 7315628109) (lf 1941681) (lf 125357211287616)) (node (lf 35737416605737) (lf 9003002018649834406084) (lf 68726725247036) (lf 35737416605737))) (node (node (lf 900799099506311300) (lf 1135012671898730668) (lf 14967038159) (lf 3244349)) (node (lf 155037179789339) (lf 118211393167559) (lf 13282128667113555558440) (lf 3211631)) (node (lf 101716168319113) (lf 4058707078566841466894) (lf 2023651) (lf 136353669906516)) (node (lf 1466419) (lf 9076770979996205891734) (lf 2072825) (lf 1466419))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ba3d4c2eb07dd 0x17b2112c2250af6 0xec41f8457b8b72 0x175c2b383d28f57) (w 0x1ebe2b385ec8f5b 0x1ec610080cb0429 0x130a3d9c2eb07e9 0x8da25fc4bf0aee)) (q (w 0x4bc0c7828f0292 0x184430b864d0cce 0x130e003860f0c2a 0x1ed62c1858d09bd) (w 0x3da3dbc0e101e5 0x15a411c47b980d6 0x1ef62b783f08f77 0xf861f4857907c1))) (q (q (w 0xf521f4c2010471 0x16b41fe47bf8762 0xfec2c084008f83 0x1f0e23982ff07f7) (w 0x34c3e2c2d307c9 0xa4c14a81968f8f 0xa5624e84ce8527 0x1d8c3ab84150eb1)) (q (w 0x1f2e38786aa8f93 0x12d23e6c4810f81 0xc1427147cf8ad6 0x1f4e18283fe8fa3) (w 0xf7a3eac5670bd1 0xc1c20047d78596 0xfea200c5ad0902 0xa242f647d9860e)))) (q (q (q (w 0x1f76275878e8fb7 0x65a320c70f0c81 0x70c11b47df8266 0xb2c1f041c3838e) (w 0x1f861008216838f 0xd3433586df0d61 0x83411447e3831e 0x34400747e581a2)) (q (w 0x1fa6183800e8fcf 0x19b60c7861f0cd9 0xd0a3f5c56d0969 0xffa3f6c34106c6) (w 0xec41eb47ef860e 0x1fce2df85ec8fe3 0x63a3fac56f07ad 0xd9c1a9466b8cd6))) (q (q (w 0x1dd23fcc42d0fef 0x34c3f347fb8902 0x1ffe10082148ffb 0x9fc1a280250459) (w 0xb2c1f0845506ca 0xf041e18353001e 0x10c42c848018b1e 0x3c1a9820d1007)) (q (w 0xf941f182d30596 0x158a400c7fd1002 0x10ec2ed453b8a76 0xf943fc83e2900b) (w 0x201e2dc85da8ff3 0x8da404c2890555 0x9a4403480b8512 0x203e16884c0901b))))) (q (q (q (q (w 0x862408c5cb0b21 0x6544004813817e 0x176a400c1610322 0x90c40048158ad2) (w 0x165420a85b50482 0x205e14082369003 0x1bfa40cc46107dd 0x151440dc34d0f96)) (q (w 0x207e2b487da903b 0x208e23088219016 0x199c412c70b0c29 0x9f40cb4827800e) (w 0x2094356427784ee 0x176213ec34d000e 0x1f7c11548258a4e 0x20ae10082129053))) (q (q (w 0x12ca416c70b0d59 0xaec1e9482f8aca 0x20ce10581969063 0x187241ac201046d) (w 0x2fc1ec461d8c3e 0x20de29385d68c3f 0x20e61e9856b0961 0x3ea41dc5b9106d)) (q (w 0x20d2052c3d5014a 0x15ac1eb40fb8512 0x20fe2b48236907b 0x12d2420c2690bb5) (w 0x1d5a421c12309f6 0x12ea422c75f0576 0x32c1ea48478a6a 0x212e2e481969093)))) (q (q (q (w 0x1184426c0e107e9 0x214623d83fc909f 0x5e2429c0d701ed 0xe3424a485589f6) (w 0x21662dc85d690af 0x1a42dc2690f61 0xf6230ac6170c2a 0x13ec19546178576)) (q (w 0xacc3d6485d80de 0x217e25e84c10a4e 0xb72430c2bb0655 0xf14408486386c6) (w 0x219e171885c90cb 0x184a434c66d0e11 0x151400386ff0e1e 0x17ac06e846310d7))) (q (q (w 0x175a3edc23d0fb6 0x6fc155486d86ba 0x20dc42b856290df 0x111408982ab03ae) (w 0x136c26b82890b72 0x21c6037817a90af 0x65a439c20d001d 0x32c3f0487582ba)) (q (w 0xb0c15e876e90ef 0x209e413818e90f3 0x175a43dc36905b9 0x15a410a487d8b6e) (w 0x210413480cb10ff 0x199e333818e9083 0x175a440c56d046d 0x175a441c3d50ace)))))) (q (q (q (q (q (w 0x159425848858ad2 0x1ab6356834c910f 0x1c9213ac275032d 0x215e42b88898c12) (w 0x8bc114813910e5 0x21ce2fc8736845f 0x9662c482591051 0xf4c414c5670bb5)) (q (w 0x215e42b88729117 0x22362fc85ff0f4d 0x85a447c5330979 0x6b411448918fea) (w 0x224e0658216835b 0x8b244ac0cb0e45 0x44c392489783fe 0x226e2b485ec9133))) (q (q (w 0x2276064806701f1 0x1f6a44fc44307a5 0x8242f5889d10de 0x51c262880b0ad2) (w 0x1f6e14481130ee6 0x183e308860f000d 0x184644683050fb5 0x17fc30886090ec9)) (q (w 0x3841f9461190ae 0x21ca42bc3b10fb7 0x21be1d882e31032 0x171c44ec47d0be1) (w 0x1844437872a9143 0x21be06e80f68c23 0xfca158c1190561 0xa1443448a38762)))) (q (q (q (w 0x17a42f681c90a8a 0x229e100823a914b 0x3da42ac12310a9 0xc0440048a980b2) (w 0x136426b80550b4e 0x22ae20a85b49003 0x8341f38027001d 0x6ac11581870b1e)) (q (w 0x6ae3fe822f0266 0x4e4456c3c3001d 0x20cc3fe822b0b22 0xd3c1a884570356) (w 0x96420484150626 0x574121822f0b6a 0x165c26c84d70b4e 0x5820d5c0550ffa))) (q (q (w 0x15bc11d422f80aa 0x384171825987e6 0x16d420487411067 0x165c26b81470b4e) (w 0x22be2ff84850356 0x1d0441185f90e95 0x7fc405874a9047 0xd4c21885910be2)) (q (w 0x1fe41f183e506ce 0x136c0a3830b077e 0x1cec0e8882309b2 0x22bc2d9824102c2) (w 0x1ff42cb81470b4e 0x12142ff81ab00aa 0x17362fc85cc8863 0x15418983510bfe))))) (q (q (q (q (w 0x22be16d84c09047 0xf0c458c00f0a76 0x86c11088230b22 0x136426d84d70b4e) (w 0x6540c885ff0b2e 0xc4c1c0834f039a 0x22c210dc0551002 0x1ff41158221841a)) (q (w 0x165c1898381069e 0x14ee0a0853a9047 0x16441e188b1801e 0x165c1898381069e) (w 0x200410d8823043e 0x13642ff8191039a 0x169c02a84d709b6 0xd440ca85ff0b9a))) (q (q (w 0x86e02a88010626 0x10242da824104fd 0x17fc26b85a70436 0x86e0ca81910b2e) (w 0x1bc06b889901ed 0x16d439383fd0482 0xc2c20483bf0ff2 0x1ff42cb84d70b4e)) (q (w 0x87e400843100aa 0x8a4112820d1161 0x87411042418b2e 0xf9425c85628443) (w 0x14ec00781450786 0x9042d98221045a 0x165c26c84db09ae 0x12142ff81ab0ffa)))) (q (q (q (w 0xd3c10d81cd0322 0x200410f83130702 0x1bc07b421b80aa 0x6ac10d8160843f) (w 0x6ae2ff8055090a 0x6ae0d586110e51 0x209210dc0c701f1 0x3ec444422184d2)) (q (w 0x205410a4241828e 0x10c607082588703 0x21ca25cc0d70f99 0x1bc07c42418482) (w 0x1366037885489af 0x6ae0d582410e45 0x8aa120c2990be1 0x17fc3c044db83fe))) (q (q (w 0x16ce22285da8a77 0x16422e6c3bf07f9 0x1b6212dc25d04b6 0x11bc12ec34d0f96) (w 0x9062e482408c23 0x177a13ac27904e9 0xacc1f042798a4e 0x6ac30387968f97)) (q (w 0x15b425947cd8bf2 0x20062ca88aa8ff3 0x208e2ca84090b69 0x22ae1f9856b099d) (w 0x138a046c08d013d 0x22c62d385030942 0x22ce1e2847107f1 0x1adc349c70f0d25))))))) (q (q (q (q (q (q (w 0x82c0a28226916b 0x15043f141938326 0x15ac26948b78a7e 0x22ee2c985b49173) (w 0xfca45ec5a70a06 0xb8c26948b99172 0x173620285cc917f 0x230627e84f30ee1)) (q (w 0x138a461c2eb07e5 0x163411348c58096 0x163411548c78aee 0xdbc04248c98aee) (w 0x187630e800686df 0x1404465c5af09c5 0x1b419748cd8942 0x233e045809e80db))) (q (q (w 0x13420cac19504fd 0x6b4115427f893a 0x23463008764835b 0x134a469c5fb0f49) (w 0x16dc2f048d5893a 0x236625084dc91af 0x1a5246dc5b90bd5 0x20b6163834d105a)) (q (w 0x23763b982bb0f35 0xae01581af0289 0x208a0d7c40b0f85 0x3a420047c38b52) (w 0x203e2cf880e8803 0x1a411c59f115d 0x184c003461b8c36 0x1e30c80068c27)))) (q (q (q (w 0x63a30cc663031d 0x19a40c746638cca 0x1996354834c831f 0xd32334c6ab0699) (w 0x1ac41a646a98d5e 0xd36359834c8d57 0xef2357c6c90779 0x1b1c1de46b18d8a)) (q (w 0x1b1636583bc8d67 0xef2361c6c30779 0x1b9c24f43bd8d82 0x1b1e375849e8d83) (w 0x127a364c6e5093d 0x1b8c24f46cb8dd2 0x171638885c4893f 0x18ba342c70d0d09))) (q (q (w 0x1c3432c462f8e1a 0x1a76386869c8cb3 0x1bf236bc70d0dad 0x1c3430c46e38e1a) (w 0x199638686648c33 0x127a1dec70d0779 0x1c3c314449f8e1a 0x18e638786388c53)) (q (w 0x19f2327c70f0c9d 0x1c3c37a467d8e1e 0x184e38786128dcb 0x19a2331c70f0cc5) (w 0x1c3c36146698e1e 0x1b2638786c88d87 0x18ea311c70b0c45 0x1c2c328463b8e16))))) (q (q (q (q (w 0x1976385865c8ca3 0x1a8234ac70b0d29 0x1c2c37746a18e16 0x1ac638586b08dcf) (w 0x194a360c70b0d81 0x1c1438146538e0a 0x1a5e38286968dd3 0x19d2316c7050c59)) (q (w 0x1c1435146758e0a 0x1aee38286ba8d47 0x63a003c705000d 0x1c14354418f8e0a) (w 0x18fe36f863e8d53 0x192a322c6df0c89 0x1b7c34c464b8dbe 0x1a9636f86a48d33))) (q (q (w 0x1b4a35ec6df0d79 0x1b7c36e46d38dbe 0x186e36f861a8dbb 0x1aba355c6df0d55) (w 0x1a3c31a46af8dbe 0x195e34786568c6b 0x1982323c68f0c8d 0x1a3c31246618d1e)) (q (w 0x19e634786788c4b 0x1a3e09187eb0425 0x1b7e27e84f90edd 0x4841028203104d) (w 0xd12375c219042a 0x1bbe1d5851705a2 0x12d40cf835d0fc5 0xbb430a46f58966)))) (q (q (q (w 0x1bf61f883f50772 0x1c0e3ba84f70f39 0x1c163cd84f70ee5 0x64c105802f044d) (w 0x12cc2b285d68327 0xed41d9827c8e17 0x1c3e3fc82388e1b 0x15ac112811b0969)) (q (w 0x1c461ec83d3017e 0x8523f5c4590805 0x64c11447f58fea 0x7bc0cb41938416) (w 0x16405041ef83ea 0x59408d802b02fa 0x7d606c86148057 0x19aa3fcc14f09a1))) (q (q (w 0x8d41468177023e 0x11743f948af851e 0x5ec11a80f48fe7 0x2ae05580fc91bf) (w 0x238607a816d0479 0x5ea471c14f04fd 0x9f2472c0f7046a 0x81c41348e781b2)) (q (w 0x5e411b812511d3 0x534061882691d7 0x5ec46f811f024a 0x64c0f748ed82fa) (w 0x186c4574193855e 0x3cc032805d01b2 0x3ac11c41ef91ca 0xf62457c3d5055f)))))) (q (q (q (q (q (w 0x37430e48ef86ba 0x3e407b80c90186 0x36406180f291e3 0x19402e861c91e7) (w 0x23de47988f111eb 0x187410380d90471 0x47c0a681490cda 0x23e60be817b024a)) (q (w 0x36447dc2090471 0x23f447a88f891fb 0x10f422e849091eb 0x23fe21d849091f3) (w 0x1a02480c56f0471 0x24161398903831e 0x18f2483c08b001d 0x242606780dd000e))) (q (q (w 0xff4485c0e9001d 0xb12486c583041a 0x243e25884b3024a 0x134a488c1a71209) (w 0x11543eb4913829e 0x245e06983e2922b 0x246623f847b06a5 0xcba48dc0d707f9)) (q (w 0x8ea48ec06f0576 0x534474491f829a 0x238411e82390192 0x17dc39b48e191fa) (w 0x1d446749219132 0x7d606e81f4919f 0x33c07a49238476 0x49449182310412)))) (q (q (q (w 0x1f6231dc63b02f2 0x249600787d981d2 0xf7c1f182d301a2 0x1252493c3bf080e) (w 0x19ec1374929888a 0x24b6127892b8c32 0x53406480c30c29 0x16f411d83d50cce)) (q (w 0x24aa497c5690ace 0x238449785db0496 0x199c31d8236925f 0x16f4259817302ce) (w 0x1a2a498c5690aca 0x92c499c291031e 0x177c49685d6926b 0x24de20383e2925b))) (q (q (w 0x201c2ed85bb0c21 0x19ac12585ea9273 0x1fba49dc6ab0c22 0x19416247ef81d2) (w 0x15c249ec17d096e 0x16f42ed493f840e 0x250e30d86549283 0x16b42f849458262)) (q (w 0x1f1e2d187c6928f 0x242a4a4c42d08ad 0xa34331490b81ce 0x67c0f488e10ce2) (w 0x6ec0df85ea91c3 0x6ec0df85ee9297 0x253e3018898929b 0x3dc0bc803f0c1d))))) (q (q (q (q (w 0x1a406480c3095e 0xecc1cd83d507a6 0x1bcc37c86650d7a 0x12441ac83750a62) (w 0x253c39a4951892a 0xc640cf895112a7 0x15a42b388ae92ab 0x255e47b834c915f)) (q (w 0x1afa4acc0bf01f1 0x91c11246bf91ee 0x3dc01f817891ef 0x794392495b80ba) (w 0x1afe35f839a92bb 0x12441ba860312ba 0xb0418c894f092a 0x253e39a89551072))) (q (q (w 0x7a429886e50ce1 0x25760cf835912ab 0x247441c848b129a 0x44c39389210576) (w 0x247c38649218222 0xf4c06480eb0ade 0x24741c9838f07b2 0x2486490877311ba)) (q (w 0x257e33286f30a61 0x20c24b0c19f06b2 0x67c4b089510766 0x254624a849106ea) (w 0x254441c82bb0e4d 0x5e2490c94f1242 0x67c4af494f80ca 0x6e441f894a92a3)))) (q (q (q (w 0x10c17e483f8376 0x66c37a8179093a 0x1a7c41f81e90316 0xde422e86690ce2) (w 0x258e2a285e88deb 0x19ba4b2c565093a 0x25a60f489678c32 0x1ad24b5c01d096d)) (q (w 0x8da4b6c39b0cca 0x59c11b496f851a 0x25c625884b70ada 0x66c4b9c28d12d1) (w 0x25b41aa84b712e2 0x16bc18283f892eb 0x25e60cf853092ef 0x1a6a4b7c20712dd))) (q (q (w 0x25ee00e82c50c3a 0x25ec25b812504f9 0x117405180dd12be 0xefc20383fc92fb) (w 0x202c4b9897092ff 0x15940cd81671296 0xd6425884b70ada 0x25ce18c896d06aa)) (q (w 0xe5c07c897d01ed 0x25cc4bec06903c2 0x25ce18c837508ba 0x260607b816d0475) (w 0x12dc4c1c01d01f1 0x374309812500ca 0x243c2b6898101b2 0x1adc34986e512f2)))))))) (q (q (q (q (q (q (q (w 0x1b6423749858736 0x36406e89878c26 0x12dc2b681251302 0xd241aa83590962) (w 0x262618c8375130a 0x1d9c06b85ad12fd 0x1a40f280f70eb2 0x248430189731312)) (q (w 0x254c2488459092a 0x187415f885c92e7 0x28c06e834d0dea 0x25b403780f901ee) (w 0x225a37ac45d06ea 0xd544b848978236 0x1d5c4b689610512 0x25c415f827c9313))) (q (q (w 0x28c06e86f50512 0xe4c07c80f712c2 0x11741ba898900de 0x7941cc87569313) (w 0x26362f987749317 0xbf442e82bf0c1d 0x1c940ec854711c6 0x14c4379869d0dc6)) (q (w 0x3e40518375033e 0x263e03780f701ba 0x184a4c8c5f30ecd 0x18f40674993857e) (w 0x265e15f8995800e 0x19aa4ccc0a3096e 0x494475861b0506 0x7640ef899902ce)))) (q (q (q (w 0x28c06e898f1322 0x1bc1c980f901ee 0x180c4c58989131a 0x1244490820f12e6) (w 0x25d2475c953092a 0x25ce22e837512fa 0x25cc1cc83930de9 0x11744b0829d107e)) (q (w 0x15142f546f586ea 0x18dc06780f892e7 0x2614332806f057e 0xa2447e897106aa) (w 0x258437a876503ca 0x1bd61ba820f08ba 0x5b44b0c56d09a5 0xc1407b89810f3e))) (q (q (w 0x25fc1fc80d705c6 0x21724b8c3bf080e 0x37420182e3132e 0x3e407b80a301ae) (w 0x16b44b8877300de 0x1e041df86f50f4e 0x1254248845911d6 0x1bd6107892112a6)) (q (w 0x14a40f486790699 0x118c2eb894b033a 0x19e62dc880708ba 0x23ae0dd81b90479) (w 0x6e40f44921925e 0x12bc30981790ce2 0x36406e83d90586 0x67c49080ef01d6))))) (q (q (q (q (w 0x22bc0dd892c9243 0x24842ef85d7033a 0x22be0888113041e 0x3ac06e80210c29) (w 0x20425384a901de 0x93431485710472 0x25a447e86710ce6 0x24860cf893503d2)) (q (w 0x374003812502f1 0x23f411e868101de 0x6340dd81b904de 0x24e42dd84271242) (w 0x24be0cf85290c22 0x59c4b8c1bb046d 0x1c2c0ce85691262 0xef2498c5df0bae))) (q (q (w 0x176c490893511fa 0x7a44b4866f0b7a 0x19fa4bac529033e 0x176c092826f0c2a) (w 0x3bc06e856902f2 0x6e447e823d046e 0x25d44bec18d0376 0x24c40cf892f0696)) (q (w 0x44c08888af0cf2 0xdd44ab492f841e 0x175c294845d092a 0xa7430649318b72) (w 0x15c24c4c5e30b9e 0x24ec1038545093a 0x1acc35587070fc6 0x3e407b80a30d52)))) (q (q (q (w 0x24c44c4867900d2 0x175c4a5819d0a52 0x12142dc880708ba 0xe6a33cc49506ea) (w 0x11bc29483b31062 0x16f436b86bd0bae 0x7a44b4866f0cee 0x6742ef493186ea)) (q (w 0xe6a4c4c52b1277 0xf4c34082bb0d76 0x184449c83b304de 0x20e24c5c49506ea) (w 0x262a4c6c5290582 0x12544c48931031a 0x1af41cd4931931a 0x98c1e9866b0576))) (q (q (w 0xdd430889390766 0x263e13189409317 0x24c40ec898b0929 0x15c2498c98d1312) (w 0x12bc25381790466 0x24b42dd83b307a6 0x7940ed80f70c22 0x26244c6893100d2)) (q (w 0xbf2498c49506ea 0x415f885d11c6 0x3e407b80a3019e 0x14a41cd800180de) (w 0x1b8c35e85d70a8e 0x19dc2de86390d3a 0x7a44b486710cde 0x262e24a83751312)))))) (q (q (q (q (q (w 0xe6c35b867d04dd 0xbf442e499180de 0x1ae4353839b132f 0x37447186150c3a) (w 0x5e406c8125095e 0x16ec2eb899101ee 0xdd410786111272 0x221c2eb4991892a)) (q (w 0x26424ccc52906aa 0x262c0c681bf0372 0x12544cc8989041e 0x151c000498b925e) (w 0x1a9435e87090736 0xdd4335866d0c7e 0x64c784951332 0x231fc8b50735))) (q (q (w 0x2624107898b03b2 0x12a42b84001925e 0x1e842d7897e916b 0x25fc393498b8eea) (w 0x262e394898b0b5a 0x12742b884270c21 0x16f42ed824d1316 0x24e24c8c0d708b2)) (q (w 0x264430c867b04de 0xe640ed80f7041e 0x2664000806903ca 0x12541ba86791262) (w 0x1bd44c4820f125e 0x253412589688003 0x1d9a0edc8070af6 0x46c47b46798902)))) (q (q (q (w 0xe6c1a58974925f 0x7a449686770d7a 0x26244be49319312 0x5344c984b4929b) (w 0x15ac1dd823702ce 0x176c4908669126a 0x19c42de8207071e 0x7a449689691262)) (q (w 0x4440898989129a 0x4440ed88af1332 0x4248848f0226 0x610786f51312) (w 0x9fa0edc04109a5 0x3e237ac1bf0372 0x12ca457c0650192 0xb043864921893a))) (q (q (w 0x133a498c3d507b2 0x25d61bc894d86fa 0x1a6c07c806f0589 0x260a4bec61d132a) (w 0x28c30e498380ca 0x5cc09280f901ee 0x264613d87349313 0x1c3a0edc03f03b5)) (q (w 0x62c0cf819b0522 0x23ac344867303d2 0x15b44ae84b28e1f 0x3dc4c088eb02e6) (w 0x266e1aa82c49327 0x1e9a4cec35912f1 0xc14465499f8902 0x232e3ba87a10a16))))) (q (q (q (q (w 0x25aa4d0c49d0961 0x26244a7496b824a 0x253e37986fb0c1e 0x268e1a583490735) (w 0x26961ad835f096d 0x1b444d3c0c30899 0x26a635686a90c2a 0xf3421080a90779)) (q (w 0x25560cf8954879b 0x184a49bc3bf126d 0x26b606e89ab81b2 0x4940f480f70ce2) (w 0x26024d7c19b02e6 0x12dc2b6898311ce 0x256c4d289510966 0x25c1b0808291cf))) (q (q (w 0x183c31886270112 0x3dc06e80d90c26 0x66c0b98125135e 0x121c20f846311ce) (w 0x238425843618912 0x8ec31d856d07a2 0x59c0b980f5047a 0x26b40cd81e90ce6)) (q (w 0x66c09281e90ce2 0xb1417e832c8c4f 0x1c1c34986a50c77 0xb12339c5450dfe) (w 0x113419686d10d2e 0xf44339834b06f6 0x5b40a680f512d6 0x8d40bc46738476)))) (q (q (q (w 0x17b42f4867301de 0x12cc25b856d0aca 0x189c4d289551242 0x189e41f8111091a) (w 0x17a438083770a89 0x3642b289830c2a 0x248425984b712b6 0x20fc4ae89af1326)) (q (w 0x243c1e884b08ce7 0x1c244ce896511c3 0x59c4c4894f0d36 0x8d43f9490f86ae) (w 0x364487817911ce 0xe4407b80f901ba 0x124c33980690732 0x83c41f83610c4e))) (q (q (w 0xd7c4a843618002 0xa1437f89728c4f 0x24842b287e30cd2 0x136a339c9a50966) (w 0x3e440580bf048e 0x19cc08d817302ce 0x59420f84630c4e 0x764089829d0002)) (q (w 0x136e2ce836103be 0x25e4473c66d0df5 0x255621e80ce921f 0xddc47085650bd1) (w 0x1a6c4aa87e3071e 0x243c0c7866d0c7a 0x23dc12f82a9050a 0x3dc07c80bf0146))))))) (q (q (q (q (q (q (w 0x83c08d8173024a 0x77c0ec829d02ca 0x2576089849306ae 0x243c31382850fe5) (w 0x24842b288a492cb 0x12ca4b2c9650966 0x17a41428565121e 0xd5c4b283770bde)) (q (w 0x136c487c49312ba 0x77c0ec81130002 0x127447044db86c2 0x1042f5832d0a8a) (w 0x1bfc34a82850b82 0x19a435687e31352 0xf8c203877291c3 0x1e0419785a3077e))) (q (q (w 0x2fc470844306b6 0x5cc09280f701f2 0x107c23186270ce6 0x764089843b090e) (w 0x426d890f03be 0xd840ef81d90226 0x17cc301876686c3 0x189e20f861089b7)) (q (w 0x8ea470c3d112f5 0x7a41038671135a 0x10f431d490f92d2 0x1874356869b0d4e) (w 0x17f43d3463b8c2a 0x3d226dc4db0eca 0x136a4aec23b02da 0xd7c258496586c2)))) (q (q (q (w 0x1a54367844c92d7 0x12d2367c3d1058a 0x15b4104806f11c2 0x256c4c080f701e6) (w 0x17cc39b48e1934a 0x142c18284dc9303 0x12740ed49938a92 0x18e44aa8668933b)) (q (w 0xf9a31cc39b0d6e 0x26943134955877e 0xb144bc84b68c4f 0x30c35b86930dca) (w 0x189c24986390736 0x19403780f3134a 0x1b4c4d3462781ee 0x12dc4bc86f9129e))) (q (q (w 0x5b4313834b0d9e 0x3dc079806f00ca 0xaa2313c9a512b6 0xa0c333463984be) (w 0x1854112825f0552 0x3e406c80dd017e 0x46c0b9812501ee 0x3e2372c1df03b2)) (q (w 0x8dc0b6897d07a2 0x12cc2b6866b0506 0x186c37d8979096e 0x26940ef81d90c3a) (w 0x124c42e8984929f 0x11341a5841f05fa 0x1bcc37c869d0da6 0x5e425b814f12f2))))) (q (q (q (q (w 0x253c03288af1306 0x256c4d2862701b2 0x59410782470dca 0x44c14e83610002) (w 0x3d21b0c96503ca 0x15c41de83cd015e 0x94412585d90952 0x7a42bd866f12d2)) (q (w 0x10fc22281110912 0x12a60cd85b91296 0x25c243839112c5 0x18b433a808303d2) (w 0x267431b863d0dc6 0x28c4ca80cf007a 0x49425480f701f2 0x111c222819b02e6))) (q (q (w 0x12da01ec5b91296 0x7a416284a98a56 0x17a2313c66f0d22 0x18b6231849306ee) (w 0x19d6295819d0bb1 0x12244b4828d0af5 0x1a762dc894b0222 0x3dc0a7823512e5)) (q (w 0x1bfc0f4806902f2 0x18b433286690cde 0x111c107803d0d3a 0x16e433a894b087e) (w 0x3e40518908807b 0x5cc092869d81ee 0x242614282a88dcb 0x1b9433987e30baa)))) (q (q (q (w 0x83c01e81130c5a 0x252c21f8447088a 0xcba01ec5b90cea 0xdfc2ec82fb095e) (w 0x1a04353834d04de 0x374003861d0ad2 0x23ac37a88fd046e 0x6340dd81bf037a)) (q (w 0x4442468489121e 0x66c21f8447041e 0x6f6092816702e6 0x17622e8c5d11169) (w 0x6f434e4673910e 0x4940b98445041e 0x1c9c4bf8728837b 0x19cc12885d08d3b))) (q (q (w 0xb1430c82630552 0x1992128c445088e 0x1a5c128832d071e 0x18dc31e8041077a) (w 0x3e405180cf132a 0x6f408981d901ee 0x83c0cd8173024a 0x33e222843f088e)) (q (w 0x1a720b9c0a31329 0x175425b41bd8b5a 0x15b4141823684a3 0x3e425a866b02da) (w 0x7640b9897d0c36 0xaa2162c0d903be 0x5e425b82350baa 0x238416280651306)))))) (q (q (q (q (q (w 0x111c107811312b6 0x41b080cf088a 0x15b44b88626858b 0x3e425a806f02da) (w 0x3640b9897d0c1e 0x19c432080fc82db 0x17544b481e904ae 0x8cc11a8565033e)) (q (w 0x5e425a84b70372 0x3640b680651306 0x232c240898a82db 0x18de1cc832e8c4f) (w 0x260c25a849b0c4e 0x3e40a3814f02e6 0x35c0b6806902f2 0x111c107895b11c2))) (q (q (w 0x19d20b6c445087e 0x189a31ec52b105e 0x15c4010849b057e 0x18a430986c30102) (w 0x25a40f485bd0ce2 0x51c0dc814f0466 0x3ac06c80dd02f2 0xbea010c0d701de)) (q (w 0x17641bf84a7065e 0x24d404385430ae2 0xf34078814d029e 0x8e4334862f0dc6) (w 0x19c4337895d0476 0x7a435085bd040e 0x84475870f12d2 0x44424684890c7a)))) (q (q (q (w 0xf406782c502da 0xd842228447087e 0x21ba000c72f0002 0x6c0bc402180ba) (w 0x30c05783d4807b 0x21e0cf893a8103 0x5f2057c5490be1 0x124a067c12500ca)) (q (w 0x124a0b6c41f1346 0x11341a3835708de 0x1b5c35d86d302da 0x9cc33d86810d06) (w 0xefc20387d283d3 0x3640b4823a858b 0x1a4430d893d0412 0x1bc06786190cd6))) (q (q (w 0xbee22385d504d6 0x3cc35b816d0d9d 0x269449e82350d26 0x47c0d38177096e) (w 0x1a417d81e9019e 0x2394143828900de 0xaac125820f0042 0xf44079416d855a)) (q (w 0x69c0bb84b7046a 0x1c3408273023e 0x5b422288f30042 0xab4155824b019e) (w 0x5ca0b6c001041e 0x5ec07b80f9007e 0x19cc125826e83d3 0x5dc340811f0ba2))))) (q (q (q (q (w 0x8d44be80070d66 0x33c01080d90462 0x1cdc22c857a800f 0x35c00384b907f6) (w 0x34400780f3060e 0xefc3e383e3017e 0x1bc3938729080e 0x10ec10780cf03d2)) (q (w 0x8c62d18728800f 0x1e223843f000e 0x1c9417dc6030e69 0x5b4000800706c3) (w 0x5f405f892e800f 0x11141b0437f81f2 0x1e0b68007079b 0xf8c04f80d1120d))) (q (q (w 0xeb40fe83bf0f8e 0x1c9c3898729080e 0x164037816d8462 0xefc3f383e28973) (w 0x1ca4203807900ea 0x1f4203cc7270e26 0x168c3b4877d0a16 0x53c03c85730aee)) (q (w 0x1cda03cc14702da 0x100c1bd84810bde 0x3d447e80d70c76 0x1cc405f85af11be) (w 0x1ca40a783bf07ce 0xcbc1ad82b30912 0x1e4196804305c6 0x123444c84b902f6)))) (q (q (q (w 0x421d810d0222 0x400380cf0462 0x5b4222895282db 0x249c3944007800e) (w 0x1c24884590e4e 0x1bc06781e882db 0x5b6000820f02da 0x3da1bfc16506fd)) (q (w 0x8c40b645439236 0xdfc12f893882db 0xd541ac88388463 0xdd403486be8bab) (w 0x189e24a84910baa 0x20c1cd80890129 0x18ac31986b90292 0x20408f803f0c2a))) (q (q (w 0x22bc07b817d02f6 0x12442ea83750c4e 0x1c0008081892a 0xfc386408382da) (w 0xe3c07b817b07a6 0x3e4064832f0baa 0x20c04ac06f0576 0x20e003800102da)) (q (w 0x1c9425c807902f5 0x170c49a85da80f3 0x1a9c334866311ea 0xcbc1c782fd0d3e) (w 0x24b425785290656 0x44c0a78149029a 0x1bc0be811f02f6 0x21a225cc20f02db))))))))) (q (q (q (q (q (q (q (q (w 0x72426685450496 0x122c1c785e90bda 0x175c257832b065e 0x5ec25c88070b72) (w 0x122e037817d023e 0xbea25cc7010a89 0x44403c848b8916 0x20c44c810d0226)) (q (w 0x17b203cc001000e 0x92c11c45c388c6 0x69c33f826f0c4f 0xed42eb85db0c2a) (w 0x3bc1ea856f0ace 0x44c107805d01e2 0x92c4764629819e 0x222c2b780eb0472))) (q (q (w 0x24b425783d307b2 0x5f408f817b0292 0x44c10786298c52 0x4041807912a6) (w 0x2fc47b4079800e 0x1cdc0de80d701e6 0xa2c0e081770236 0x263c12f826b0cc6)) (q (w 0x11640b282ad0556 0x1adc00087250922 0x12441ba89990736 0x20e0348007092a) (w 0x266424883750461 0x1bc04141bd892a 0x20e0038001037a 0x6f64cd83550c7d)))) (q (q (q (w 0x5dc25b81c11221 0xa2c48242318496 0x1b5c35d89a308de 0x47c139867b0d02) (w 0x6f412583750462 0xaac12f837f00d2 0xdd4067820f055a 0xfea118c4950922)) (q (w 0xd4c3e382ff1216 0xefc22a8451080e 0x8c43ac87570eca 0x1e4000849108b2) (w 0x7a2041c083000e 0x83c041823180de 0x11ba041c001019e 0x9ce40385db0b76))) (q (q (w 0x9bc309824b11f9 0x19f4067870b0a56 0x92c4d5823c86ff 0xdfc08f816904de) (w 0x17414e80cf041e 0x1ad436b82730cfa 0xdd4034839b0d6e 0x9ce24a89990922)) (q (w 0x9cc0f4c20f03d1 0x117426d4273819e 0xdd41cd86b70cd2 0x3640f7898686ff) (w 0x5a411d823701da 0xd6425884b70ada 0x6f402e837f0692 0xa74067837500d2))))) (q (q (q (q (w 0x7be2e085ea837b 0x9cc0de80cf03d1 0x20c11884950922 0x1c000820f019e) (w 0xf941b384568107 0x404a8080837b 0x2264040c083000e 0x256073800e8107)) (q (w 0x101c3e087c70802 0xefc39387370902 0x18a4107816d0e52 0x2040898007041e) (w 0x20408984db0002 0xd9c4a4890c82db 0xefc2d183e5045a 0xc1c03a833c83d3))) (q (q (w 0x7a406883dd001e 0x101c1d687c70056 0x59439387130326 0x254c2e783bf0b46) (w 0xae088810d090a 0x1d612f88071321 0x44c10786290e51 0x122c03a802b12a6)) (q (w 0x1e4040808302da 0x1e6a000c001000e 0x439740078be6 0xd541ac87ac8003) (w 0x1aac37c852e8057 0x151203cc35900eb 0x13e439740818e12 0x5b613588268107)))) (q (q (q (w 0x176a000c0830001 0x98c48440838b76 0x7640ef866a8327 0x8c614582aa83d3) (w 0xcba000c0010e55 0x162c26e4273890e 0x142c18285490806 0xdfe29485d6860f)) (q (w 0xcba200c3930929 0x4399448b80de 0x18a614382aa8003 0x18ae13182830551) (w 0x1f8a139c06f04e5 0xaac0ec81df06fe 0xa242dc846308ba 0x16142f8437f931e))) (q (q (w 0x18ce1df84028c5f 0x1e8a31dc3b307a5 0x207c11c463f8be6 0x19ce15f832a8c83) (w 0x5e233ac49d0969 0xd642eb467d829e 0x238c1bd84d28d2f 0x1a760a7849d09de)) (q (w 0x1ad620383bf12ed 0x41605081050139 0x1ade1d083a706a5 0xf8c1f2836705bd) (w 0x1aee00580d10d73 0x15ea35fc35108ad 0x1b0e222828906fe 0x1c9a367c3750921)))))) (q (q (q (q (q (w 0xa242bd46d380de 0xefc20485428daf 0x47c25445438b52 0x1b8e27d891c8953) (w 0xf92372c8ff07bd 0x1aaa385c3e30fee 0x17b4387c46308ba 0x5ec154826303d2)) (q (w 0xa242dc84fb056e 0x13ec139837e8fa3 0xdfe3e882738bda 0x25ca3e8c2890b72) (w 0x1b5c38784630e0e 0x9cc2dc8289056e 0x16e414487d10292 0x9cc0a7837e84e7))) (q (q (w 0x5e2139c2890b72 0xdfe47a80211312 0x1ab2314c1d90c51 0xd323e8c46308ba) (w 0xdfe22e846306fe 0x3da3f3c5691015 0xe3c24947f783ea 0x9ce139853a903f)) (q (w 0x1da43bd85f90f06 0x1d6241cc0010a86 0x1b4c00088390a86 0x20e60b782aa8a87) (w 0x32430d84a90cd5 0xaec27d80f90186 0x221e3fb86668953 0xa0c14484a91119)))) (q (q (q (w 0x12a245ac021050e 0x12a63148445131e 0x199c465c207046d 0x13ec33a81250fee) (w 0x12a444648df8576 0x237a254c23d01ba 0xaec27d8675023e 0x22340ec817a911b)) (q (w 0x110c200488d89f6 0x13ec2f6837f0803 0xdfe45a84a90fce 0x255a254c23501ed) (w 0x1fcc197838f0726 0x237e27d82bb116b 0xdfc25485f90e6e 0x1f4440f437f8e4e))) (q (q (w 0x21e415a87f712ae 0xa243b788b50fe6 0xdfc39744a99072 0x1b4c2a187250002) (w 0xefc20486e486ff 0x1b9624087828a87 0x1dd23fbc9590e15 0x102424083ff10ce)) (q (w 0x1b962d486e5077e 0x20e61df840907c5 0x1e0a43cc4810f39 0x34c38548b58bf2) (w 0x3a423d847f001e 0xefc20486bb0dca 0x165c22c85430566 0x1aec2fc879c8d77))))) (q (q (q (q (w 0x214c1ff46bb916a 0x1c9c159885d05c6 0x165c1df84090a86 0x150e22c80010b52) (w 0x1aec2a182730ed1 0x10243fb42738002 0x150e23d847f077e 0x42cb82730ef6)) (q (w 0x165c2a1875884e7 0xdfc369800104e6 0x150e353899684e7 0x1aee15d802111e2) (w 0x150e47882bb0a85 0x47c44382831119 0xe3c35d8675024a 0xaec27d84930c52))) (q (q (w 0x150a314c4590ff6 0x5340a78493071e 0x21e431484590ff6 0x18a622c88208a87) (w 0x1c9a33ac4450921 0x18a4254828911be 0x9cc39285430512 0x1252139c6d306fe)) (q (w 0x1824139437f872e 0xb8c20142738002 0x22622a1c0d70953 0x9cc00086298c12) (w 0x1aee17f835284e7 0xd12369c3bf0f8d 0x17e400042cf859e 0x10dc16586ba8dcb)))) (q (q (q (w 0x2f41f2897f07fe 0xefc10680d101ce 0x2f4369800e817b 0x2f62cb85a9081e) (w 0x2f221bc2890c81 0x16a420783bf0fde 0x13740ea8160817b 0x1b0c39a41d589c6)) (q (w 0x1c9439487370e5e 0x9cc37280bd0bfe 0x9c19d40bd8002 0xf141a942738686) (w 0x1b0e06883e48c83 0x17a2372c3c7001d 0x182405e47f78b72 0x1cac00086290002))) (q (q (w 0x2f62ff878a8003 0x18da04dc08b0135 0x9ac156462980d6 0x1fee19080f68c6f) (w 0x1bd614386f50555 0x12c2410c2e71299 0xfe242ec2b70a52 0x17c17e487985c6)) (q (w 0x124a17ec32f064e 0x1a6437c488792ea 0x74446c52f058e 0x18ea46fc3d5034e) (w 0xb043d648e1895a 0x1b3c24a48e58a52 0xa1c0aa82368d9f 0x23ce0ab823a91db))))))) (q (q (q (q (q (q (w 0x19ac333861b03ea 0xddc1b984ce91eb 0x78c1564887910e 0x23de2d6899283c7) (w 0x23fe16180c907b1 0x13743e6c7cd09bd 0x1762483c5a50bc6 0xe1418b490984d2)) (q (w 0x243e2ca83e4921b 0x2312402c25f1009 0x14242da48c58092 0xff41c283149223) (w 0xb1a48ec3ff1237 0x12f2493c60f0d22 0x1faa496c537027e 0x6ac26f47eb875e))) (q (q (w 0x128425e41ab89ba 0x24e61df83fe925f 0x169c28184a10355 0x36c06f861c9277) (w 0x1ab41a686fd127b 0x25361df83de9293 0x253e20882d107bd 0x254e13580870559)) (q (w 0x8e447e815511d1 0x109c1ea48e9847a 0x12842c84957883e 0xc41f1495b8b26) (w 0x258e2ca895d87be 0xd144b2c55d097d 0x25d60a7823a92e7 0x12624bbc11301e5)))) (q (q (q (w 0x16ac05749798756 0x25f618084dc815f 0x24fa4c1c5ab0aa2 0x8042b84985849e) (w 0x262627e832a930f 0x50a4c5c5af07fd 0x16bc3e949938362 0x265e16883e48fa7)) (q (w 0x3e24ccc289054d 0xe141ff499b80d6 0x10241fe49a387fa 0xa2415449a78b52) (w 0xf8c1b383e49357 0x6f60de83e2935b 0x26be1fc805307f9 0x26c6074830d07f5))) (q (q (w 0x16a41df8409135d 0xfec1c186409367 0x103c1a187ed07fe 0xe0e02480510b52) (w 0x8e21ffc0e90805 0x38407b464181c2 0x26d623086d68fdb 0x24524cbc59f132d)) (q (w 0x24561df84070b36 0x1f62186c30d0805 0x4ec11549b788ea 0xf0c4cb49b98b42) (w 0x26f625084c09377 0x26fe2d7830509c9 0x16d24e0c2890471 0xe0c27149c38a22))))) (q (q (q (q (w 0x143c18285a903aa 0x271622288408707 0x271e13480bf0ffd 0xe8428b82d10675) (w 0xc541fc49c985fe 0x2536168894c9397 0xff2428c3c510a1 0x162c25d49cd878a)) (q (w 0x13044c984ba939f 0x12fa4c9c5790b16 0x7142a349d18a6e 0x27562ab84bc93a7) (w 0x13024ebc43b0bc1 0x9a415443db87b6 0x276e3de823a93b3 0xfec1fe83110dc9))) (q (q (w 0x16ac26e46e58b5e 0xd7c20f834c93bb 0xb162d782c493bf 0x27862a485ab09c9) (w 0x278e146828f0fc5 0x279606280cd0c39 0xd4a4f3c4451115 0x8e21cfc39f074a)) (q (w 0x27a607087bd8f7a 0x1f5a4a6c59f1299 0x6942ef47d788a6 0xfca4f5c26d0426) (w 0x27b6072823b0086 0x1b4a4f7c4610f55 0x1f541f846d3880e 0x27c625088f68fab)))) (q (q (q (w 0x1eaa4f9c58f0455 0x101c4cb49f581c2 0xd7419349f7877e 0x27ee35486b293f3) (w 0x27f62f885870805 0x27fe2dc84610bd1 0xf9a4f7c0e113dd 0x138a500c59f05a2)) (q (w 0xf52501c15f0612 0x97c4094a05888a 0x281e2c383e69027 0x2323e5c0bf0f95) (w 0x159c40c41eb83d6 0xab2504c62d06e6 0xcc16e4a0b8226 0x20e62ca8838941b))) (q (q (w 0x26da4d3c3bf134d 0x101c4a649b78816 0x1bbe20886ee929b 0x267246ac4eb11a9) (w 0x169c0d5499d89d6 0x253e2cf894e8357 0x245a4adc5a712b5 0x101c4e449178b46)) (q (w 0xc1e2d683069393 0x238a472c44911c9 0x66c31e48e389de 0x1afe1a786be8c7b) (w 0x1386270857f09c9 0x1752272c4491319 0x112401545d586ae 0x13cc27c87988057)))))) (q (q (q (q (q (w 0x1c6c275871c931b 0x283e09187e08e37 0x284621e84430699 0x92c05181db104d) (w 0x5dc10b82130376 0x53c10088350476 0x5dc0ce82129427 0x284e0a782011426)) (q (w 0x8045098013042d 0x12740a784ef02f2 0x1c042a34a138246 0x285e0968216942b) (w 0x87a37cc6bd0df1 0x1bc07a4a199132 0xd9c5064a1b81c2 0xee406d83f286cf))) (q (q (w 0x8da50ec2eb141b 0x134250fc24b049a 0x6fc0dd88819102 0x288e07080f49443) (w 0x11aa512c0db07e1 0xf8a513c6690db2 0x28a63fe83e70666 0x28ae07182090475)) (q (w 0x28b6224886d07a5 0xf4c2ed801d02d9 0x66c098416d87aa 0x28c63268130945f) (w 0x32406580c31289 0x5ec0bc80f50336 0x3844ed494580de 0x154e2a985f09467)))) (q (q (q (w 0x28d62108427091d 0x176a359c4270d65 0x12c1fd4a3784d6 0x39c3724a39808e) (w 0x22ca005c00b08ea 0x17a2459c5af060a 0x17aa51dc5bf08ca 0x1a9c17c4a3d8f76)) (q (w 0x119423387e2947f 0x15dc2c583e69483 0x124c1ab84909487 0x186c32f8158948b) (w 0x1b4635486d0948f 0x20641bd82ed10d5 0xe6438f48198f52 0x15542b1486b8ee6))) (q (q (w 0x6c40d485629493 0x1c430786208353 0x250e4a1812e8363 0x16962d285a70f41) (w 0x8ec525c56d09a1 0x293e0658728949b 0x112e33286cd0895 0x6c4a14425884a)) (q (w 0x12da332c213042a 0xaec27b83d70422 0x294609482128d9b 0x294e22f845b0d59) (w 0x9f252ac1bf0a89 0x8043204a57856a 0x6ae28481aa8c83 0x210e10b856d1085))))) (q (q (q (q (w 0x137a52cc4610af5 0x1a8417c4a5b8a02 0xc441ff4a5d8d5a 0x297e0a7823687ff) (w 0x297a530c14f02f5 0x44424a4a5f8402 0x299606580f494c7 0x16a44d983bf1395)) (q (w 0x299e0a78a329397 0x1ffa534c5e70479 0xb8c2704a6b84ca 0x28fe30e8a3e94db) (w 0x20ca537c66d0101 0x20ce26f84dd028e 0x3a538c6c10ae1 0x10da539c031016a))) (q (q (w 0xaaa53ac46101c2 0x226c11b4a778226 0x29ee48087da94f3 0xfb411e4a7d81c2) (w 0x12ca540c8d514ff 0x202a541c1a1034e 0x22e2542c14f12c2 0x199a45cc2f501ca)) (q (w 0x11042eb4a878ca2 0x258411b4a898b76 0x2a045334961829e 0x160c1134a67829e) (w 0x29fc53c4a818ae6 0x29fe0a78289150a 0x84a18ac0550629 0x8441564a8b8236)))) (q (q (q (w 0x2a3e2dc85d8951b 0x22da548c2890bdd 0x48c1094a93887e 0x2a5e134882a952b) (w 0xf4a54cc461091d 0xaec1eb4a9b8762 0x30447a4a9d8196 0x7d43334a9f818e)) (q (w 0x2a8e06c80f29543 0x84a552c0c104f9 0x25bc4b44aa78406 0x118c29f85e892df) (w 0x2aae00e81729553 0x209a556c99d0c35 0x110431d463d8c7a 0x5f2558c2bb155f))) (q (q (w 0x12d2559c11f03be 0x235225ac1250586 0x12520a8c15105ea 0x2ad61c9832f06b6) (w 0x125249bc59b126d 0xade1c982b712d6 0x19c02f86130ce1 0xa140f74ab783ce)) (q (w 0x2aee0e2866c9573 0x185255ec4490bad 0x175a55fc667029a 0x1762560c5bb083e) (w 0x2762561c5bd04ca 0xe412c4ac58226 0x3fa12cc0e10076 0x198c32d40ff84a6)))))))) (q (q (q (q (q (q (q (w 0xa14335425382b2 0xec451642858516 0x2b262d785cc958f 0x1342565c1470479) (w 0x10fc3f14acd8aca 0x2b4622d87e2959f 0x18521bfc44706fd 0x55c45c4ad381ca)) (q (w 0x7040e484d09173 0x20d40b3821295ab 0x210a0b3c201054e 0x1f3a421c1230576) (w 0x42a3e7c8310576 0x33430a404f809e 0x2b6608d87e095af 0x2b6e01d804302f5))) (q (q (w 0x7c0be4add85f2 0x187417a83f295bf 0x107c31d4ae1927a 0x2b8e34d834d058e) (w 0x25ae160896b07a5 0x1fda572c4230ae1 0x119c1f78ae786f6 0x187456d83f295d3)) (q (w 0x11040414adb927a 0x175420f89a895d7 0xec4371883105da 0xbe2418c3790192) (w 0x1874353834d1562 0x2bbe29585d895db 0x29740a78a2b04f9 0xd6c15d82c304b2)))) (q (q (q (w 0xf541eb8a2312ae 0x1eac1d887db06f2 0xa2450a4af181c2 0x299c4718615050e) (w 0x17545764a1582a2 0xde451f86e31062 0x5ea2eac0c30192 0x53402e823d0546)) (q (w 0x30c50a85d50042 0x1f6c1bc8af10192 0x1b8e07087ab0762 0x1c82418c28711d1) (w 0x9ec39246e38dc6 0x3cc49e8a1084f7 0xec41ea848908be 0x2bce02e80f4942b))) (q (q (w 0x1741f9804302f1 0x1a1c1484af581be 0x7242f3820715ef 0x299c471823b0c26) (w 0x3843d5814f02a2 0x54657880c30192 0x25ac3318a4115ed 0x81c0bd811f0376)) (q (w 0x17457a823d0ada 0x5442ea814d13da 0x1eac1d887db15e2 0x2c20a8c6e301c2) (w 0x187447e820901fe 0xb0c12c834d0c8e 0xf5c511895706b6 0xec43ed837907aa))))) (q (q (q (q (w 0x2bba058c0e10f56 0x3fe23289e31506 0x17620a8c1510e41 0x19441642c38b7a) (w 0xfcc07a837900de 0xf5c4ab835b01c2 0x27d40a883b107aa 0x18745178af48bab)) (q (w 0x28fa371c65715b6 0xa2453f823d029a 0xf441ab848b0e4a 0xfcc1bc841f08d6) (w 0x38437186e113ea 0x5442ea80c90186 0x17aa4b5c3b1041e 0x25ac1a64a418512))) (q (q (w 0x38437183f306f2 0x5442ea80c90186 0x27d420f83b1041e 0x32406186e31422) (w 0xde410781510baa 0x27d41d880e107e6 0xd3415a8a3e92d7 0xa2453f823d029a)) (q (w 0xec41f9837908ca 0x16742d088dc94cf 0x6940d0822b0bba 0x19ac0f4817d0236) (w 0x15c40a481ff040e 0xbb4363861b128a 0x2b8c18c806f05d6 0x299c23583490852)))) (q (q (q (w 0x2fc2d88725048e 0x1b844fa83f306f2 0x32406180e10dc6 0xf4c10781510baa) (w 0x5f22cec3b112d6 0x16f413781a1033a 0x2bd45178adc8bbb 0x1a04307865305ea)) (q (w 0x194e37186a70cf6 0x12540378355058d 0x1674392811301ee 0x30c07086e30d36) (w 0x83c0a885d50192 0x16761d8896b07a6 0x1a064f6889715e9 0x8f411d85e71495))) (q (q (w 0x16843408a3f029e 0x1124353c9910e5e 0xde420f846b069a 0x83c37186e107e6) (w 0xd5c1a648978762 0xf4420f88970916 0x1b8c1f98379017e 0xec410780c90186)) (q (w 0x11ac42c86a6912f 0xde4163834906ba 0x1b8c370869b07e6 0x1a9e1d883d3041e) (w 0x2624b5c4650699 0x19ac0f0817d0346 0x11ac2148571040e 0x45c0a4808912d6)))))) (q (q (q (q (q (w 0x186c4a286310c92 0xbb407b86c70c26 0x1bc17582b50636 0x2fc44b83d30d4e) (w 0x1b8c37083f306f2 0xec410780c90186 0x28bc0bd4099853a 0x72414841a382f2)) (q (w 0x8ec2b6820709a2 0x28fc343814f047a 0x1cbc2d086810c26 0x78614e83f31322) (w 0x175c2ef80f10bb9 0xd541ae81e1092a 0xfcc05f82c70ca6 0xa7410786e30d36))) (q (q (w 0x78415a834c83c3 0x118422d8a1107a6 0xde4371859d0132 0x32406180e107e6) (w 0x83c1d889f50baa 0xc7c416409982a2 0xfcc07a8379002e 0x122400b80f883c3)) (q (w 0xec41eb83d5142a 0x1eac4ab81e08637 0xec41ea83d706b6 0x5442eac0e10b3b) (w 0x1776266823c82a3 0x11ac1448631947a 0xde43098a3f0db2 0x9bc0c482908c93)))) (q (q (q (w 0x184c30d86870d06 0x26604c87208ca7 0x674340c90304e1 0x255c07081e08d07) (w 0xec41ea83d706b6 0xd320f0c9f515e2 0x119423385b9158e 0x26444a81e08d37)) (q (w 0x1a9e089849483c3 0x78439c80cb02a1 0x9ac57740998132 0x142c1d5833a82a3) (w 0xb0e13182c28dc7 0xf244ac01715bd 0x6c0be403d8026 0x142c4f048978026))) (q (q (w 0x47413382189207 0x25ae0cf817c928b 0x48c100811d0985 0x15e04580568987) (w 0x14042a484a113b9 0x1b2e35586ca9323 0x277622484410d59 0x28562998517097d)) (q (w 0x249a517c265154d 0x292e1ea83d706b6 0x1716211824f0b89 0x299e06681210fc1) (w 0x95611b82550ae1 0x1e7a553c885046d 0x180c3ae49039206 0xd742974adb8c02))))) (q (q (q (q (w 0x296a56fc5df15bb 0x296e2d584a10a92 0x1e5a571c14f09a9 0x1952577c5f30c02) (w 0x140425d46558d32 0x23ee07188fa8d33 0x51c0a78a5b0f3d 0x2be60a782f895e3)) (q (w 0x95234cc4a10d31 0x296c3c84255840e 0x24fe2de893e95f7 0x289a57ec2870cd5) (w 0x15a42ec4aff93c6 0x7860b281e09603 0x2c0e39281190e25 0x1cdc582c5fd0e49))) (q (q (w 0x2c2610089ec960f 0x274628c813713a1 0x23aa585c29b032d 0x23ec155861501ca) (w 0x254c3354b0d850e 0x2a2c25f4b0f931e 0x2a2e2ed85270ad2 0x177a586cb0d161d)) (q (w 0xa843dd4b0f84d2 0xfca3ddcac70bbe 0x24f407b861d0076 0xd341d881130186) (w 0xf4c00e845b08be 0xd743dd4b118762 0x84a3ddc3b107a6 0xd543534b138ad2)))) (q (q (q (w 0x1efc1d883d31622 0x28fa588cb070d4f 0x96418f816d1062 0xfcc51b898f07a6) (w 0x148c19f416d8762 0xc7c3b9839f1063 0x38415980f700b2 0x20c218fc7db05c6)) (q (w 0x129446e839f00fa 0x1c7c3ed82e30566 0xf4c3ca831f021e 0x19b436348318762) (w 0x15c414384a70996 0x29e05388fb1456 0x1eec36d86dd1619 0xd1c00e80e108d6))) (q (q (w 0x129e1d883d30692 0xec436dc3790fb5 0x1bdc576852e8f77 0x8f4021861511d2) (w 0x29c0b680f70542 0x2bac51b80e107e6 0x1eec51384291582 0xec41e9801d1622)) (q (w 0x129c583898f0f7e 0x29e3df8b11160e 0x14741cf807d067d 0xe7e28389bc82db) (w 0x5b43b982eb0f3e 0x1e6c38f813b0b42 0x107418f8831021e 0xf4c1598b07144e))))))) (q (q (q (q (q (q (w 0xde41718b110f2a 0x29c0f087490fb6 0xbd4324416d8762 0x147426084a10f3e) (w 0x1e6c3b9813b0b42 0x5b41a482c1056a 0x1d2406187db01c2 0xf4c159801d014e)) (q (w 0x2c1c0f083b10f7e 0x66c153416d9622 0x562160c2130cca 0x99c335431f8996) (w 0x32c3a9442984c2 0xec40b683d5014e 0x5b658985da814f 0x274c46a44a7895e))) (q (q (w 0x17d43964649852a 0x2c1c35380a70beb 0x43c38940a78e6e 0x1eee17683f28d4f) (w 0xa6e2d5829b0aa5 0x26a22a9c0e50f75 0x38406480f704b2 0x110c2448445083e)) (q (w 0x1eee18d80a708be 0x107c1d886db144d 0x17d439a80a70892 0x98c15440a78f76) (w 0x168409d839e8beb 0x16e02d80f6873f 0x4ba058c0b10ba9 0xc7c2b845d58c9a)))) (q (q (q (w 0x1b6e1ad83d6863f 0x29e4fa80a70e6d 0x5623ddc9dd07a5 0x28ac47d87bf8382) (w 0x23764f780a69063 0x8f407f89b90e5d 0x27b402181ff0ada 0x1f6c06180c90c3a)) (q (w 0x2fc04c83b101c2 0x16e456384670d36 0x23a639180b1014e 0x8b425e825f1049) (w 0x1d7c2d0813b0942 0x7fc2b6851301fe 0x27b43b08757047a 0x187457082ed0086))) (q (q (w 0x1f6c05f80c30192 0xec411f80b101c2 0x1a6c2dc8ac708ce 0x2644748723014e) (w 0x1cb430287348133 0x26646e80990e4a 0x8ec2f2828f063d 0x2644fa40ff8472)) (q (w 0x56433080808133 0x13340e280430103 0xec41f98a3d047a 0x784053828908ce) (w 0xf5c009832a863f 0xaf452b4605857a 0x13340e280808d37 0xa242f78a7906f6))))) (q (q (q (q (w 0xec41f7804103c2 0x1872020c0a70f56 0xab2040c0c30192 0x38418f48258336) (w 0x23760e48544863f 0x102474c357065d 0xa9a020c099063e 0x234204cc5eb14aa)) (q (w 0x252c153431f8c16 0x26a60d0812e91a3 0x15c436386cd14a1 0x1794146866313be) (w 0x8e432d86610382 0xfb417580ff0476 0x1b1e23382010762 0xd341abc357064d))) (q (q (w 0x1814071861d0d36 0x2c240f086c707e6 0x119c23280410762 0x132c17c4605814e) (w 0x197c2f286a50ae2 0xfb407f823b0472 0x784302885708ce 0xec45848201014e)) (q (w 0xec442489f50082 0x69c49540418082 0x43c07b40a78392 0x7862a684de81ff) (w 0x1252302c37908d5 0x38408987db0ff6 0x1b362fc87a68d8f 0x28fa3fdc0810699)))) (q (q (q (w 0x169c4e148498086 0x12f4018887a9373 0x82c3ef40318982 0x1cb23efc229044a) (w 0x111439a487b93de 0x270e0888712937b 0x12fa027c053009d 0x2702029c535059a)) (q (w 0x119c36b49d38402 0x234614588d093bf 0x138251bc05f01e9 0x7c3fa4a518a7a) (w 0x15cc2bf84c094af 0x8ec1bc884895c3 0x2bb61d883f30f56 0x1f8a584c1cd02c5))) (q (q (w 0x22ea586c4490882 0x12ac1eb48bb8a36 0x2c460e089348957 0x2c5e3208b158476) (w 0x274a473c8e70a5d 0xb8c19f4b1981c2 0x19745294b1b80b2 0xbd4178827c963b)) (q (w 0x2c7e0ab882684fb 0x4ba528c2e314a1 0xa0c57e4a87950e 0x2c860d0868095fb) (w 0xc6c4fa4b238496 0x130a592c0cb0637 0xe6403644c38242 0x2c9e2a584e080db)))))) (q (q (q (q (q (w 0x13020f5c07d03d5 0x138a16ac2d50282 0x16644474b2980a2 0x21dc4d487b0911f) (w 0x2c9e1808b269657 0x25f2046c1f10119 0x13bc49041f18a96 0x25f6091882a9243)) (q (w 0x2942596c205042d 0xa645854a51828e 0x24be280892e8533 0xd4a585c61b0851) (w 0x17407b4b2f88fa 0x2cc608984d680bb 0x5ea599c11d0425 0x102c459406180c2))) (q (q (w 0x17162e985c49167 0x2c9a029c51700a5 0x168416a45d38a16 0x7c628581f085ab) (w 0x272a530c4f314c1 0x168c51449cb8812 0x28860aa8a209453 0x7ba418c0051061)) (q (w 0x92c32941ef851a 0x2c9e087899a8ca7 0xb8259ac121042d 0x22a419f42e1805a) (w 0x3fe03480fe9153 0x241a59bc059067d 0x241e25085030aa2 0x3843ed88490479)))) (q (q (q (w 0x212647d83b10192 0x1d1a0f5c3ad03d5 0x1d1e4c6874509d6 0x1e8259cc4f30e61) (w 0x21fa59dc74b09e6 0xcc4431487f8542 0x167423388488663 0x1e822cec9f501c2)) (q (w 0x1e42424c79d09d6 0x96451f47dd8fba 0x3843ed80f708be 0x30c064811313ea) (w 0x13ac49348638762 0x125401d886306aa 0x3843ed86c701ee 0x7402080c30226))) (q (q (w 0x1b1e1d883d507a6 0x1dc2431c87b1301 0x1e6243dc4f709d6 0x1dbe43d876f09e2) (w 0x19923ccc60110c5 0x2972332c18b04c2 0x11541a9486386f6 0xbc1f0445588a2)) (q (w 0x2cf616d8823147f 0x8c259fc26103d1 0x14144074b4183b2 0x4f441145058942) (w 0x77453b4b438942 0x2d1e1018214968b 0x28f429e8a6d14f9 0x29b60708acb01c2))))) (q (q (q (w 0x291a5a4c2890a1a 0x92c1294b4b8772 0x1ffc0e082590342 0x1f84320823b1446) (w 0x1f525a6c0e10402 0x294642789db14a2 0x276c1f8828f1695 0x8625a5c0e113d2)) (q (w 0x2942412c267104a 0xfd2528c46101c2 0x39411d8b4f8086 0xb5e16b835296a3) (w 0x12e25a9c1130551 0xfd43ea86fd06f6 0x1fcc14588188973 0xe3c4a483b71476))) (q (q (w 0xd5419546fd88c2 0x17606f805c9033 0x1f541f881c90f5d 0x274c39244b98972) (w 0x2acc3314a3b81c2 0x1d442a2806f0dfe 0x140410381490e9e 0x28f423384e90a16)) (w 0x10dc5368239047a 0x1d341448b490e72 0x180c07084c51476 0x86f))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1026920227353051177),(3,140203034378340),(5,1040455223477985427),(16,2751725575),(21,68725181653069),(24,604184865318429938479321612437),(30,468396903785209861),(32,66527433515093),(39,999908529421893767),(41,125907840344228),(43,7305658333200229924999),(45,17593662578695),(46,47831507533831),(48,3837251556495415623687),(54,3837359656632179826705),(58,4021840617514677665836),(60,4021840617514879008812),(64,224855832305670),(65,68725651497020),(67,68725651152941),(70,936844940499099784),(74,118207634522244),(76,906210496653136089734894305340),(77,6493974569610130817159),(82,10404378035472652779547),(83,33551713172779043142451252),(85,155037179535383),(87,1148555359436914878),(88,5839167508),(94,136903559970902),(103,468429889805295621),(125,69823350874150),(127,35736879546385),(130,7674638251220450508936),(168,563017030409134125),(179,292768064666509353),(182,563000534983155748),(185,3099287204209620992004),(199,220455974060076),(201,572025876515348512),(202,1135012671898640556),(209,722988418703555085364703068164),(212,1071984268623061157),(213,1121527164602957921),(214,9002839869819446468756),(215,1013428127551529110),(216,21762140573662811898560516),(222,623995532539951399431013286036),(225,3355828239),(227,8117540287063462060180),(234,74357498236005667501834374),(237,468430992672219143),(240,9076843046387410395302),(241,292766964148076561),(244,1819489987478298665),(245,905319743711608977),(247,8523726907),(248,1108012517094449353),(250,26642407428),(269,29139205685253),(271,40134926139414),(272,1067421839351357493),(274,846777897163456660),(279,109413085282471),(280,571992890025566240),(288,1148553160883421371),(296,37782769240639187515318308),(297,30829748429675369062522886),(298,53881573171238),(300,5838544903),(301,9076897086833086128283),(302,192970331111500),(313,8560262142083443769477),(314,106115557138606),(315,139100905971886),(316,130300517253180),(317,139100905971776),(318,31133160660864922755940356),(319,495453140528439334),(322,1819524072808636460),(329,12953575596),(330,495453140528439366),(332,17114325164),(333,1148555359436914863),(343,34088216174613),(344,7121298999747529801873),(347,31435797993689342836023328),(352,2028401911310838193864330094723078),(353,68726725025851),(354,1040449725718405270),(359,70125667467949770584162437),(362,8560320698774204096645),(363,1031444175731146949),(368,1026937276964839565),(381,1581180),(382,807168341448901064183173947460),(387,9408879931166014644374),(390,74357129229057803783684231),(394,1035941177416278183),(397,53332153114644),(399,15100510272),(408,954878033323925636),(422,224306412503116),(427,3837341644433029382212),(432,1015872),(435,995412079304810661),(439,130303671771268),(447,563003284902903825),(448,563000534983155732),(449,9187519004480523280552),(463,1040457421158785193),(478,14351972260597132320786),(486,53332555767872),(493,604184865318429941228973097109),(496,990910679573102740),(500,4161183766),(509,999917878962077846),(511,9076838537839242788999),(512,436895898267099168),(530,3542193743102302847003),(532,1819489987679658030),(536,5839044646),(539,1139537711398379607),(549,3542193746401240399948),(554,139103053717710),(581,468418346611146793),(591,213861857525859),(595,37782953708079374922121269),(596,9076798001593969721415),(597,3726688205987186515988),(602,3837377684775725506565),(604,38387158331941711673212932),(607,1062977070777794724),(609,38385534833790349327089670),(619,40134926139412),(620,454903698095939622),(621,8456732736),(624,1071984270166769830),(626,563007134804648013),(642,1040457422299799716),(669,136903425753172),(673,9076798001593969074199),(681,47834259333127),(701,69827377741886),(718,38387158358963310243151934),(722,136905774579814),(729,563017030140862524),(737,572024229395554366),(738,1837537925454864445),(742,9076811516241478590614),(744,37782953708079925550268453),(745,127007486189734),(746,14315123785353289572356),(750,499956188252192790),(762,562985691710447648),(770,12913288357932669026375),(775,213856219611140),(776,4649007398023202455628),(777,216055242866692),(778,218254266122244),(779,454914145604149268),(780,213858904293420),(781,222652312633348),(782,224851335888900),(783,81919790981188),(785,3252489),(786,3350793),(787,33539064479766),(788,468427692459982865),(789,68723839295520),(790,572024229395554336),(791,9408947493957323702462),(792,572013782290120726),(793,9076798001594171441302),(794,3350799),(795,562985690770808864),(796,103908211408928),(797,50583642480708),(798,2535558722512147150374194114510852),(799,140204376555640),(800,5838979125),(802,3318043),(803,3350811),(804,906210194384796718875747663942),(805,3318049),(807,3219749),(808,3252517),(809,311980235037594164794558038020),(810,2662693),(811,3350821),(812,3186983),(814,3252519),(816,3350823),(817,216057927548972),(818,247607655078599311672366743558),(819,217707194990636),(820,216060075294796),(821,222105241501740),(822,224854020571180),(825,3837377671030823256069),(826,563003286044188704),(828,1004420927289540672),(830,468430988847120392),(832,4575080794195117850668),(833,4575080794195117875246),(834,3187007),(839,3837377668281373466665),(841,3219781),(842,3252549),(843,563017029805285453),(844,1099008066954502340),(845,27203967239142594794635270),(846,56631627472937),(848,3252551),(849,3285319),(850,3318087),(851,9664208929),(852,220458121805900),(853,222657145061452),(854,217709342736460),(855,14942268070955837972498),(856,14647120165776485146642),(857,14757823148216879308818),(858,1040453574143418569),(859,14631444681),(860,604183655912936430039030988932),(861,981902929958609095),(862,3318097),(863,138553499295951),(864,218259904036963),(865,73752444949314404689027219),(866,15052948535398095282194),(867,4464548965584940474433),(868,216060880781411),(869,3763586205431351590988),(870,138555176239228),(871,53332488609824),(872,191870819483724),(873,968391031363379333),(875,69827377741889),(877,418881500093194260),(878,3318111),(879,1026930674324283433),(881,8523409190730717511876),(882,8523395679932774531204),(883,3252585),(884,3285359),(885,18135842856281025699545094),(887,1031448024021803144),(890,3837386693622905561120),(892,2990417),(894,2576106206328508799086465057439748),(897,9371972920119112179817),(898,9298185943824139755625),(901,73752518749803148616515732),(902,3136320334185749331972),(903,1824027674583752780),(904,465521072037195040879723323460),(909,8486529173794392449040),(931,1035953269896061033),(951,1035953272043544681),(972,16979255381),(980,463922444504809545),(981,51682885672982),(982,563009333223923780),(983,69825297276990),(984,5704745013),(985,463922444504735766),(986,1071984270166614182),(987,5838733332),(988,40134322077713),(989,14610384303066133938244),(990,51682885484566),(991,10847144917140509089798),(992,9408839395470833500310),(993,1121523864994226360),(994,73752444949314405024301189),(995,7969952822025367494789),(996,8006751685094735937600),(997,990910679572062229),(998,616568497283720817802066059390),(999,3837377681477190885412),(1000,1783495277937418316),(1001,8523368657784919367830),(1002,572017632124526614),(1003,73752777004220180550230217),(1004,999917878962102407),(1005,5839142982),(1006,8486529217774857560160),(1007,73751411801025943365296276),(1008,3557064724),(1009,3320765255823988736044),(1010,9002970478057333629075),(1011,69827243286566),(1012,968384434159108228),(1013,9076766467046702309459),(1014,5838733320),(1015,9076770979996205916295),(1016,47834460618772),(1017,69825498669118),(1018,382843355748802580),(1019,69827377872990),(1020,495453140528414761),(1021,3320796782122099712006),(1022,117110136283270),(1023,4026966036),(1024,9187586561773334503608),(1025,74357940935342691024781490),(1026,121508719468666),(1027,69827377725500),(1028,69823350833184),(1029,69823350849574),(1030,572025878327337013),(1031,8560320698775009566884),(1032,74357940935341590908985522),(1033,103913848479780),(1034,68725651243059),(1035,12818202662),(1036,3837287601237500936200),(1037,201766424133708),(1038,4095636601008770613294),(1039,436900846203641888),(1040,3837386691975651647561),(1041,8560320698775009263749),(1042,292763115857379348),(1043,2140029502323630850052),(1044,68725651431484),(1045,4026966052),(1046,30226466255621554296102916),(1047,554002134774620196),(1048,1324114371378741267),(1049,9076870068535266394199),(1050,4161183782),(1051,130300517498972),(1052,1121517267924459668),(1053,130300651741276),(1054,54431530385428),(1055,8523227183),(1056,563000536660975669),(1057,3726625148993387438100),(1058,8412616123095850721344),(1059,9003056068993060806852),(1060,9371981942711529709673),(1061,140204578291884),(1062,6308945990),(1063,69825498636358),(1064,1108005919353659542),(1065,10133700616),(1066,3726571094801937383432),(1067,5839167558),(1068,69827377856604),(1069,68725181521973),(1070,4612154448320548937801),(1071,604184865318429912086008791125),(1072,3837377677628094857224),(1073,33551455035462749084246022),(1074,74357940935341591244529842),(1075,896271856083435561),(1076,201764276387884),(1077,9298059812248247607377),(1078,563017029805252677),(1079,2147549191),(1080,468414496642506790),(1081,2039934),(1082,1040433780048076967),(1083,5704687652),(1084,9076798002144061571143),(1085,1035937873579024485),(1086,137997098778716),(1087,4538191810746502094868),(1088,495453140528119846),(1089,563009333223923732),(1090,68726725247027),(1091,3837386691975785865248),(1092,2039872),(1093,563000536661000252),(1094,32946918275626545650696196),(1095,1139538264443338916),(1096,382843355278901268),(1097,46732801359908),(1098,468412297619251205),(1099,468400752277233669),(1100,12885696545),(1101,69825297104947),(1102,9408965512754617868478),(1103,436895898602676292),(1104,1148553160883396798),(1105,47834460635158),(1106,38387896237737305700835372),(1107,3557081110),(1108,70125372288515545212649494),(1109,4058752127208035762198),(1110,117112149426308),(1111,46731995906053),(1112,1121523316177813670),(1113,1040455223679312073),(1114,136903425769556),(1115,38387490413869084560539692),(1116,57181517570055),(1117,9187586560124268249257),(1118,1121523316177961144),(1119,896273507364388902),(1120,1035937873579024425),(1121,463918595878494230),(1122,9076843046387410083975),(1123,1022420481855627428),(1124,1022418282630906004),(1125,4161232934),(1126,1040457422433992870),(1127,7674750854956036792455),(1128,572024227247915055),(1129,136354542370936),(1130,544992186539229222),(1131,9335151509363249086587),(1132,9076870068535266418886),(1133,69827377872958),(1134,1648378493358686271),(1135,2211030262614319319231187575676989),(1136,4021863141561068118101),(1137,60480052568105),(1138,68726255427661),(1139,4021840609816753848364),(1140,3837341644433029365768),(1141,3288719382),(1142,56629211316271),(1143,490942942623146004),(1144,224855832395784),(1145,56628204453895),(1146,31131979902594524645572612),(1147,1148544913740849353),(1148,572010485097603104),(1149,5838979091),(1150,507923),(1151,55531511914501),(1152,5570543638),(1153,77078319064778147395240038),(1154,4575067281746565644332),(1155,1148554809681158351),(1156,563017030878896181),(1157,14429642884),(1158,1035950524204638342),(1159,9187451443338951557268),(1160,9187586568371612352696),(1161,468430992672604201),(1162,1139528917520589001),(1163,8117540287063797440645),(1164,14967038156),(1165,4990042280206309504225034221305990),(1166,609136020532996765652469596294),(1167,27490542338055),(1168,486445391383175204),(1169,218256413868036),(1170,8191327264457543008388),(1171,30225949719762040749342724),(1172,563003285440167968),(1173,2361457992901419450412),(1174,9003056068993060610221),(1175,1099008066954502308),(1176,30528771529027799841030148),(1177,4648867771589467684908),(1178,4648867771589669011500),(1179,9335043411426850447508),(1180,9076770979996407218326),(1181,1121527164602982497),(1182,224855966539780),(1183,68726054076475),(1184,68725651243067),(1185,30224768984008543076139012),(1186,292763115857453076),(1187,9408965508355497582782),(1188,28413077566733106960474116),(1189,69827176046639),(1190,1031445275377049801),(1191,8449622216635707965641),(1192,4575283472122610548785),(1193,563000535318634528),(1194,9003002018100078477460),(1195,52232909922324),(1196,9999482888),(1197,9224493560170953719986),(1198,9003002018649834406021),(1199,4575283472122610548780),(1200,468430990793490473),(1201,9187469459386929922181),(1202,1044961021658693796),(1203,167679415926828),(1204,2361444477154332344336),(1205,4021858607171692167176),(1206,3320778767723590647824),(1207,38385756176707584581222416),(1208,27491079413798),(1209,70126147119322284692897928),(1210,56628204609558),(1211,53330676203540),(1212,8302034753247350694048),(1213,25390246441303524251942918),(1214,55529364168745),(1215,9076798001594171465878),(1216,2072702),(1217,9408884439714182586569),(1218,53881573187643),(1219,67076786634805),(1220,4464440867097980248072),(1221,8523368657784919343254),(1222,1035953266741813289),(1223,68725651284027),(1224,140203236565190),(1225,70126147096801536703266948),(1226,3099287203109908037636),(1227,8449581680390569533588),(1228,69823350931504),(1229,40134322061329),(1230,544992186538844167),(1231,1135029716073300092),(1232,486445941273698372),(1233,9076770979996205965462),(1234,468429892825489444),(1235,1121518367436087446),(1236,10773348932546904498180),(1237,69823350931488),(1238,9002984002601856114836),(1239,9076798002144061571207),(1240,999917878962151559),(1241,1121518367436087431),(1242,572025878663061569),(1243,123709488177287),(1244,9187577554024525136041),(1245,8449581680389965119635),(1246,138544975421525),(1247,8781695141207319584934),(1248,69823350849558),(1249,9664471073),(1250,563003285440045109),(1251,81922005409845),(1252,1031442526463713481),(1253,75264118773201901591314632),(1254,9076798003793396162710),(1255,9003074085041039106244),(1256,125907236135081),(1257,69823350874134),(1258,9003087595839921340580),(1259,9335178535360133562461),(1260,562985691710398496),(1261,51682885287958),(1262,1783494178157273166),(1263,572025877991907393),(1264,1148545463832068262),(1265,4685878361574743728172),(1266,1842018980395655174),(1267,563003285440069692),(1268,6308945982),(1269,563000534513369133),(1270,47834259144711),(1271,69825498636373),(1272,1148544913942175945),(1273,9002961468658854166676),(1274,6308946005),(1275,1031442526463664276),(1276,4021858626415561875526),(1277,27204004159657838140555282),(1278,631423777755100336306609701014),(1279,572025879535558743),(1280,8449599694789079015572),(1281,74357498236005667703169159),(1282,563003285440184340),(1283,9261364524271848161428),(1284,4685909891720273322016),(1285,53330676514864),(1286,5839044627),(1287,55528894308372),(1288,1837521980522930254),(1289,56631627259945),(1290,1139536613296603300),(1291,454892702778163205),(1292,864744459668365334),(1293,47833655091220),(1294,56630687899667),(1295,4094124070),(1296,57181517258799),(1297,5838635016),(1298,51682885648403),(1299,4649011904371877331020),(1300,66498779337646440900370566),(1301,5838782483),(1302,563017029335531597),(1303,68723436593188),(1304,14315123789751604518916),(1305,6308945958),(1306,53332421533776),(1307,40133650972679),(1308,999917878961578119),(1310,69826370846742),(1311,8117540287062857785477),(1312,69827176546369),(1313,1022438075987951764),(1314,53332622811168),(1315,30829305680793252013326340),(1316,628944875140655635248625090734),(1317,247613700556333164107648778244),(1318,495453140527923222),(1319,14227513365),(1320,1044962115666583639),(1321,1783478785128718412),(1322,1648378493358686257),(1323,3136216737647807332357),(1324,572025878663061566),(1325,140203236565158),(1326,30830929165428868883472390),(1327,56629010014249),(1328,544992182982221832),(1329,53332488618001),(1330,46732801130504),(1331,46732801286149),(1332,572018181947047958),(1333,68723436593172),(1334,1044962115666501694),(1335,4095636594410358423596),(1336,14647264289761727758386),(1337,108312298430598),(1338,69825498636353),(1339,53330676531248),(1340,69825297104934),(1341,47833453936662),(1342,5839044670),(1343,4685941425714160476201),(1344,1112492474403037348),(1345,468429893160902701),(1346,4685941425713019625513),(1347,30225285519868054475153412),(1348,68726725238869),(1349,574473396463276071850569334837),(1350,2398315446753254703125),(1351,69827377856572),(1352,69826371108929),(1353,2576175538225075449395465706487852),(1354,454896551270432809),(1355,68723839246372),(1356,572010485164728400),(1357,50583374045252),(1358,454910297112125493),(1359,31131979916107522685370389),(1360,261234070107906052),(1361,2147647507),(1362,27203708975707365268570116),(1363,563009333223735334),(1364,572024229798355023),(1365,3099363781346339233798),(1366,122408203811973330150506500),(1367,68725584339012),(1368,563005484866117705),(1370,3837359658831538552840),(1371,180754056774254434498985984009),(1372,69826370871355),(1373,1842033274382549031),(1374,563017030879060045),(1375,17531121683047830522052612),(1376,68726725271643),(1377,68726724976693),(1378,563003284097843253),(1379,563017029469773901),(1380,8523409194030192042134),(1381,11207688214),(1382,554003234286264358),(1383,309514329703916443748513726508),(1384,240189082819664412155060797484),(1385,1787976882365546500),(1386,468430992672546863),(1387,14647097629632178044934),(1388,11073396756),(1389,16979329088),(1390,1639370194458026028),(1391,110016861721360227189096492),(1392,1112516666678870180),(1393,495453140528185385),(1394,441403896880578610),(1395,572025878461669447),(1396,572025877991931983),(1397,68725584339004),(1398,252566065287064973457032888324),(1399,16979574880),(1400,9408974510600371904551),(1401,22541464928263),(1402,3837314625581896466439),(1403,14462814842529937571886),(1404,98530332314965985013850118),(1405,9408870925062982385760),(1406,222105711403052),(1407,29017724957491957525372972),(1408,68726724984883),(1409,10805051408),(1410,2089024),(1411,1032256),(1412,126455716831366),(1413,19647295310230786880356356),(1414,37782363340203724858834988),(1415,563009333223759925),(1416,4648867771589668995111),(1417,67623992074276),(1418,38083524784862568810643478),(1419,311987186397950437611635310614),(1420,69824827367477),(1421,8560226109437797523465),(1422,1328615222764298316),(1423,31131979884579026288918532),(1424,4575080794195117850661),(1425,4575080795294830805029),(1426,53332153114677),(1427,40136536653841),(1428,74357498236005667501695111),(1429,10773348945741916471300),(1430,29139474219027),(1431,140202699505868),(1432,436889300391763988),(1433,270245118056177705),(1434,238718270792957957),(1435,8560226109437932765193),(1436,126451958226985),(1437,9371981909726180876393),(1438,70126147164368727669645445),(1439,14905261979071758606377),(1440,571992889958408224),(1441,8560329707623531487365),(1442,436884902143975441),(1443,32989308690452),(1445,38387158331941709458489348),(1446,459414994304696340),(1447,423386196346060807),(1448,51682885386247),(1449,53330676531260)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752634,get4 s2752634 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752634 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3844ed8b4f1695 0x1d36546817c8e73 0x10de2f984370e6d 0x11943a7c3b707e1) (w 0x28961dc8a248ea3 0x28ee14781491069 0x862072c0e5123d 0x1f2e091868f0f96)) (q (w 0x265a48fc599125d 0x14cc1688517139e 0x8144bd49cf8b36 0xf041ef42058432) (w 0x25d24bdc59b08a2 0x13ec0be49758402 0x19743804a8d8246 0x53c17584309567))) (q (q (w 0x2d2e05980d49693 0x19aa5a7c2eb0f21 0x9ec3914b55851a 0x1b46368844c84f7) (w 0x1a3a5abc6030e49 0x8160918a95040a 0x86a5acc0651279 0x254425b406580ca)) (q (w 0x252415f8125019e 0x1244247811112da 0x282424941258da2 0x1e642e78124857f) (w 0xfc2092c72109f2 0x4944a4c3b701c2 0x124c5048736824b 0x2d5c08981250be6)))) (q (q (q (w 0x4940898a44824b 0x118439b412596ae 0x4962f9812512a3 0x229215fc461057d) (w 0x1bf43d4889703be 0x44c24982bf09ae 0x36e23083f101b6 0x17a2092c1250e5d)) (q (w 0x159c3d782bf91ba 0xb8c1f688a88dfb 0x1b441b9884c87db 0x291424987990b9e) (w 0x291406d87368da3 0x1b441db84230e4e 0x1644ac40db8922 0x145c25d833f1486))) (q (q (w 0xfbc17180db05a2 0x17cc29986d1076e 0xe34248843b0b36 0x2d5c09287210926) (w 0x36c230898081b7 0x1cc206dcb570226 0x1c9c16884bb0942 0x1c8427e84f309d2)) (q (w 0x49429980db0b36 0x4960718ad281b7 0x18721f7c58509cd 0x562211c0c70182) (w 0xdec26686fd1566 0x36c0b287370faa 0x3841fa804307e2 0x139e352865e81b7))))) (q (q (q (q (w 0x27a44ed81c101b5 0x17cc4a880e10be6 0x1474168833e81b7 0x1b4628e880e8d4b) (w 0xfd23d4c4f70ebd 0x1d7a3d7c9db098e 0x1cba426c76109d6 0x13c43ab48a589ee)) (q (w 0x13c43ba48a98ec2 0x204c2f048dd8f42 0x46c2c2859b1486 0xd14025833a9027) (w 0x256606d8ada92a3 0x2bba461c9011185 0x18c453e490181b6 0x256448080e10512))) (q (q (w 0x19ce03386728c63 0x1352480c01d0655 0xfd24acc8ab046a 0x38453e88ab0bce) (w 0x1996101866492db 0xcaa0bfc17f0689 0x1b6430982b900ce 0xedc1be846b144e)) (q (w 0x22e43ed88ab07ea 0xae650e82eb01c2 0x29b206dc0db0e59 0x144c50146d98512) (w 0x126245cc58b0b02 0x180406d4499821a 0x1ed40e7818281b7 0x3c43a8197118a)))) (q (q (q (w 0x73e2c1820d0416 0x10da2c1c96703cd 0xa243a54437841e 0x170414685ec8f6b) (w 0x23160658b3090eb 0xfe246cc54b11b1 0x15540d445798af2 0x6a60c8834f074e)) (q (w 0x1e522aac149157d 0x155449149e98c0e 0x248e10080c1018e 0x137213fc15504fd) (w 0x1d6a117c4df045e 0xcb2501c75901b6 0x3e2504c0f70a86 0xbfc1fc4a45806e))) (q (q (w 0x21540dc817c94db 0x26820bec12300de 0x102c53648558576 0x162c1fc4a6d88e6) (w 0x15e62b985789567 0x2afe07b801301e5 0x10c60ab82f50861 0x18da095c12b0965)) (q (w 0x263c333463783be 0xdc4984ad392a6 0x24c647f80f301f2 0x169c250850309b9) (w 0x264402a8a5a95b7 0x2cce1368b329663 0x23260a088c91045 0xd325adc1a102ed)))))) (q (q (q (q (q (w 0x5c3864b5d887e 0x3e41ec83d5006e 0xec2694b5f81e6 0x26764ce80f70072) (w 0x209a475c8eb0555 0x2afc07b82070072 0x23f44758239047a 0x2d8e020875a96c3)) (q (w 0x12fa5b2c5030981 0x85408d85690442 0x2922110c2690432 0x1de21a7c34f06c6) (w 0x1d02524c79901b6 0x1a843334b678002 0x9543314b6985ee 0x95617b870d0d3e))) (q (q (w 0x47c490819f02ed 0x8ec1038662823f 0x9542a381db0dfe 0x14cc48f42558082) (w 0xd5e1ad835685ef 0x28f212ec25d08d1 0xde43f1491f8512 0x2b5e0628ad69243)) (q (w 0xbbe0ab82ef09a9 0x3145b5c3b507a9 0x21e622c887896db 0x2b125b7c82907a9) (w 0x32430d4b718502 0x10244874b738186 0x2dd62d183de921f 0xf9a5bbc50f03a9)))) (q (q (q (w 0xf9e2d1843b0ffa 0x26ba5bbc5a716ed 0x11c44d74b7988e6 0x2df6060861296f7) (w 0x289240ac8151529 0x1e9a54ac831163a 0x294c2484b1d888a 0x1fb603787ec94a7)) (q (w 0x2dfe3ba8b490f41 0x2e061c984470929 0x28fa5c1c30b11b1 0xb444c940338066) (w 0x211e28a8846947f 0xfd251fca3f132d 0xefc4874b8588be 0x2e1e0738850921f))) (q (q (w 0x19f25c4c0bf0fc1 0x11bc247467d80de 0x17c01f80f688df 0x2e360378a089717) (w 0x282594cb2903a9 0x1b0a083c09d020e 0x67c15646c38b46 0x17c4374b8f834e)) (q (w 0x1b0e1e186c290df 0x31c5c8c2650aa9 0x1f844158b330182 0x29725c9c2010476) (w 0x29761f883f306f2 0x259e0f3828312cd 0x19c406f805b03cd 0x6ec33586630c36))))) (q (q (q (q (w 0xe6a02dc2ad0552 0x19c624a849106ea 0x2d9258acb150471 0xb5a5b2c5930942) (w 0xc143714b9588f6 0xf0c06883e28dc7 0x1f3456d4b978b46 0x12522d2c4a10b4a)) (q (w 0x1b923e6c4450056 0x2406a46e59216 0x2e6e10385549733 0x2e76146828f1255) (w 0x2dc1fe84350b21 0x16bc5c140b78166 0x2e0e29a8698886b 0x18525cfc35305ae))) (q (q (w 0xb7a5d0c06700be 0xf8c1b183370b3e 0x4f436842df87c2 0x26445988312866f) (w 0x2e8e1b284568da3 0x15bc1da85550475 0x2e761448b9c974b 0x3e2494c1131251)) (q (w 0x6603180970032 0x20b204bc1db11e5 0x6c1eb41db803a 0x227a416c131057a) (w 0x140421a489f856a 0xafe15f85ec886b 0xe3c2f4837b064d 0xe3c24748f388c6)))) (q (q (q (w 0x29c3fb4ba788c6 0x15ec403824b0bae 0x2a44fd40a78b72 0xc444c540a9884e) (w 0x27ee08989aa9317 0x1a9603b83030d49 0x26cc4d380b3001d 0x262e074898a9367)) (q (w 0x68425b4ba9877e 0x29e36b80a6896f 0x10e25ccc00d1731 0x10e2539c3df14e6) (w 0x6741554bab8aea 0xa245b089fb175b 0x4443dc4baf8226 0x167c16d89548f73))) (q (q (w 0x2d860ce8b609763 0x10244b189b31071 0xdac16e4bb3877e 0x31c5be402d805a) (w 0x31c00a87e085bb 0xf24401436b8436 0xf261e488109007 0x2622408c5a11259)) (q (w 0x1bec56e492d80de 0x167c16b84ba9313 0xf045cc83e495bb 0xdf420f881c96fb) (w 0xa9c2f685eb037e 0x201c2dc890906be 0xd643f14bb584d2 0xab415485df0376))))))) (q (q (q (q (q (q (w 0x1efa5dbc953131e 0xbda273c2f909ce 0xd9e299869906ce 0x176404c835f1035) (w 0x176c20f85b9100e 0x236c2bd837d0b72 0x169628185a48133 0x8f22a9c56f0aa5)) (q (w 0x206e0708a7d098e 0x8ea5dcc0eb0551 0x21a23dfc2390f7e 0x8f2434ca55107e) (w 0x67c2ec4bbb81c2 0x27e25dec26b054e 0xd5e1ab885906b2 0x27e62bd81c90fed))) (q (q (w 0xe2c02681d302c1 0x141c5a1404d89c2 0xe2e26285a483a7 0x23222d2c5a30fc9) (w 0x10443eb47e581a6 0x232628088d88faf 0x211a1e2c3c516f5 0x102c37145938b26)) (q (w 0x211e27b88608dc7 0xd3a273c04309cd 0x13bc08f434f86d2 0xda61728b84823f) (w 0x2cb2277c4f50cf9 0xa1c475467d8182 0x2366275899c90c3 0x23ae3b984f10f3d)))) (q (q (q (w 0x26763cf84eb0f35 0x8ec3f0816b1699 0x38402080cb0402 0xf445458b0e965b) (w 0x1e9a1e8c2690566 0xf4c4ee87650db2 0x228c17182f31322 0x10427483b10f32)) (q (w 0x204115893d047e 0x1b9c37880bf0192 0xc64252816509fe 0xb5440881cf098a) (w 0xacc02084e90942 0x1fc42d0813b073e 0x19a20e7c39f0566 0x2cb43aa42f388ce))) (q (q (w 0x2b1c23282f28dcf 0x1e643a985b913ea 0x13142fd86e685e7 0x32c5a646e7839e) (w 0x1bb40e786e705e6 0x104252816509fe 0xf520e7c4c50632 0x1320edc3d303b6)) (q (w 0xeac2a584770602 0xbce1668b82809b 0x1c92180c7990e69 0x11de02084e90db2) (w 0x237c31d44ff8c16 0xd242208aeb1512 0x1341a9463b8762 0x1360e7804109d2))))) (q (q (q (q (w 0x158c26f81cd045d 0x7342a48736839b 0x13429a82f30ae6 0x12841d5804109d2) (w 0x202026c4ff039e 0x1b841ea856913da 0x289c2358449145a 0x12144fa88a306f2)) (q (w 0x3843cc87a70762 0x13420e85fb039f 0xbd4040404d89fe 0x8be3b0834d0162) (w 0x104144881b0b39 0x8ec2b48a2c85eb 0x1043b084c7045e 0x38445183790762))) (q (q (w 0x18543dd422f93ea 0x17ec31d81ce883b 0x11ae18084a50632 0x13430582f5045d) (w 0xc0418c84a50c76 0xacc59b404d88d6 0x10427487f101ea 0x1c6a117c8a305c6)) (q (w 0xfb419f810f00fa 0xcfe171874709d2 0x16419c849901ed 0x2841a782e08673) (w 0x1c6c2fd81fb03d6 0xeac274810d021e 0xec3fd40a18e8e 0x112419c80a101ee)))) (q (q (q (w 0xacc1e9843b0882 0xde422c822f067e 0xec41e588a30f56 0x2674305884d0756) (w 0x1360208799009a 0x110454488e10c75 0x38402640a18082 0x1e72026c60b08ee)) (q (w 0x2840e741eb8bf6 0x1e6402685fb0f4e 0x13c4398404d8632 0x1b2c2b841cf8e4e) (w 0xb860268726845f 0x228c11780ad0d35 0x1fc41ea831d0882 0x10427b8ac70762))) (q (q (w 0xd3423282be815b 0x20405643398e12 0xec457482e10672 0x1e6438285b9158e) (w 0x17ec26280410e06 0x37c45140ad809a 0x2b617080ad05da 0xbd419cc60b0ead)) (q (w 0x37c45182ed0eea 0x2b4252804d0bf6 0x324061841c815b 0x1f6c05882e5063a) (w 0x2b402083b105c2 0x1e9c36c831e815b 0x2b402084e90bf6 0x10402681cf0f32)))))) (q (q (q (q (q (w 0x2a3c0d2882a809b 0xb341a940ad84da 0x2c637184351166 0x176a06fc1910329) (w 0x2a8a0c8c5bb083e 0x19c02f861d0102 0x66c259408191e2 0xb864b88176832b)) (q (w 0x2322126c24d0c4d 0x12842c98353061e 0xcc40e642e58b4e 0x16bc26e81410276) (w 0x140434c892f0942 0x38452e41cd8b42 0xc7e2638aec85eb 0x1df2198c2431371))) (q (q (w 0x2b9a19fc79901b6 0xdd43fb434f86f2 0x18c439a437786ee 0x72426a441d8e52) (w 0x241c368446b8382 0x1e7c5a4877288ef 0x13560a78bba8933 0x13761e0844f129d)) (q (w 0x1c7a27fc5570be1 0x13343ea45938222 0x3844b684610b3b 0x139c44f8a948b77) (w 0x28ac47d88a3098e 0x38e02083b101c6 0xf541d983b50d35 0x18243d144c787b2)))) (q (q (q (w 0x18e03181e689cf 0x2952313c36b1615 0x170c0ac86610e12 0x24141278a1f1572) (w 0x18ee22385d68c63 0x236c13185c310d1 0x18c40ce82890b72 0x2ebc06e8627033a)) (q (w 0xa2447e8809107e 0x2682313c11313f6 0x14240ea463189d6 0x17430a8a5283ab) (w 0x3cc5ac80f88cc3 0x14ac5418a8e8d37 0x1b4623089f88d97 0xcb2370cabb0e11))) (q (q (w 0x1c043348ba11032 0x2af22a3c5470dfe 0x16e452046e38a52 0x1bb65b9866a8dcf) (w 0x162c4c98025101d 0x1c0e2228a9a8de3 0xd3238dc66d1311 0x117c40f47478102)) (q (w 0xd342978a888ea7 0x2e3c54747558df6 0x1aac38382be8f77 0x20662cf892e8fe3) (w 0x20ea0dac02d0369 0x2edc24a481b8876 0x111c34b848e903f 0x7f41d688ce8d2f))))) (q (q (q (q (w 0x20ee336875483fb 0x15ac11d854309a5 0x18622a1c56f075e 0x16ec4ed4869850e) (w 0x14d42b145bb8f5e 0x6ce0d9836e8f5f 0x1d521b7c04902c5 0x37451b489f9562)) (q (w 0x3845348a329167 0x233e38683d69193 0x1c8a170c14905c1 0xd6c436427584ea) (w 0x53c3f385ea86b7 0x36c39a47e78512 0x237e06c88f490db 0xf161e28b7906a5))) (q (q (w 0xafa470ca2b1329 0x140440848fb8b7e 0xa3412b48118942 0x392483c5c1040e) (w 0xf6c11245538aa6 0x18e21edc5a3118e 0x167c5cf46398226 0x24f61048b9a918f)) (q (w 0xe2a4a7c95d001d 0x3b40bc438b8a92 0x36406e84c30fc2 0x53c41a8975051a) (w 0x55451081ca92e3 0x262614781c30a82 0x72a4cec36b03e9 0x70c2a08155107e)))) (q (q (q (w 0x29ac14841c3851e 0x1aac13e868d018e 0x159c1db82f10d2e 0x19041f88a2507ea) (w 0x804070823b02aa 0xbc613289408397 0x2c824a0c1231725 0x8ec11c824d0382)) (q (w 0x26e61ae888c9343 0x27ac0b685df095e 0xe042b380cd07a6 0x277610084450b66) (w 0x22321f7c3ef0be1 0x220c1ec801f095e 0x70458f49f98fc2 0x289e10083e90476))) (q (q (w 0xcea0e3c453038d 0x1b3c49843038606 0x142c18282728d9f 0x1cac026872884e7) (w 0x71e20881c69263 0x2a3c51bc1a50431 0x1be42974a5384da 0x1ca21cdc3590736)) (q (w 0x10ec50046f9888a 0x29a6011800e94bb 0x1e1219fc33f0f11 0x111c5494a499492) (w 0x2a2e0638aa49507 0xd4a1e4c3c906a5 0x15a448442d985b2 0x2a563cc87849527)))))))) (q (q (q (q (q (q (q (w 0x10be2e5842f12b5 0x8522e5c26b0cd9 0x10ec40a495b9526 0x21e419647cb8f96) (w 0x1c8a43cc06f0926 0x162c3e94a938002 0x2a6e13487ca8fa7 0x1e5a551c9c51525)) (q (w 0x169c4884aa5964a 0x15641a149118b2e 0x12844588b770092 0xcc62cb83308687) (w 0x1d3a458c2690ffd 0xa1c4b3445b88b6 0xefc20483de8e9f 0x4ec4ea49678b2a))) (q (q (w 0x1b9255cc4a11276 0x2a543bc4abb8902 0x8e449e823c952b 0x2af61348166927b) (w 0x84c573c26d1721 0x1c46388872295d3 0x31606280cd15cd 0x2422576c28910e5)) (q (w 0x1f4c1c1482f905e 0x294443947d3881e 0x65a596c50f163f 0x2044179854d0792) (w 0x3c5bb820d070e 0x128416a85970b4e 0xc241a143c98a1e 0x1d04000893b0792)))) (q (q (q (w 0x1c8c2878331165a 0xd0e303872c8613 0x1adc13943098612 0x3a4073847b001e) (w 0xc141c1858b07f2 0xcc418487d30b4e 0x17fc35f42738e46 0xe0e3ed87848613)) (q (w 0xefc18983870356 0x3c48b83af0b16 0x7520d5cb9705c6 0xcc42d389170b16) (w 0x6ae5cb800f0356 0x1cb41988b1f16cd 0x7560d58ba90a12 0x16d41f1822313a9))) (q (q (w 0xc4e25085a70b2e 0xb962a582d705c9 0x88e1f0822316c9 0x2b6c18983c105c9) (w 0xb960d5850903aa 0x88e45e82d70445 0x88c1c187db16cd 0x6ac188830f0782)) (q (w 0xcc41d782e505c6 0x140c18984de8447 0x15411181d50942 0x1562d381ab05ca) (w 0x6ae2dc8a410eb5 0x245c069803313e5 0x1c8c30380548067 0x2d9c3c2405584e6))))) (q (q (q (q (w 0x88e488872283ab 0x2b740cb821d085d 0x165c2a68557125e 0x87640884a10a12) (w 0x1afc10e893b0e59 0x29440008720843b 0x17e439b821d0e5a 0x181c11185090bfe)) (q (w 0x156391833100aa 0x8763c780010e89 0x2d92111cb2907f5 0x1fea16cc14105b2) (w 0x277c37182ed08ca 0x1d7450d88570dae 0x1db43c787790e86 0x1cd40ea85b914a2))) (q (q (w 0x2acc11141d58e46 0xb961be825c8447 0xaec22c88670445 0x1de43a1875d0dae) (w 0x88e2d3876d13d2 0x1fcc24884630e8d 0x1ed4089844511ca 0x1cec39e873f0e92)) (q (w 0xfac10e82230002 0x181c02a827303aa 0xcc428486090bfe 0x75639185f90e6e) (w 0x155c49781410dc9 0x87622c85971276 0x35c08280ff0e31 0x15742af802d004e)))) (q (q (q (w 0xb6425e8b65139a 0x10d425086e50282 0x8743ae874308b2 0x169c28486090c0e) (w 0x1d72016c5970662 0x17fc30389e90dae 0xb42fc87370c12 0x14f4548872481ff)) (q (w 0x182401680ff1276 0x6aa016c5f90e6e 0x1824528893b0a7a 0x1cd428485f90e6e) (w 0x1c8c13981d5005a 0x181c39685ff00aa 0x844578826805b 0xa240c98b4111fa))) (q (q (w 0xb4206872c80ab 0x14f456584e081ff 0x215c52082e30512 0x143c2fc87370b72) (w 0x2a543c280e10e6a 0x3fc016875d082e 0x4160a389e081ff 0x1de207fc60701fd)) (q (w 0x1cb207fc0ff0c0e 0x182401680ff0826 0x3fc2cb8ab881ff 0x28620a0c5110e46) (w 0x1c8407080ff0c12 0x1cdc0d5878a83ab 0x24ec29e84770bfe 0x3fc39181d516ce)))))) (q (q (q (q (q (w 0x1cd20d5c6090632 0xe2c39b41d58dce 0x3fc49d853d03aa 0x6ac1f580010bfe) (w 0x182439280ff0e46 0x6dc33540018e42 0x9ac248870f0fbe 0x201c472825f04c6)) (q (w 0x185c05f87250e6a 0x6ae39789bd1132 0x1ca42048a510e55 0x17e42ff87370356) (w 0x182401685970282 0x1444391824301fe 0x26d443940018002 0x1da4207877701fe))) (q (q (w 0x1f2429d802d0002 0xb42d880010c12 0x102458f876a8283 0x142407f8141082a) (w 0x1caa0a0c02d0002 0x21ca016c02d081e 0x3fe07f814113de 0x407f802d0e4d)) (q (w 0xb6033821a8003 0x8ea07fc25301f5 0x1cd20a0c20115d2 0x7d41f441ab8bfe) (w 0x2bb4562800083ab 0xd0c30481ab0e4a 0x44c13489aa8003 0x87606080f28437)))) (q (q (q (w 0x52433389231435 0x2ccc10080e10476 0x248c33342238402 0x80459987ff04e7) (w 0x90e121872285b3 0xc3e1e380e707f9 0xe9c166817f00a5 0xc4e141886882ff)) (q (w 0x2c42027c04f062d 0xf9c391433193d6 0x175c25681da8707 0x8ea0edc3b1158e) (w 0x740ed8569063e 0x1c0c18d80e31146 0x2cba071c4450082 0x31c07a41db8906))) (q (q (w 0x15d4503431f80ce 0x5540ab86ec870f 0xf1e04a83fa8717 0x224a1e4c50b137d) (w 0x32c2b6856b0956 0xe3c24387f087cf 0xa163dd8284881b 0x1c8a1c0c2690701)) (q (w 0x10fc248420d841a 0xbac278896c882f 0x24240cd8b12885f 0x11961338b8f055a) (w 0x1c8a099c1330e45 0x8ac3914227844e 0x8a611487228457 0x1c8a116c22d0e45))))) (q (q (q (q (w 0x83c06a4225844a 0x346068872281ab 0x1c8a069c0d30e45 0x168c39144778b2e) (w 0x12ae2d08722890f 0x1c8a11fc23f0e45 0x82c39141398272 0x4ee09d87228417)) (q (w 0x91209fc13f0e45 0x83c0a14245841e 0x6b60d687228287 0x1c8a13bc2770e45) (w 0x1ff439144ad8f8e 0x1386107899289bf 0x1c8a281c6d30e45 0x2a0439145099452))) (q (q (w 0xe7e1cf87228a17 0x1c8a16ac2d50e45 0x83c5a5450f8fca 0x152e5cb87228a23) (w 0x1c8a2cbcb750e45 0x169439145a18d86 0x16961078b7c8b47 0x1c8a2d3c20f1731)) (q (w 0x83c37841cd839a 0xf6e1ed87228d87 0x1c8a107c20f147d 0xcc39146d39022) (w 0x5c00a88908067 0xf0c45c800e8dc7 0x1dfc000877c8dcb 0x1bb606e8af28dcf)))) (q (q (q (w 0x16e42f582e50af5 0xddc1a7832c85cb 0x1c8e0fa80f48de3 0x3360668a570431) (w 0x2a8212ec95704b9 0x1cee100823b1476 0x2cd2261c28d0985 0xa3439d473d818e)) (q (w 0x486090811d106a 0x1cee37387990f11 0x16462e4820b0b21 0x172a2e4c5ad0c65) (w 0x18430d45cb84c6 0x156c1b840618aaa 0x14440118029068a 0x15cc2cb84750b9a))) (q (q (w 0xe9416583bf0fae 0xd4a014c1c70816 0x1444081895d1756 0xefc2058a6d0b9a) (w 0x29cc1a941038052 0x15f44ae8511035e 0xa41df840b0ae6 0x40e0818978838f)) (q (w 0xd4c23881c71399 0x342a580b3035e 0x253a006c0290816 0x26dc1df840b0ae6) (w 0x26dc26f400d801a 0x102c23a800d0206 0xf84169800e801b 0x341f18573078a))))))) (q (q (q (q (q (q (w 0x40e2058029077e 0x11c44e680bb0871 0x15d4536810306a6 0xa400683e30ae6) (w 0x6ba006c3bf0816 0x114c227835301ce 0x28e45344029801a 0x3a05dc3dd067a)) (q (w 0x15e41df80bb0f8a 0x3420589b705fe 0xd4c23983ab0052 0x36006844f08a6) (w 0x14ba014c60b0eb1 0x2b04379861b0ce6 0xd5c45b86190cd6 0x8e42668157040e))) (q (q (w 0x23f446d8541047a 0x293205dc4f10af6 0x652081c14f1192 0x278c46d4195833e) (w 0x13dc463875e833f 0x27e20d7c0010ec6 0x16e422283d906b6 0x220c47789f8838f)) (q (w 0xcf6498873285ff 0x1f3a08ec11d12d5 0x12ea128c2bb04a2 0xb3616685350a2e) (w 0x79c04483970031 0xb0413382528033 0xd7c29740898cca 0x9a42ed89090583)))) (q (q (q (w 0x147409d84be86e3 0xd244468a88874b 0x102e0ff822a878b 0x279a21cc3130ba9) (w 0x11141c0826907a2 0x7140e4883487a3 0x2b0c09182c08393 0x2a72160c18b145e)) (q (w 0x17f43ad444f8e1a 0x1254086804e88e3 0x11ce5318712809f 0xe341d583ad0e5a) (w 0x10ec28b82d10676 0xf045c489968757 0x1414179811b08ae 0xfac06d86bf062e))) (q (q (w 0xbce24283ab0b3e 0x21642938ad9097d 0x145c4fb80bf0876 0xb444e484550e6a) (w 0x14bc2fe87368a5f 0x115439a82210e4a 0x2fc4e4851705a2 0x25ec1a9452f93ee)) (q (w 0x152e4e482d1122a 0xbce179852f0e55 0x125c085452f8e5a 0xd4c1c28389092f) (w 0x9406a8511016a 0xb442c08ae1132e 0x1bbc22984dd0a2e 0x12840f88352870b))))) (q (q (q (q (w 0x2d4059849683e3 0xe24486800f1376 0x114c1c281f1062e 0x2ce1d5852f09ba) (w 0x1ec01186c3132d 0x14bc37780b305a2 0x3439640b38a2e 0x25ca059c2f30166)) (q (w 0x145c1688023005e 0x26cc399402393ee 0x50a011c9f70046 0x17e42da81a902fe) (w 0x9439980530a2e 0x115c5d18053068a 0x152c011842d07ee 0xb442cf800d060a))) (q (q (w 0x8e05983ab0a2e 0xc22012c0b30e65 0x9400083170c0e 0x115a011c3ab0046) (w 0x162c03b82cd0dde 0x16944cb89cf041e 0x167c01180090b4e 0x352011c51705a2)) (q (w 0xf842c583c3167a 0xb442cf802307be 0xe8435240238a2e 0xf0c1a984e1001e) (w 0xc0a012c51705a2 0x3a017c3530742 0x1de16880230b42 0xbe01783a712a1)))) (q (q (q (w 0x2ce16a858b0959 0x2cc168802f00ed 0x1cb2017c5170046 0x13741a8838d009e) (w 0x12844a884330876 0x2cc007857f135e 0x165c21685a10a2e 0xbc1e082d10046)) (q (w 0x3e4086810a809f 0xd0402c8047008a 0x10b44cb80bf009e 0x3c1e085970866) (w 0x8c2d080b3005e 0x12ea017c2d10a2e 0x3c4a8802f0aba 0x167c01185a10166))) (q (q (w 0x270a011c51705a2 0x1a4389402f875a 0x280405f872101f2 0x11cc017843b0782) (w 0xe9c1a9838d075a 0x2e24500402f8742 0x11608d88590876 0x29443c540478a0a)) (q (w 0x149c29986e5008e 0x264434c81d30e6e 0x145c168859f073e 0xbc0118335080e) (w 0xbc022813a808f 0x294c54140458a4e 0x290c08880bf0e3a 0x11844ff843b0926)))))) (q (q (q (q (q (w 0x12ec517872b1532 0x101c28b859f008a 0x11c16883ad071a 0xbc09d811b0046) (w 0x5b405f8a5c808b 0x145c58282690442 0xbc09d811b05a2 0x145c4b280450e6e)) (q (w 0x44438b404585a2 0x12ea023c59301b6 0x14cc50a83a51026 0x1cd428b82d10b3e) (w 0xbc1c684950876 0x101c1d68045008e 0xf041a9402f8046 0x114017872c808b))) (q (q (w 0x8c20883a70742 0x8c208872c805f 0x11e2ab889c808b 0x13e29b813f097d) (w 0x1f541a784cd1039 0x111c21f8a33109e 0x118452c8859051e 0x101c395406981c2)) (q (w 0x149c03440778046 0x1e7a034c04500ee 0x28cc42787d5099a 0x118403480e114a2) (w 0x11428b853300ee 0x213c2ce873880d3 0x31c23080e11466 0x1f840b2872b0167)))) (q (q (q (w 0x1140118407074a 0xb4403484bf0236 0x2c6c26940b58a2e 0x13cc085c14f02f2) (w 0x40a09fc7410f12 0x218a081c0e109e6 0x213c22d87d5029a 0x1e7c2dc89db0d2e)) (q (w 0x1c8407084610206 0x2d409f80db0632 0x1a6425f849b0236 0xb442cf80690976) (w 0xbc01184070a2e 0x42c3984069808a 0x1c84017851705a2 0x3dc0b888e0816b))) (q (q (w 0x44c4bb805d157e 0x17f43b0410b81c2 0x13cc5c9810b027f 0x2d439a8b3b0e42) (w 0x1a402283cb01c2 0x18ec3cf40b581b6 0x8ec22d84cb05ea 0x15942b680e10fb6)) (q (w 0x27b425d85270ad6 0x2d42b6856b0936 0x145c168859f0632 0xfb205ac0db008a) (w 0x15bc44287db0912 0x42e0708a330476 0x1d2c0ed829909fd 0x5b60a787308287))))) (q (q (q (q (w 0x1cd4293810b0286 0x203c25f85850a6e 0x2d408d8ae100a6 0x114017851705a2) (w 0x42a05ac0db00d2 0x1cdc2938a5b028e 0x167c05a86990e6a 0x114017851705a2)) (q (w 0x18ba017c0db00d2 0xbc03b40458afe 0x46c54b813a805f 0x153c241804480ef) (w 0x16140238353016b 0x2b84029880f097e 0x17cc3c5829900ee 0x101c28b878d08e2))) (q (q (w 0xbc4e880690046 0x274414c410b85a2 0x2d605a82d1005e 0x12fc05a804706a5) (w 0x16142bf851700a6 0xb4401789d10532 0x84c03b8330808f 0x1de09d82010236)) (q (w 0xfa403b841d0f3d 0x38409d84a1114e 0x1f8405f8a430876 0xf2c023811b0276) (w 0x36c01782d100d2 0x1a439b40478216 0xf040124047808e 0x99c16e8af6804b)))) (q (q (q (w 0x1dc3cf88f502ae 0x51c52d8a010876 0x229c10981c10496 0x2fc06080c70c82) (w 0x1cdc08d80db0fc2 0x4ec012820100d2 0xbc19b8517101e 0x3842cf8047059a)) (q (w 0x9e425f40258216 0x11e0d9809c805f 0x9401184150e65 0x96134895a8047) (w 0x1de34d805d0845 0x207204ec2850551 0xec30e40b59292 0x42e2e581e28077))) (q (q (w 0x17aa0a1c45d082d 0x9845a341718392 0x1f8c586808282ff 0x6a60cd882a8107) (w 0xaa20d9c3750ea9 0x6e456641d3975a 0x150446d41db9296 0x8f40a9892a83c7)) (q (w 0x20d20f8c0dd049a 0xfa20a9c28f02a6 0x131a107c835007e 0xd545af42218196) (w 0x187c116427987b2 0x2c3c25389e6850b 0x1ab2166c44504d2 0x69c25b42f391e6))))))))) (q (q (q (q (q (q (q (q (w 0x159420682fc85eb 0x19a442a84b10d3e 0x1bda17ec44312be 0x12c4174853115ae) (w 0x23cc1c78565064e 0x211a174c44305fa 0x38a17ec32f06e6 0xc0407087ab08be)) (q (w 0x186030866a81c7 0x182181c20f148d 0x5c2030c2870506 0x4c01d4171851e) (w 0x220a01dc32f064e 0xa245da4309888a 0x36406e860e862f 0x299401c87be8663))) (q (q (w 0x193432c8331114e 0x2b45aa43359656 0x1be439a4337851e 0x1e0c3cc878c86a3) (w 0xcd6100833486ab 0x2742e5894b0461 0xdfc0a186ab069a 0x1e3204ec5b9022a)) (q (w 0x61c390414388e2 0x8c6516883a830f 0x1c820fcc1f90e41 0x834115413b8276) (w 0xe16452872686e7 0x12421c4c01b02e9 0xc021cfc4010c22 0x22ec39043a18e06)))) (q (q (q (w 0x1de4034876c874b 0x148439040698f2e 0x6160c28720874f 0x8f4082c2e30209) (w 0x20cc022828114fa 0xeae2d5854901c2 0xf063c784f70ed9 0x29ba1e1c123105d)) (q (w 0xf8652083df86fa 0xb921f6c5691136 0x1cb21fbc4410892 0xd24234440d8226) (w 0x14a41ad86308693 0x105e0c88416882b 0x11144f3825f0509 0x10b62918720883b))) (q (q (w 0x1ca2219c8ed0851 0x11fc4d8444189be 0x11a619f873a88a7 0x7f2239c0011395) (w 0x121c01941198232 0x7f656383008067 0xd9a0bec4fb02f9 0x150413f43678b32)) (q (w 0x2de05c80b684ff 0x76a050c0a10601 0x13ac32440b9837e 0x125e2dc88d083b7) (w 0x1b8a17ec4f705f9 0x127446c44a78192 0x7ce0f98720895b 0x1c8209ac1350e41))))) (q (q (q (q (w 0x7dc39041338266 0x12c628d872083ef 0x1c8225bc5250e41 0x141c39044bb8a32) (w 0x134e28e8720898f 0x1c8226ec50d0e41 0x8fc39044e18a26 0x7ee0fd8720847f)) (q (w 0x1c820f6c1ed0e41 0x1cc390407d80fa 0x4e609c872080e7 0x1c820adc15b0e41) (w 0x57c390415d82ba 0x4de09b872082bf 0x1c8209ec13d0e41 0x90c390407b80f6))) (q (q (w 0x6060c087208487 0x5820c1c1830e41 0x5940a2416182ca 0x5960b28246828b) (w 0xaa210ec0d90439 0x2a3a123c2ab16c2 0x172208ec26d023a 0x149c44244fb8902)) (q (w 0x12ac09d84c089ff 0x7240aa84d08983 0x5860e8816089a3 0x185a0e8c4bb0981) (w 0x11143e789e70422 0xfc31e45058576 0x13640be8a8d145e 0x2bd201fc06f0246)))) (q (q (q (w 0x5f610982050ade 0x18540f482c115a5 0x1bec37580c10c36 0x9a403b805d00ca) (w 0x8164a5858280ef 0x8f410381c507d9 0x64440f42138472 0x2b4a0c8c49506ea)) (q (w 0xfb625686f50c2a 0x213c34b837b0169 0x16e423086d113fe 0x29040a88212816b) (w 0x291a109c5b90512 0x12b602182eb063e 0x31c07a8015042d 0x141e19889a089b3))) (q (q (w 0x186a286c4870459 0xff2289cb7316d6 0x158a199c4030666 0x17fc3b245178976) (w 0x7cc0c345198c12 0x7cc0f681968a37 0x14862228b0e8a3b 0x3843ed84cb114d)) (q (w 0x36c23444cb8ad6 0x4ba234c3eb086e 0x80c51782150036 0x80e327866304ca) (w 0x2a6a291c5fd0eb9 0xa04057452589f2 0x13e44c8878e8a53 0x251a297c0010f26)))))) (q (q (q (q (q (w 0x244c29e856d102e 0x24e2298c14f15c6 0x4f441145419236 0x8a209ec4c70942) (w 0x8a624383e3100a 0x15021f1c1c504a5 0x12c49c4541877e 0x16a400083bf123a)) (q (w 0x152e011876c8097 0x6160c38b090309 0xd4a2adc2890131 0x152402989831142) (w 0x1e3c3c8876d0942 0x13e427984fd0236 0x14e0bd817509d2 0x157600f801d0fc1))) (q (q (w 0xfc61f9837907e1 0x232a2b5c6950591 0x15ce0ef81e915fa 0x15e60a3814f15f5) (w 0x20022bec35f11cd 0x1cc04d44b7896e 0x78e14581e28137 0xa543fb8ad51241)) (q (w 0x16e424e88b70bd6 0x14ac09484b28517 0x12ce29187968253 0x1e443ee84f10a95) (w 0xb3e35b82ce8a47 0x7822a5c2bd1285 0x22020f0c4dd02ba 0x14cc0e64581829e)))) (q (q (q (w 0x12ec09d84be8b07 0xa5437081da8b27 0x14dc40c41db91aa 0x57c03f4295826e) (w 0x7440c38181004e 0x9e26e84a10276 0x193203fcb630eb1 0x237a283cb2b0a0e)) (q (w 0x227c1cf4597904a 0x254c3e680410102 0x111424a849106ea 0x3241f689b88103) (w 0x2d7c5578a890186 0xdd404087710c22 0x1f344a984950922 0x251a040c4450082))) (q (q (w 0x13c2c282990aae 0x12ec24084c10b26 0x1cd40898080809f 0x1daa040c5f30bc6) (w 0x17cc475439f89e2 0xf463b784e907a2 0x163c2c580310459 0x19b443080d707fa)) (q (w 0xdd40c8875504be 0x1f344a9849508b2 0x11144c784ab0922 0x16b42f988eb081a) (w 0xf4409d887b09d2 0xc63b785b10836 0x6463cc839f067d 0x221420e83230735))))) (q (q (q (q (w 0x7740dc823703fe 0x1d5433682870556 0x1f344a9849506ea 0x44c222898f0922) (w 0xc40c888eb03bb 0x21ec1e8813b0956 0x2b92018c0810ede 0x65457e40818842)) (q (w 0x1aac2e582ad0552 0xc43944191869a 0x2ab451340318e4a 0xaa41418afd0872) (w 0x65654b826908ca 0x8f2018c0310e59 0xc2116c0eb0716 0x15741ec40318bf6))) (q (q (w 0xc62fe80308647 0x21dc3d882010a0d 0x8044f582fe8717 0x75c57e82aa85ff) (w 0xdc06c81870c36 0x3cc412811b00b2 0x32c1b5887701f2 0x16c4122842d0226)) (q (w 0xe6e22282fe806f 0xde01880370e49 0x1cb21cfc99d01e5 0x19540974037806e) (w 0x11240d284af058e 0x9406682190fea 0x33606582691082 0x9201bc5fb006d)))) (q (q (q (w 0x1ca2012ca6b11ce 0x17cc39a4037806e 0x1e52210c9c507a3 0x146a066ca49019a) (w 0x3a419944398266 0x83426082d5001e 0xb56269858d0b1e 0x9e4557801d0789)) (q (w 0x1f344a983750c22 0x44c199c9290cea 0x111402083190bc6 0x30c1f68730878b) (w 0xf1408988ff0d9e 0xc439683d1088a 0xb54159841c878b 0x16b409d84ab009e))) (q (q (w 0xf161e2872485ab 0x12f4159858d0509 0x149c142c4ab097e 0xf162fd83c48983) (w 0x134e24082d50e59 0x1f7408984450665 0xfac18c85e309a6 0xccc27587308667)) (q (w 0xf142f980310e6a 0x19e416a4333806e 0x20a450242d58bc6 0xb5442644d3888a) (w 0x17cc199875d0eca 0x17ec1e280370062 0x222c159802e85ab 0xcce2758786805f))))))) (q (q (q (q (q (q (w 0x1e22071c0a101c5 0xcce3ee80e30666 0x4ec25581dd0e59 0xc641998735094a) (w 0xf1401b80310be6 0xb5419e872505aa 0x1302018c7290b62 0x9b4543403784be)) (q (w 0x7763ff87e114d6 0x261a018c5fd0061 0x18742e287c1075e 0x87436780d701ba) (w 0x32c2f1811312ee 0xcce0088aba85ab 0xcd4089801501f1 0xcf606587950fc2))) (q (q (w 0xcf21d7c39f0ccd 0x131425285f310b6 0x267c16a433d8062 0xcd41f385f30f2a) (w 0x13142f187b10666 0xc42d8841b10b6 0x4dc29b892e85ab 0x19e44a385751096)) (q (w 0x51c10082370502 0x178c2508a5b03c2 0xcce01885490b56 0x14141e2c5e309b5) (w 0x1d74199875f09ee 0xc1a16ac2d50eae 0x17cc453899f01ae 0xb541e481470bc6)))) (q (q (q (w 0xcce42d80310a92 0x1d74065839b0789 0xb5616a83190666 0x10419e84f70f1d) (w 0xb54210876d0f0a 0xf444e280cc8667 0x33616a83330632 0x3343ae8b250eb5)) (q (w 0x3362fe85fb05aa 0x128409d84ab10bd 0x2bf404882aa85ab 0xe441a686ab11e2) (w 0xb52048c3970226 0x161414d42d5898e 0x14a214dc5ab03c2 0x7cc0f68a771096))) (q (q (w 0x2a24293856303ae 0xe3422c83750c22 0x44c49484910f9a 0x111426e85490bc6) (w 0x1c941e883eb0667 0x215a19ec72d0062 0xe840718041063a 0xc761e880310666)) (q (w 0xb563ab82d50f51 0x1fc16a831901c5 0xf44222831d0eb6 0x1fe19e80cd0062) (w 0xeaa066c4a11065 0x1fc3c289f508b2 0x17f4018833d09ba 0x1cc07480568063))))) (q (q (q (q (w 0xc202bc31102be 0x20c430a40318bf6 0xc4394407f8cba 0xaac59f82a88063) (w 0x161c171853081c7 0x35c2d683fd07f6 0x5a43f0415f92ea 0xc462de85b285ab)) (q (w 0x16440cb431d84ca 0x82e10588648667 0xcc4076864d0345 0x17cc3ca403d807a) (w 0xdd62f98772867b 0x1a1c8c03109fa 0x1e3a003c03109f2 0x13e43c8876d13e2))) (q (q (w 0x1e7a1cbc4f309fa 0x25141d7439b8be6 0xa0c01880cb0226 0x27c41cd43c9850e) (w 0xc42798391000e 0x2bc45ad8904800f 0xf242f98a931416 0xa1c1418031000e)) (q (w 0x2ccc38d400787d6 0x804166852113ce 0xc4c51842cd84d2 0x111456f89e68723) (w 0x12440d984948737 0x1bcc1cd82a10f9a 0xa1c14183130cda 0x12d412a41b3888a)))) (q (q (q (w 0x1a7424e88d5023e 0x6ca08fc14f11c6 0x2a4c50584a504d6 0xa1c00382cd07d6) (w 0x282a003c0310506 0x6ce27c81b304d6 0x1caa12ac4a51525 0xf440d980070082)) (q (w 0x6ce1e280078062 0xf26065806f05fd 0x13f44ee821105fd 0x15541e4817b02ea) (w 0x80418e8b6d1666 0xb82108c44514ce 0x26e430c8657105a 0x15a42de86f30df6))) (q (q (w 0xe6c2ef8829112e 0x11145b785db13ce 0x194433f826e85c3 0x2c440bb81318262) (w 0xf62137c2e10496 0x8ea170c895112e 0x9ba104c2090146 0x1114170821104aa)) (q (w 0xa44289868c84df 0x177c0d28177029a 0x6240c5844505c2 0xd1c015846e8793) (w 0x30c3294347858e 0x69c0bb8309029a 0x111417083c90342 0x26e2061c21104de)))))) (q (q (q (q (q (w 0x134c4f385df003a 0x13e4098426f888a 0xc244dc83d88263 0x26e444243c9888a) (w 0x3b45d2823b07a6 0x2c4409881750792 0x9bc1258211088a 0x4c606184fd09f2)) (q (w 0x5e00f801702e9 0x5c1ec80130711 0x92c098892b0292 0x13f4108844504de) (w 0xa42009c0c309f2 0xd7416386910d0a 0x11142f189e70bbe 0x5e01884f909fa))) (q (q (w 0x1a3434986dd068d 0x2a243d682910d0e 0x11142f18017034e 0xc427c84fd07d6) (w 0x279a00bc1890316 0x1eb2098c4d3003a 0x4c40d38309003a 0xfac0618013002e)) (q (w 0x111400380310bc6 0x2bc39840138366 0x249c015848f08b2 0x175c44285b701ca) (w 0x9bc58889b91456 0x13cc22282810bc6 0x7402084f909fa 0x5e018831b0742)))) (q (q (q (w 0x7f417c856901c9 0x49416383f107e6 0x1a2c34486930d46 0x62c0c482910d0e) (w 0x13f427c801d002e 0xec418d83a109e6 0x6cc00984710082 0x1e01885e3000e)) (q (w 0x2bc29e87f90f21 0x4e2db85650be2 0x176c2ec844911cd 0x5dc00a83908057) (w 0x1e3c1b8857900a6 0xc4c37980310502 0xed45b983d6802b 0x1db403082bb000a))) (q (q (w 0x1e442a4804511ee 0xa1c14180830d3a 0x4c00a84e515fa 0x1c19e85ad0902) (w 0x822002c0310502 0xed41eb82fd02d2 0x1db403082bb04a2 0x1e442a4804511ee)) (q (w 0x120400980150d3a 0x1c140833d0b5a 0x10aa002c0050062 0x2c343f183b3014a) (w 0xa0c2f1800508da 0x2bf436e8645050e 0x1204009801509ca 0x1c19e87850b5a))))) (q (q (q (q (w 0x20f2002c0310502 0x1444a84b5112e 0xcf40188013002a 0x1e1424085ad0502) (w 0xc43c28397000e 0x2843024005800e 0x10427e89f510ae 0x178c57e86dd000a)) (q (w 0x5da002c0070062 0x17643c781a50af2 0x16b4240801302a2 0x9ac01880410f0a) (w 0x215c3c24015867a 0x1e3c29789f105c6 0x13f427c87910eda 0x12029c03109e6))) (q (q (w 0x14c2fe875d002a 0x162fd8281000e 0x14003ca770679 0x1860028a76802b) (w 0x14f417180d713f9 0x53c2c08961047a 0x15e43c740838b5a 0x89a050c17704a2)) (q (w 0x1db4050811b02ca 0x1142ba858911ee 0x20c3c88549015e 0x97c14e85b100c2) (w 0xc4153801504d2 0x155200ac481000a 0x111441a831d16da 0x94408d841c808b)))) (q (q (q (w 0x149c0e6875f108a 0x16dc3ab85db0bae 0x2bc18385750b12 0x11409f85490bfa) (w 0x1114170893d01ae 0xc42f180830966 0x560028015078a 0x20e53380450965)) (q (w 0x58200ac4810029 0x8f2050ca5b1662 0x296530814f01de 0x155449e80ef02f5) (w 0x2843c788fd019e 0xaac00a80a50f22 0xc4153833d04c6 0x2a4a052c061000a))) (q (q (w 0xa5c3b040c38142 0x3b42a18a04819f 0x33a072ca61029e 0x16b402080e50186) (w 0x19e2061c031078a 0xb8449e80c3052e 0x178c1e284450106 0x2940188015000a)) (q (w 0x562f180a50966 0x542388a770f09 0x1a00ac041000a 0x5400282a704d6) (w 0x176c0d385d6800f 0x296057813e8107 0x53c14c84710902 0x20c2b485b7046e)))))))) (q (q (q (q (q (q (q (w 0x66400283c5088a 0xc40208007002a 0x17ec2f180070966 0x221451688e6800f) (w 0x1c0308052802b 0xc459c800680c3 0x3142fb87348187 0x296c41587e10ebe)) (q (w 0x1441a814702d6 0x184018800709f2 0x17f43ab40c58186 0x13f41f58a9313e2) (w 0x13fc11b40cf8062 0x296c25581470d32 0x3942fe875e81cb 0xc041d084450566))) (q (q (w 0x30c06280cf08e2 0x13e4002805300c2 0x162fd8031000e 0x1254338838f0ea9) (w 0x1bcc1cd82a50f9a 0x19ac30c866d0d7a 0x2a8a003c445131e 0x25da030c007094a)) (q (w 0x30e30d8b7301b2 0x22bc0618af10ae5 0x142f981130042 0x284c3cd40c58062) (w 0x2a4c01885f30f3e 0xcf40208031018a 0xb3449940c5878a 0x299c18e80450376)))) (q (q (q (w 0x182022c445010e 0x21c02081e503b2 0xc40028061888a 0x15bc103801481cb) (w 0x24d418840158ad2 0x288400a82371266 0x9542228087029e 0x178c02280e50e62)) (q (w 0x3960208031000a 0xa7c01584810025 0x77c2d682810506 0x2c3400a40138eba) (w 0x258411b837b040e 0x28840a780130b02 0x1aaa009c75d03be 0x239434e811f1562))) (q (q (w 0x28843ae85730026 0x1e443c285fd029e 0x178c02080c501ca 0x1a009c031000a) (w 0x111404381e503b2 0x5659c8030800f 0x5c00e89b9154d 0x5e238831b0742)) (q (w 0x1eba009c0150025 0x11e42478353071a 0x21f4052401588b2 0x2840e680150a4e) (w 0x13140eb8501086a 0x11c422280130a92 0xf442f1804500c2 0x2a4c0208031000a))))) (q (q (q (q (w 0x1401885e3008a 0x5639683d10082 0x24d200ec7230ccd 0x5a015c8350376) (w 0x1c137802b019e 0x178c1e88445010e 0x5bc27c84fd0026 0x14c0188005002a)) (q (w 0xb62002c5fb002a 0x1e143828304d2 0x282c31b81d900ed 0x48c0be40138226) (w 0x160028728802b 0x804476859712ed 0x3a418640178226 0xc8442985c88057))) (q (q (w 0x1ac55b403185c6 0x1ffc1308016808b 0x2bf200bc11306d6 0x2d4c156882b0336) (w 0x5c060861b0852 0x21bc100836b11da 0x14e089879f0ee6 0x65430d886f0ee1)) (q (w 0x22c41b58afd0182 0x44c0298ac508ca 0x13a029c5f30e5a 0x144201404f85b6) (w 0x12ec0c14051862a 0xc40ed40618276 0x10fc4c7849512a6 0x1bd424e88870322)))) (q (q (q (w 0x44c5c080050bc6 0xc4480407789e2 0x3dc07c8a0902e6 0x141df85ad0796) (w 0x14404a84fa810f 0x7ec0278061062a 0xefc2d687130e5e 0x23c0238516809f)) (q (w 0x1c4c3978bb10746 0x90426f851d0d7e 0x1dc027854f0056 0x21bc043805900d6) (w 0x141df85ad09e2 0x1cc439381130be6 0xae396805307a2 0x11e4ec80eb07d1))) (q (q (w 0x229c140814707dd 0xc2c20180d707d2 0x141df85ad0aa2 0xae0158724809f) (w 0x171c14c85590be1 0xd140c286b7026a 0x9143f482d300f6 0x25fc4d783f901ce)) (q (w 0x16c4015842d080e 0x17f400283bf0b5a 0x2824143804480a3 0x44c5628a0b0182) (w 0xefc2d682691162 0x158c1c68725000a 0x90428e83530a72 0x1c92029c1990b5a)))))) (q (q (q (q (q (w 0x2ba030c8a116e2 0x1de05f8281070e 0x13c03080530e4d 0x1ad42fe84dd07a2) (w 0x16b41208197000a 0x14e028829b0a92 0x199c047c1f5114d 0x6041438283028e)) (q (w 0x1ffc08d801b008e 0x1e542598269152e 0x14740cb819900a6 0x17f414d8241048a) (w 0x16c4028854909ba 0x11e2f985ad0bc6 0x142410688030379 0xfe425187e909be))) (q (q (w 0x14e0118503135e 0x17cc1df85ad080e 0x140158095890e 0x2862fe80470057) (w 0x7fc2c48529046d 0x2d4c3a78a0a814b 0x51c052850d04be 0x21c02c806b0306)) (q (w 0x44c26f872710de 0x66428e83bf07fe 0x9040cb81330d6a 0x137414d85490b5a) (w 0x2842fe8725000a 0xaa023c72d008e 0x2b12015c5fd00a2 0x1d5a028c8b100ee)))) (q (q (q (w 0xd941b18051035e 0x1841a985390ac6 0x14742fe84e9009e 0x65c14a85f30e0a) (w 0xa6c2a485ad0482 0x1401586b5008e 0x9040cb82950782 0x152402385ad0536)) (q (w 0x13e002802b0d6a 0x1284369815d0665 0x121c1c2805194b6 0x11c01586b5009e) (w 0x17ec00283bf0b5a 0x11e0af87308057 0x135a003c0071579 0x38a027c06f0e9a))) (q (q (w 0x77c06c861b15fa 0x44c027821f0042 0x13e100873d09fa 0x1dcc02785fd0ec9) (w 0x15aa030c5f30056 0xe3c49686ad007e 0xc45c084170182 0x87c26b8065171a)) (q (w 0xf2c2d682690226 0xac27e8005077e 0x1c3ab40318e4a 0x1842fe802b0062) (w 0x2634023802a8063 0xc420386b50046 0x1d72018c0050056 0x1e5401585fd000e))))) (q (q (q (q (w 0x21a018c5f30062 0x13f4089803f8042 0x17cc3b2802b00de 0x11e2fe83750062) (w 0x1402386b50129 0x1bc01f40478062 0xac27e88990056 0xae39380310bfa)) (q (w 0x16b420386b500a5 0x173c0158487077e 0x1cb40188005008e 0xb7a015c4810bf6) (w 0xcec03d83650a22 0xefc18282c50682 0x19f2018c2cb080e 0x113c3288ba11352))) (q (q (w 0x17c25384630fa2 0xe3c19288ce807f 0x2c843ff40478926 0x27410240538fc2) (w 0xfc3ff40618326 0x11c06580f90802 0x19c02f84010e6e 0x1ca40158a4f01f2)) (q (w 0x7242f7403f8e4e 0xf3c1174047851e 0xec17782b50576 0xe2a01dc20113ca) (w 0x3bc19782bd0576 0x44c24684451342 0x19643b87b10402 0x2db41ec86170a95)))) (q (q (q (w 0x21d4023805280d7 0x17ba03bc489088a 0x1aa03dc5e910fe 0x1c9c03288b30342) (w 0x80452787b11126 0xc8a01fc729007e 0x129417b833506a2 0x293c449811b070a)) (q (w 0xfc10081cf098a 0xbd4347403f8e52 0x111415d884305d2 0x1c341174065887a) (w 0xa343168a5f041e 0x80402980770b82 0x110c21e844514ce 0x19603280cb1476))) (q (q (w 0x179c2f2803b0699 0xad45d3848f08ba 0x2c2a01dc06d0732 0x28ec1448167041e) (w 0x14c573812080db 0x1b451d87ff0fc2 0x19203bca6716da 0xac1f58737118a)) (q (w 0x25a41084065807e 0xec5ab8735015a 0x2db4036828d00ee 0x88201dca3b14ce) (w 0x1cdc5d3803b041e 0x1c9c01f802b00ca 0x85459182168077 0x118c29f85ee80cb))))))) (q (q (q (q (q (w 0x21e0df8a6e80ef 0x1cca04ac5330a2d 0x128c05b40a18bfe 0x131c25e40a586a6) (w 0x22d44e38838815f 0x86c39984450876 0x4dc0da84be816f 0x1cd2062c1f30a6e)) (q (w 0x2e52050c0a1016e 0xb2c05240b788fe 0x3542a089a3129a 0x258c2ca85a70a22) (w 0xefc4b384091072 0xd0a052c5a90002 0x266a050c7330142 0xd443bc40cf8222))) (q (q (w 0x2962ff843b014a 0x18243ae84450ec9 0x29605085ff014a 0x3a06acb1d0f05) (w 0xefc2d783ff027a 0x3962d783fe81c7 0x182c052c0a50e65 0x29430380a10ec6)) (q (w 0x99413686668143 0x5ea074c1f5014b 0x1cca05cc14b0172 0xdbc0c340ed9112) (w 0x20343cf411f8302 0x186c21941258f42 0x3e406c806713f6 0x44c43787a701e6)))) (q (q (q (w 0x1dca033c3810402 0x27a2098c775101a 0x3ea099c797101a 0x27ec30d842902aa) (w 0x21bc033802d0182 0x1cdc00081250226 0x4ca016c5ff0262 0xb4033c5ff0c0e)) (q (w 0x17e407680a10e66 0xe040d5402d8e66 0x115c5c3800e824b 0x243c41c89ad05a6) (w 0x16a43f78125017e 0xefc242840f0bfe 0x16416741258b2a 0xfec07c800f0d76))) (q (q (w 0x116442887d9061e 0x32c079849101ae 0x103c28f85a90f02 0x1e0a098c5ff0226) (w 0x49409889c5101a 0xb405080ed00ce 0xb639985f90e66 0x19e0708201162d)) (q (w 0x286250859f015d 0x9f2012c1230049 0x38442784d908b6 0x2be2308a250402) (w 0x1caa092c447159d 0x2a943c1402d805a 0x4ce23085ba8263 0x2360c1808d02c5))))) (q (q (q (q (w 0x1cdc0168b1901d9 0x1e72016c7330bf2 0xbca076c7750046 0x10fc2e884af0d62) (w 0x201c54785b9088e 0x2d3209ac82b0402 0x56450f40b38166 0x184c138865b031a)) (q (w 0x268419880d90cf6 0x94c04741378342 0x9940b880a5011f 0x285c0d081370b72) (w 0x4fe10088b3042e 0x21bc047c08f0ccd 0x54610782528297 0x190a0aecbb90429))) (q (q (w 0x11741f480fd03ea 0x170443a828d04ae 0x854060882b0036 0x28d41de401b8402) (w 0x4bc326849f0ae2 0x11341c788fa825f 0x1c243e884910926 0x32c21181f50daa)) (q (w 0x135c10f886f156a 0x80439e806f09fa 0xcfc3cf415f805a 0x1cd406d872a82c3) (w 0x199c49981d482c7 0x59e10082f113d6 0x1b20b5c45f0a8d 0x23a036c9d301b2)))) (q (q (q (w 0x5be3ff88b304da 0x130a00eca6b0039 0x229c11c8141029a 0x1cf400e80c101d6) (w 0x2c0410a41418402 0x5ce072800e829b 0xca20a0ca3b0281 0x5d61ad8117072a)) (q (w 0x108c17886fb0581 0x5de50d85530446 0xbec39286270e59 0x1de401f877682f7) (w 0x180439a403f805a 0x60e300878a82fb 0x1e220bdc17d02f5 0x1cda0c2c7a10056))) (w 0x62e01681898056 0x1e320c6c02d02c6 0x143c187970076 0xee18c818d005a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2040039),(2,17114497145),(3,68723839246377),(5,1040455223477985427),(6,123709488275657),(9,37782510923156367098683433),(10,2109620688964945342841769637093417),(11,463924092295618580),(12,3390080791251400998552736499807782449195302917),(13,572010483017015349),(14,37780887425018748379136004),(16,2751725575),(17,15369674953),(18,2535489386989430311594503245701140),(19,571997516532545013105591484456),(20,123709285892160),(21,17114521721),(22,983093),(23,70126146885093315647807548),(24,574474001627558523517201195048),(25,8117540287062052216884),(27,574473395282612384192801513524),(29,67704495036429342761099317),(30,31435760893004823614644245),(31,67707668218673696745103400),(32,66527433515093),(34,22064704196075980773801993),(35,69825297031215),(37,75263602232841539947774089),(38,123703179010133),(39,4464548955138103353385),(40,631423777976501805285156225064),(41,4575080792545514864660),(42,38388006841624609092345888),(43,1040449721154461736),(45,1764730585858829741031511661101060),(46,47831507533831),(48,21104030036372684855894208736691290144),(49,91880170278820815613009925),(50,37479061875050856176795668),(51,4648971354930854404140),(52,76775239163187554996093000),(53,1866192155407483954669051940339718),(54,571992890361061380),(57,79723788034088),(58,4021840617514677665836),(59,572013784035090494),(60,4021840617514879008812),(61,38387453479834795056046100),(62,110510650499112),(63,14647174209518815985668),(64,53882311630898),(65,68727664771117),(67,4095636594410358448172),(68,138851822372200349363810093619856988585990),(70,38552277347007655328441862498481651752),(71,252557299394164049790466310148),(72,29319771922438528115769361),(74,9335124483916388761640),(75,468430992672440327),(76,4686036000755103023164),(77,6493974569610130808872),(78,4686035998007196393489),(80,8707903660213207859240),(82,1783494176009527342),(83,572025878461775924),(84,28715161434176124608938005),(85,155037179535383),(86,69827377405997),(87,4685936918815998312501),(88,1040457423105220809),(89,4685932415216370753576),(90,572025878998687831),(91,1031446924644491461),(92,4685941425711475925000),(93,314474553374925523721753296918),(94,136903559970902),(97,14942299595602198052868),(98,70126147101307335890804776),(102,9076870068535266418775),(103,53331213058065),(104,117107988783156),(105,117107988668468),(106,9372081013107238641757),(109,139102516093015),(111,138551351550127),(113,69823915691447922885541928),(114,1040453574143393927),(116,4611960767144802836484),(118,1144031411797000264),(125,69823350874150),(127,2576118579078960991183726702821382),(129,572023680042459177),(130,1148545463831027751),(131,8228184702363708260488),(133,123617277034373528068292625),(140,110513871790215),(142,38388006927186405009727496),(143,70126183868681498664402984),(144,571986292485963813),(146,37782510950185111554211884),(148,4612154448320548741165),(149,3984965149814423920645),(151,11145087458782325215402816682407229950603907186692),(152,9371954912317672185909),(153,572013784035155990),(154,172884213692891570737242137444639318646802),(155,2515271349965885191958572025561092),(156,90718635196456),(157,125905154768936),(158,1040457422299242536),(159,2576118589959846819585443403989012),(160,38388006697497875943006216),(161,117656200593472),(162,1026915284114505769),(165,2068986536349585995236465948491780),(166,563009331076177940),(168,252558508504482631453908467751),(169,69822545518599),(173,96218475716648),(174,2398355985748044693527),(175,314474250442467323665128431648),(176,1035945570361876582),(177,117662039375993),(178,136352328261673),(179,38085775418245600038469636),(181,171520758076205289155981451966432204406802),(182,15435374631),(183,2535553762289509289565090281062404),(184,69827176079407),(185,8523395679382683140228),(186,47854743451543814529770974363353620488),(187,562997787076501545),(189,69827310698536),(190,1843324),(191,35738087759892),(192,8560118009300832780328),(193,123709420437590),(194,1035897191648772182),(195,8560118009300698333224),(196,14429438073),(197,14429438005),(199,220455974060076),(201,572025876515348512),(207,38388006954228345953943596),(209,722988418703555085364703068164),(212,32988906004525),(213,2039932),(214,9002839868169843277876),(216,21762140573662811898560516),(225,69825900986415),(227,314474552489400742840042356756),(229,311998672632244966467196944437),(230,71939794170730649237487668),(231,126457259958377),(232,1031448572635545640),(233,35738289020960),(238,37782621450487975322484740),(240,1108012517094187048),(241,572025879065534511),(244,1819489987478298665),(245,125359426093156),(246,11879702568),(247,8523726907),(248,2361462498150314246151),(250,26642407428),(251,106114751537192),(252,12953460776),(253,11879456808),(257,118781573913544846685339688),(258,38387896039554180803002384),(260,2550308883),(261,74357940935341591244529716),(262,12013690932),(263,4161183751),(265,4686036000757518966806),(270,3557031955),(271,40134926139414),(274,846777896022474804),(276,4381527900320891116878976013778996),(277,9002839868169239298100),(278,31132976080824297559695381),(280,2535603288052326241976796079046700),(287,106115287646248),(289,136901613223976),(290,136352328261685),(291,35738288914454),(294,4094124054),(300,5838544903),(301,9076897086833086128283),(302,29017724939481407440912404),(313,2140061028622279188501),(314,106115557081140),(315,139100905914420),(316,3394583760066339667988),(317,139100905013300),(319,572014334193737775),(322,584377824689692690899568074804),(325,2576175536109455283082613892792364),(329,12953575596),(330,1040457422299570216),(343,34088216174613),(344,7121298999747529801873),(347,31435797993689342836023328),(348,4649047937567345533001),(351,13503588686185123004494),(353,68726725025851),(354,1040449725718405270),(362,238713322856415241),(363,1031444175731146949),(366,216057591799814),(370,38388006891177951707627582),(376,68725651234869),(379,139103724937380),(381,1581180),(383,4612100396327182442516),(384,8322211925),(385,252558508319983662220550750212),(395,572025878998425653),(399,40135731363845),(410,3763586197732286857220),(411,1819524076835168309),(412,123708480487488),(420,12913153249393488019533),(422,224306412503116),(423,69827377619015),(424,138552692973661),(426,1144053407936053374),(427,4686036001855420047430),(429,68727664648261),(432,1015872),(435,9335092958719869878472),(436,436896997912944662),(437,3557031941),(441,9002839860471584153652),(443,69827377635407),(447,563003284902903825),(448,563000535318700052),(449,7859258839083149664308),(450,125357748330601),(463,218256615145492),(466,9187586560124268249128),(467,16712015912),(469,1148545463832264791),(471,2140061028622279114772),(478,14351972260597132320786),(481,37782916828106973918961705),(483,8191327264457341583492),(486,53332555767872),(493,574473397238435683150463270964),(495,4095636603756207259692),(496,314473645979548504753575411756),(497,33551454891329966674599942),(500,4161183766),(502,20771641863224014104114126605875560452),(504,47834259382294),(507,38388006891179600975142974),(509,999917878962077846),(517,9002839860471583375411),(518,15032918049),(522,4612235524109293625421),(529,224853684822022),(530,3542193743102302847003),(532,1819489987679658030),(534,15638011944),(535,572023680042459209),(536,6912925703),(538,127008962699471),(539,139103723774005),(540,8560118007649551155240),(544,81922609545268),(549,3542193746401240399948),(553,118761685901447),(554,139103053717710),(557,53332421566486),(562,562985691106353184),(564,1139477233024032821),(565,468430990793498671),(569,9187478466036428816584),(571,16712114228),(579,16443416628),(581,468418346611146793),(587,572025876515356719),(588,9298194951023394218025),(596,9076798001593969721415),(597,16443547700),(598,1764750396223819852622602906550290),(600,136904835899432),(603,9187586551327168593960),(604,38387158331941711673212932),(605,15638241320),(613,56631493320757),(616,468430992672464943),(618,56630687809577),(619,40134926139412),(620,29140413759493),(621,8456732736),(622,15638257704),(623,117107988676660),(624,128108608430120),(627,138551418126456),(631,56629748113444),(641,968391031362986036),(645,1112492474402897972),(646,7859159749997756579892),(647,8560320691626237272116),(652,16711123008),(657,8486511197329034125408),(658,534854476883409767271974215721),(669,136903425753172),(675,2555858464184223903072915336577042),(685,572025878998425660),(686,4630945797),(697,1819489986874253350),(701,69827377741886),(702,4021840619162602684460),(705,76473339781261803480842292),(713,1062975419294580776),(721,959370087072161844),(729,563017030140862524),(737,572024229395554366),(742,9076811516241478590614),(745,127007486189734),(750,499956188252192790),(762,562985691710447648),(777,216055242866692),(778,218254266122244),(780,213858904293420),(781,222652312633348),(782,224851335888900),(785,3252489),(786,3350793),(787,572013234279161896),(788,468427692459982865),(789,68723839295520),(790,572024229395554336),(794,3350799),(795,562985690569449504),(796,103910358917182),(799,140204376555640),(800,5838979125),(803,3350811),(805,3318049),(810,2662693),(816,240188176125290674740726480900),(817,216057927548972),(819,217707194990636),(821,222105241501740),(822,224854020571180),(832,4575080794195117850668),(833,4575080794195117875246),(843,563017030140936269),(844,1099008066954502340),(848,3252551),(851,9664208929),(852,220458121805900),(853,222657145061452),(854,217709342736460),(855,14942268070955837972498),(856,14647120165776485146642),(857,14757823148216879308818),(858,1040453574143418569),(860,604183655912936430039030988932),(861,981902929958609095),(862,3318097),(863,138553499295951),(864,218259904036963),(866,15052948535398095282194),(867,4464548965584940474433),(868,216060880781411),(869,4686036001857030864941),(870,138555176239228),(873,127008962355252),(875,69827377741889),(876,1044962115666501697),(877,418881500093194260),(878,3318111),(879,1026930674324283433),(883,116556286443604),(884,3285359),(886,2751627271),(888,4686036001855554265096),(890,3837386693622905561120),(894,13503588675189469765710),(898,9298185943824139755625),(901,73752518749803148616515732),(903,1824027674583752780),(904,465521069196382937781298036788),(926,29140413915141),(931,3320796782122100138016),(936,69825095983126),(937,436896997912944672),(972,16979255381),(984,5704745013),(985,463922444504735766),(987,5838733332),(988,53331213074449),(990,51682885484566),(993,1121523864994226360),(997,534854476883333206077973372969),(1000,1783495277937418316),(1004,999917878962102407),(1005,5839142982),(1008,3557064724),(1009,3320765255823988736044),(1011,572017632728326185),(1013,9076766467046702309459),(1014,47833655091232),(1017,69825498669118),(1019,69827377872990),(1023,4026966036),(1027,69827377725500),(1028,69823350833184),(1029,69823350849574),(1034,4612140932571314167849),(1036,1062976521022120100),(1037,130306959990909),(1038,4095636601008770613294),(1040,3837386691975651647561),(1045,4026966052),(1049,9076870068535266394199),(1050,4161183782),(1051,130300517498972),(1055,8523227183),(1060,9371981942711529709673),(1064,1108005919353659542),(1068,69827377856604),(1070,4612154448320548937801),(1072,35737282281494),(1077,9298059812248247607377),(1078,117106310848599),(1079,4899209223),(1080,468414496642506790),(1081,2039934),(1082,8523595835),(1083,5704687652),(1084,40878142403238241188206586428999933984),(1091,3837386691975785865248),(1092,2039872),(1095,1139538264443338916),(1100,12885696545),(1107,3557081110),(1108,8486403099393105141824),(1109,4058752127208035762198),(1110,117112149426308),(1111,46731995906053),(1112,68723839246356),(1113,4899110919),(1114,136903425769556),(1119,896273507364388902),(1120,1035937873579024425),(1121,463918595274424342),(1126,1040457422433992870),(1129,136354542370936),(1131,9335151509363249086587),(1133,69827377872958),(1134,9371981927318366920809),(1135,31131979902594524645613572),(1138,68726255427661),(1139,4021840609816753848364),(1140,3837341644433029365768),(1142,56629211316271),(1144,224855832395784),(1145,38387896246746154290192452),(1146,31131979902594524645572612),(1148,572010485097603104),(1150,507923),(1151,55531511914501),(1153,77078319064778147395240038),(1154,4575067281746565644332),(1155,69823015378970),(1157,14429642884),(1162,1139528917520589001),(1164,14967038156),(1167,69826370871318),(1169,14646976032443782733845),(1170,8191327264457543008388),(1174,544975691784421417),(1176,123709421158521),(1179,9335043411426850447508),(1183,68726054076475),(1184,563005482315620374),(1193,563000535318634528),(1194,9003002018100078477460),(1196,4058752127208035762239),(1203,1121517267924459716),(1207,38385756176707584581222416),(1208,572014334193344553),(1211,53330676203540),(1214,55529364168745),(1216,2072702),(1218,53881573187643),(1220,572014334193319983),(1221,1040450275608510599),(1226,3099287203109908037636),(1228,69823350931504),(1232,4575080794194580906006),(1233,9076770979996205965462),(1234,468429892825489444),(1235,1121518367436087446),(1242,572025878663061569),(1248,69823350849558),(1257,69823350874134),(1259,9335178535360133562461),(1265,4685878361574743728172),(1268,138555176222816),(1271,69825498636373),(1275,1031442526463664276),(1277,69825498456124),(1281,9335016377178527531072),(1285,53330676514864),(1286,5839044627),(1287,55528894308372),(1288,1837521980522930254),(1291,454892702778163205),(1294,56630687899667),(1297,5838635016),(1299,31131979916104222539661316),(1301,5838782483),(1302,563017029335531597),(1305,6308945958),(1307,490925348289355796),(1309,69822545518633),(1310,69826370846742),(1312,69827176546369),(1314,17593729712135),(1315,30829305680793252013326340),(1317,247613700556333164107648778244),(1319,14227513365),(1321,572025875709927444),(1322,1648378493358686257),(1325,140203236565158),(1328,544992182982221832),(1331,46732801286149),(1333,68723436593172),(1335,4095636594410358423596),(1336,14647264289761727758386),(1338,69825498636353),(1339,53330676531248),(1340,69825297104934),(1341,47833453936662),(1342,5839044670),(1343,4685941425714160476201),(1346,4685941425713019625513),(1348,68726725238869),(1349,3320765255823652986886),(1350,3726571094802407170056),(1351,69827377856572),(1353,1026874047126208553),(1355,68723839246372),(1359,31131979916107522685370389),(1364,572024229798355023),(1365,3099363781346339233798),(1370,3837359658831538552840),(1375,2147663877),(1376,68726725271643),(1377,68726724976693),(1378,563003284097843253),(1380,8523409194030192042134),(1384,240189082819664412155060797484),(1385,14610384306913283522592),(1392,1112516666678870180),(1397,68725584339004),(1399,16979574880),(1404,98530332314965985013850118),(1407,29017724957491957525372972),(1409,10805051408),(1410,2089024),(1411,1032256),(1413,19647295310230786880356356),(1418,4648867770489419169814),(1420,69824827367477),(1427,40136536653841),(1432,140203236565127),(1440,571992889958408224),(1442,436884902143975441),(1444,56630687899689),(1446,459414994304696340),(1447,8486511133005321936967),(1448,51682885386247),(1451,2072640),(1454,15053106167432971141196),(1460,212949263467218826628199448582),(1465,222656809050118),(1471,9371981927318366642217),(1472,563003284903239712),(1477,40134791921671),(1486,571991791386394668),(1488,218257957208073),(1497,1121518367771648213),(1502,563017027993190445)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752634 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xb40c1c1890305 0x22201dc17b0076 0x202447e820f0372 0x1034100828901f6) (w 0xec01684f706c2 0x11d400580e28113 0x18043c58705080a 0x1a02005c02d0632)) (q (w 0x65c0b8824901fe 0x97c1eb80c50ace 0x21dc459855d024e 0x13a418c83350f62) (w 0x784065802d09ee 0x1e0438285af0942 0x22400586010f16 0xec18c802d0e62))) (q (q (w 0x1e9c015878a8017 0x2c01689810077 0x22623487348017 0x2332005c02d0016) (w 0x5e4496814705c6 0xbdc34c811b0566 0x1bc27e85990a66 0x3ac1268682818b)) (q (w 0x1d7c507897d151a 0x1bc0af804f0c06 0x2c396802d1476 0x1cc4016800b018a) (w 0x62439a86010e56 0x12e2005c72b005a 0x224005404f863e 0x11740cf400b805a)))) (q (q (q (w 0x2e0431682bf0a8a 0x123409740e38b72 0x20ac40380c70182 0x2b410085b90ffe) (w 0x1acc1a586fc81ff 0x3040b741278d62 0x1b042b881270006 0x3fc13280a5031e)) (q (w 0x80410186ff01c6 0x3fe2dc8171015a 0x1bfc38082dd073d 0x5c405680e310de) (w 0x4fc09a40e38b72 0xb427b80d901d6 0x1c3c1bb82be825f 0x3c40218357065a))) (q (q (w 0x19b40b7808f0e12 0xfa4453828d066e 0x3c6071812f063e 0x3c207fc3cb01fd) (w 0x2b41e580ff09ee 0x16e40168171062e 0x1114459806a81e3 0x3c401f80cb10ee)) (q (w 0x52a01fc0ad0632 0xfc396406b86d6 0x504071403f8016 0xb427e806f023a) (w 0xfe396803f0016 0xc5c071c60b0e49 0x1d6a01fc00b007e 0x17c0ba40f18c16))))) (q (q (q (q (w 0x12b42338aff0c96 0x13c19b861b1716 0x31c0608751114e 0x2b4070864102e2) (w 0x2c2dc80b3169a 0xfc0058177007e 0x50a01fc03f1632 0x3fe016804f8312)) (q (w 0xa1c035411d807e 0x282c0cd8ac50506 0x1ae0898269152e 0x4be3c2802b0f2d) (w 0x1cda035c02d00d6 0x1c03581358bf6 0x1ae01f800b023a 0x11f42bb858b0e15))) (q (q (w 0xeac41980bf0906 0x13740168005169a 0x106439885490b56 0xfac01683190b62) (w 0xfc39b85fb00d6 0xfc0bb800a807f 0x99400d400b80d6 0x1ae1008a9e807f)) (q (w 0x21742b883bb0515 0xc7c51381dd093a 0x262405685b900d6 0x476016820109e2) (w 0xe4c24688e710b1 0x3bc2ae8a17065e 0x1ac1cf811d03ea 0x80427889890cce)))) (q (q (q (w 0x4fe016803f015a 0x21643fb84c90101 0xe5435588e71582 0x285c195832f05ce) (w 0x7d407781170aba 0x199c08e864b073e 0x13c44c48a6b0cd6 0x20601680ad0402)) (q (w 0x241c1af853f0849 0x99456182f103de 0x4fc04080cb00d6 0x13c41008989015a) (w 0x3fc1b0800b005a 0xe741a4807a8103 0xcbc19582e7099a 0x1b741cf8ba10aba))) (q (q (w 0x5c33388f50d7a 0x23f40d082610852 0xa243f087ff01f6 0x2c9c27882011312) (w 0x1ee0058081005a 0x27041078b0b02b9 0x31c10089890512 0x1ec01684f10182)) (q (w 0x237a03dc00b0102 0x1caa040c20111da 0xb403d80ef8312 0x3fe217802c80f7) (w 0x53208bca030ec9 0x151a08ec26d146e 0x22ac23583b71042 0x190426587db0f66)))))) (q (q (q (q (q (w 0x287417584f101c2 0x2c03d80ff005a 0xb4278897080f7 0x1ec016800b01de) (w 0x4fe359857081ff 0x2c03d8b4901fd 0x1ffc0d087e08017 0x99c0d4899880f7)) (q (w 0xf64357898481ff 0x196c32f84890d92 0x5641b5855d018e 0x23f441a820f148e) (w 0x21d4146801b08ba 0x19410781368037 0x8043f087ff142e 0x506181883480cb))) (q (q (w 0x3ea0a5ca4501e5 0xeba0a6c28902a2 0x54441a415982fe 0x5fc3ff81590542) (w 0x19400d805282a3 0x4dc096872e8037 0x46c17b801b02a6 0x6e10087e10ffe)) (q (w 0x115449b86030eb5 0x229c0a387270ba6 0x504146866703ea 0x6c06080c7017e) (w 0x1caa029c00b0e62 0x11c22c87270d6a 0x11e398800b00a6 0x1cc40238a4f0035)))) (q (q (q (w 0x245448c401b8e6a 0x38c39640478d6a 0x6e26d801b00a7 0x124405f843b126d) (w 0x1ad406b845901e6 0x180438c4065858a 0x46c0c081fb0e3e 0xaac08780eb0fc2)) (q (w 0x51c130814d107e 0x3ec4e9824502ba 0xb42d882010512 0x189c39884dd053a) (w 0x2d140d840f38036 0x5440a5821d050e 0x1943c180cb01f2 0xac3ba811306d6))) (q (q (w 0x1960168185005a 0x2bbc03285f30f19 0xb400d80f30076 0xc41a9401b8016) (w 0xc635a847f08f6 0x6e01680890035 0xc201dc00b0e4d 0x32c394803189c2)) (q (w 0xec00d873100f6 0x58421b872a8037 0x1cd4016801b00cb 0x22608d82f68037) (w 0x1b6100873d00d9 0x36443a87eb1495 0x1dec4d0868101ae 0x1f8437682150112))))) (q (q (q (q (w 0xc142d7800b141e 0x11c100873d1476 0x6c3988047149e 0x62c00d806d0076) (w 0x24dc23f84548037 0x2fc3938a4f0d6a 0x6c398800b00f6 0x6e01680650e6a)) (q (w 0x38445382d51445 0x11e0b1802c8077 0x1e1a00dc01b0e69 0x98404040658046) (w 0xa244e980ff0552 0x44c1b5873700db 0x6c5ab802d0056 0x44c1b5806c8103))) (q (q (w 0x1aa00dcb570036 0x804476826704c2 0x66c141806a80db 0x1b415682a91056) (w 0x8044768113002e 0x11c0028354802f 0x6e01680810036 0x6c023c6010e59)) (q (w 0xc4395401b8e6a 0xe445340318e62 0x29ac047801d03ea 0x29c201cc7ff014a) (w 0xe40018a17024e 0x294331818f0dfe 0x1ffc1008a5314d6 0x294c0e385b902e2)))) (q (q (q (w 0x1c9a001c01b0016 0x15c2018c00b0062 0x51c271849b024e 0xc1406e86ff114e) (w 0x63c33384e10b5e 0x1df43bb808f0cc6 0xfc0b887270062 0x16e40058201015a)) (q (w 0x30406380cb0036 0x1dd2001c0b30006 0xb2018c76b0056 0x1b6001803981de) (w 0x2d4407b848902cd 0x229c0e08a4704b2 0x190407080c70182 0xc0368201169a))) (q (q (w 0x143c140038036 0xa0c060805a8103 0x2b141348b4d06d6 0x1b4001811308ca) (w 0x1c400e40038036 0x13ac24e8a17012e 0xb405682010386 0x4641d6808c80b7)) (q (w 0x1d6438a81f900fa 0x10b402d872f0046 0x46c0868111038e 0x199c3f08621073e) (w 0x70c262806b0c32 0x1c9c01f80ad0402 0x285c26888f480b7 0xac07684eb093a))))))) (q (q (q (q (q (q (w 0x29ac58a80d90286 0x16c10087ff00f6 0x10fc362406d805a 0x1ac0b38423127e) (w 0x127409484d1012e 0xac4fb80ed1092 0x2fc06380c10286 0xc410084c500da)) (q (w 0x1ae1e5802d00b6 0x1e0c06a80cb05fd 0x173c02d806b000a 0x2c00d8003005a) (w 0x2ba02dc003002e 0x1ae2dc84610d2e 0x12242238a8b0f6d 0x116c0e5816708be))) (q (q (w 0x5540ab820109b2 0x1ae03580e1114e 0x6a036c44716b9 0x5c001805b00d6) (w 0x5e02980038006 0x1cb202dc5fb0ee9 0xc00b8b19026a 0x1ca4006872a80d7)) (q (w 0x2c393806b0196 0x5c45880030e5a 0x149403240038036 0x3c4208800d005a) (w 0x5e006801b0006 0xc00b80070671 0x92003c00b0036 0x112408e8219092e)))) (q (q (q (w 0x1ca413480cb0702 0x5a409040178052 0x9643b801d803a 0x32c08e8a6702e2) (w 0xc00385b9002e 0x28ec01240078036 0x5e065811d14ce 0x1cf44a080e912f9)) (q (w 0x8c51d872f0402 0x28ec00e87e0804b 0x76100873d015a 0x7200bc0170ef1) (w 0x5c01f86671246 0xc0128a3b015a 0x2c393801b000e 0x2b41468272800f))) (q (q (w 0x1c320803b1476 0xe4003c01b0006 0x761368066802f 0x104427c85250f96) (w 0x96016804d0102 0x204012802303d5 0x52012c02d009a 0xa61e1881506be)) (q (w 0x6c005802500b5 0x9600380170006 0x9a401684f90051 0x9a4009878e8053) (w 0x6c00580290046 0xf2c01280170006 0x20544d280148027 0x7401684f90246))))) (q (q (q (q (w 0x5c00380030036 0x1cbc00580130796 0x1409840038046 0xc3934013805a) (w 0x5c01280130016 0x114c1e34003800e 0x115416986bb08fe 0x101c49b83e508a2)) (q (w 0x1e48a859b077e 0x2e3ce88190f41 0x65c009c0030415 0x10d40f081d105ae) (w 0x12ac2d784a10da6 0x116c2a340158006 0x29f41438959143a 0x3841b484f105d6))) (q (q (w 0x4f44568050802f 0xc59885ab0956 0x137c1b9800e8037 0x6040c38049003b) (w 0x12ac25d81f90a1e 0x1d94001823f0276 0xa61ee850c804b 0x1782016c0230e4d)) (q (w 0xaa2014c0030052 0x180413d8289081a 0x16142c6802904be 0x14cc2c984bb111e) (w 0xe600184ab0276 0x133c1c6853d0129 0x242c20182e3064e 0xe400588dd016e)))) (q (q (q (w 0xb6c014827703da 0x16142c6849b0566 0x5444785930afe 0x12ac25285330976) (w 0x8c01583bf0276 0x1cac39a802d0006 0x5ca005c73501b6 0xa61df82db016e)) (q (w 0x42423d825b0201 0x87c0b6803c8073 0xc27e811309ae 0x1cd406284a516ae) (w 0xe2005c00b005a 0x2c02340398116 0x39c254400b8e6a 0xacc05b8029125a))) (q (q (w 0x392014c5af077e 0x3d400780d70072 0xefc05f80d101a6 0x58a01cc0030b5e) (w 0x90c1d2400b8016 0xdb44b3403b8006 0x268c05b810706a6 0x35c42889a70096)) (q (w 0x8f41c6886b03ae 0x1dcc27a887914ee 0x16a401d814f077e 0x44c000879f0812) (w 0xa2400587a313d2 0x1e8c36687650046 0x2c273403f8016 0x16a401d403f807e)))))) (q (q (q (q (q (w 0x2c39940478812 0xfc024c5ff0017 0x12e31f87a4807f 0x944f48a750d99) (w 0x96005803f017a 0x2f400080230931 0x2e012803f0016 0x4ec1688ae1096d)) (q (w 0x9600184b10486 0x1db2005c0490015 0x17d4102403f94ea 0x29dc0898bbd013a) (w 0x2c39285b90512 0x47c0ad801c8093 0x8fc0fc850f0302 0x4ec25584bb0092))) (q (q (w 0x2c2dc8aa90006 0x1cc200ec72d098a 0x76395801d002a 0x2ef42e1806114ed) (w 0x1262dc82890226 0x33a00ec01d01dd 0xc31487b91556 0x38409980b4809b)) (q (w 0x97c158802680a3 0xa4c547823f03f2 0x1b6414a85270eba 0x1a421787910142) (w 0x178c02880230976 0xc005813b0796 0x17c03f86ac804f 0x2e043a980f7157e)))) (q (q (q (w 0x38422d80170226 0x2564235816a80b7 0xbac50e88c30f66 0x1d9c00d88a90ec2) (w 0x16c18c80e108b6 0x102a02dc00b004e 0x51c511823b017e 0x7e40c3818100b2)) (q (w 0x38409d84ab0976 0x16c02cc003047e 0x1e4202dc01d005a 0x1db400d85230572) (w 0x9c02d87970046 0x2b04172401b803a 0xb8c25e83570a4e 0x10142e683fb0afe))) (q (q (w 0x116405d80d70e56 0x16e414486d7177a 0xb4242813b0956 0x7600184bb0016) (w 0x1cac39880570d4d 0x8dc0ff850d0882 0x29bc04381c51012 0x7404c825f04c6)) (q (w 0xa245de813b0796 0x1b5c2dc8a4106fa 0x76001800b01de 0x743958015039d) (w 0x6c392802d0632 0xf8a00ac01b0c16 0x2ef411e820705da 0xa2452089c114f6))))) (q (q (q (q (w 0x4d407085b9085e 0x164392800b005a 0x56399801b002a 0x2d040c9834f16d1) (w 0x23040188771150a 0x17d43788a6e8037 0x52411a818511b6 0x135c07b803d029e)) (q (w 0x8431b801b00de 0x1b5a00dc0031182 0x16e45a0819307c2 0x51c52d8736803b) (w 0x1bc26b80f7007a 0x18dc00e803109fa 0x1294011801b098a 0x176200dc0030016))) (q (q (w 0x15a410385db0afa 0x76415182a5046e 0x53c2778a610336 0x76393873100de) (w 0xa94537814910e1 0x29043788bbd04c6 0x3bc2dc82890ab6 0x131439384fd00de)) (q (w 0x2c2528023003a 0x2be200dc0150036 0xee45158a0d07e2 0x7607086a10c2a) (w 0x17431b806f0cce 0x3dc430862b157e 0x1cc2013c00b01c2 0x152406640319692)))) (q (q (q (w 0x4d428087970b56 0x44c01885010db2 0x5400d802d004e 0x1ba4364813e8037) (w 0x236c2bd85450dfe 0x614013c5b90de2 0x8d4119814f0292 0x135c07b80a3007a)) (q (w 0xc6001806f09fa 0x298405c819b12dd 0x1bc27e814f09de 0x68c32a82c880af) (w 0x24c245801f06b6 0x53c2778a6100ae 0xc2dc806f09fa 0x2c01680310e62))) (q (q (w 0x7e07784a50796 0x8cc52d80270e6d 0xf40a38149046a 0x129426b80f70146) (w 0x1bc27e800b0796 0xc00f84c5005a 0x1a6440d8954804f 0x1c4c14980290072)) (q (w 0x1bc00584ab1132 0x44408686d30942 0x13c029872b0006 0x54016801f004e) (w 0x182c034401f8036 0xf2c0118757016a 0x9e08185e30016 0xa6225835b11d1)))))))) (q (q (q (q (q (q (q (w 0x1d41ac835b0915 0x13f42dc88590106 0x1bc37880510052 0xf2c252802709fa) (w 0x2c07087510b72 0x2c1c00f801b002a 0xf407c40158036 0x1bc0a784f5047a)) (q (w 0x6e00182890226 0x1cc200ac0150e65 0x1294393872d0036 0x5402380230002) (w 0x5200dc0150c0e 0x6e00d801f90e6 0x12f406f855f023d 0x12c401d850b0afe))) (q (q (w 0x173c255813b0486 0xc00a80010016 0x6e00d872a8017 0x6c013c8890029) (w 0xfc5a78a7a8037 0x7c070828913f6 0x97c012801b0002 0x2c09d83db0826)) (q (w 0x5412184b1053a 0x1354398400b8006 0xa2400580010036 0x17e45bf401f802a) (w 0x6c005801f0046 0x2e01380150002 0xc25589d70509 0x14cc44785850c72)))) (q (q (q (w 0xbc01b8858802b 0x2c394401b8006 0xa2400a860c803f 0x4ec14e8005090a) (w 0xc005801f0976 0x29d43c1401581de 0x27bc06a4023800a 0x1401187990d8e)) (q (w 0x53c3168a548047 0x7a42b9824f03de 0x44c14488090552 0x22bc06180ef0e0e) (w 0x54089801f0042 0x23c200ac00b0046 0x284430a867700c6 0x21d431687d10e1e))) (q (q (w 0x11142218905049e 0x79a011c003033a 0x9e40488b730cee 0x8c248849508c6) (w 0x23f441f819d01ba 0x202447c82470552 0x1e2011c1130512 0x18b4248849508ba)) (q (w 0x541e6801e804b 0xf642b782ae804f 0x170c03a835d145a 0x21645ce80250fe6) (w 0x1cd42dc85b30106 0xc013801f094a 0x180c00a8724804b 0x2c0028737004a))))) (q (q (q (q (w 0xc41b8284802b 0x16e409d880704be 0x9ac02a40258006 0x1cca013c113100e) (w 0xa60d58015802a 0x17e439b84450049 0x9a012c01f0a2a 0x7c0128737088a)) (q (w 0x5430487250bf2 0x3f448340158052 0x96001822a803f 0x342013c0030449) (w 0xc10640298006 0xbe0018476805b 0x12aa018c003090d 0xc13a40378006))) (q (q (w 0xee00181ac8073 0x1c4201fc00304ed 0xc48240478006 0x14e0018994809f) (w 0x140a02ac0031525 0xc5ce40578006 0x16e001838280b3 0x29a02fc0030b45)) (q (w 0xc0e640618006 0x196001844080c7 0xca033c0030da5 0xc0f840338006) (w 0x1ae001824280d3 0x8fa03ac0030275 0xc09c40798006 0x1f6001858280f7)))) (q (q (q (w 0x8a203fc0030871 0xc01e40878006 0x15bc10382308007 0x202c0f1834f177a) (w 0x16e40a78a850512 0xfc46b403d89e6 0xd9c29e854d0bd6 0x2c01b853300fa)) (q (w 0x4c0db8196807f 0x98c13583de8027 0x1f604c857b11b6 0xd4c22480130fc5) (w 0xdf442c8a890586 0x2ef436b85270a6a 0xa2446d853d00c6 0x19c250800b006e))) (q (q (w 0x4e2d784350b72 0xde12e86db07a9 0x17b2031c0150e59 0x18a033c5bf083e) (w 0xfdc00d408982fa 0xa2400a800b0e52 0xfac03a84bb0112 0x6c0c488d28037)) (q (w 0x1ca200dc0630c0e 0x202c001856f006e 0x13cc29f8a79047a 0x5400584a50fce) (w 0xe0a7828907d6 0x181c00186010f45 0x2c4300879e8007 0x1cc401f8734802b)))))) (q (q (q (q (q (w 0xe00180150512 0xfac00181830095 0xf439840038c0e 0x2c25287290026) (w 0x1ccc031801b0006 0x624001c0630c0e 0x18c303800311a6 0x3ac516825c8007)) (q (w 0x4e405823d0ade 0xc031800b1261 0xc30387328007 0xe03180e300c6) (w 0x241c32380ab1381 0x1f8c1a6820704c6 0x56040877e8017 0x6e02b84071249))) (q (q (w 0xc02a80490e69 0xa448c801a806f 0x1e01b8007122a 0x221c43a80a91309) (w 0x13c07c8ab5093a 0x1dcc38280450c4e 0x20fc0ce80490f36 0x15453b82a911fa)) (q (w 0x6e00182890226 0x21d44c286a90d65 0x13c24e82b700ee 0x1fcc313872f0e4e) (w 0x20240e988fd107e 0xa24089805513f6 0x6c2e783850006 0x1e3998003000e)))) (q (q (q (w 0x18d430e80190d51 0xef436286b30cde 0x66001811300aa 0x644c2849d0c4d) (w 0x13c2e088750c5a 0x20fc3f980dd033a 0x29dc12382a911fa 0x1e00387288033)) (q (w 0x1e1c14480490031 0xc02a8113000e 0x8a003c72d0e4a 0x1c396800300aa) (w 0x6612f8046800f 0x6e08988e50e8d 0x1643e880690c29 0x16e440388e50106))) (q (q (w 0x16447e402391fe 0x16e440380830046 0x1e00387248047 0x9e007807b004d) (w 0x492014c2fb000d 0x9fc55480610d96 0x1cc443a84eb093a 0x16e43ec898b08b2)) (q (w 0x21a01bc0030e5e 0xdc032800f005a 0xefc2dc8057080e 0xea403f8084801f) (w 0x1cc04d809f0ac2 0x2c0c38981f70116 0xa740048035009a 0x17c013400980f2))))) (q (q (q (q (w 0x191c47e801e804f 0x23cc1a689e30fc6 0x111c02d852b0566 0x176c54781b7087e) (w 0x194013825f0072 0x3c1c287270012 0xefc2dc80790e5e 0x1c01487290006)) (q (w 0x1cb400180550e5a 0x20c02c857a8013 0x16e422285b30046 0xc14e87350e5e) (w 0x1cb400380090c06 0xaa2003c7330e56 0xaec28c82890032 0x1dcc3cf889909da))) (q (q (w 0xd44000853b0f36 0x6c39340098006 0x117423187290e5e 0x1c9400182890af6) (w 0x16d420787c30012 0xbc1d3806b0b52 0x17fc396872b000e 0x1afc2394009800e)) (q (w 0x1824003400f9766 0x1cb400180550012 0xfac53a8116800f 0x29d43b140098602) (w 0x6402880088033 0x29d43b24009800e 0x2600480070bfe 0x2400389b50e49)))) (q (q (q (w 0x6601d81448013 0x1ae2004c2fb0011 0x144003401b8b1e 0x177410940078012) (w 0x384144891f14f6 0x1e003872c8013 0x3840108abf0039 0x71400982aa803b)) (q (w 0xa240038485107e 0x16e452086d706fa 0x7e001872e8027 0x1a010c4f314fd) (w 0x8b41f6402382fa 0x19c24e80c9127e 0x2c03e825d0766 0x1c242801311ca))) (q (q (w 0x2ef446d857b06fa 0xa2400f88fd0b72 0xfec11988be804f 0x2ec21380d70ae2) (w 0x78c20a87270016 0x15ec1be8459093a 0xa242dc8bbd11b6 0x1ca40068405003e)) (q (w 0x2b22005c007004e 0x2c109873101ae 0x15ec22c80270e52 0x2e144801f000e) (w 0xd2c575826314dd 0x23940098bbd05ca 0x7c003848511b6 0x1c9a009c5b90512))))))) (q (q (q (q (q (w 0x13dc0098729001a 0x1c011800b09d6 0x182c003400b803e 0x1cac005800d8e4a) (w 0x2e00386070e66 0x13340b084dd0db1 0xa2451e823d14fa 0x2a009c3eb01c2)) (q (w 0x2c009801f0012 0x1ccc003860b0e4a 0x14b409586128013 0x20742a28a6f0dfe) (w 0x10c0e2856d040e 0x27043a8823d06f2 0x23f453e891f0f7a 0x13e407080210512))) (q (q (w 0x34004800b003e 0x6401240098e66 0x181c004400b8006 0x260778007800e) (w 0xc04077400d90da 0x12c003800d002a 0x24399400d800e 0x1b408587e28027)) (q (w 0x254c5684019887e 0x221c1bf80190922 0x13ac24e862b0dea 0x1b45694019822a) (w 0x6403886250c46 0x1bd407b8abf002e 0x38424e8113110e 0x5e00384eb0862)))) (q (q (q (w 0x1cb400cc0070269 0x4c00f800d002e 0x1c39b400d8e66 0x28cc08283f48027) (w 0x38426e83ab08b2 0x24009800d0e62 0x17e400940098e66 0x4c2fe87250012)) (q (w 0x7431b86668013 0x384089862b10c2 0x240c001800900aa 0x8241718147029e) (w 0x17455f8053141a 0x154070811312ee 0x36c58280030012 0xc004801300aa))) (q (q (w 0x17e4399400d8e5a 0x64393800d0026 0x3445a8014801b 0x1204007400d800e) (w 0xc400d800a801f 0x1982005c0090006 0x3e40518055156a 0x1bc07b83190dbe)) (q (w 0x4ba00ac0030012 0xcc21d801501c2 0x3dc05f800b0022 0x10640b2840d01f2) (w 0xa7418c85b10056 0x2e004800700de 0xc00487ed00a9 0x1e445a487848023))))) (q (q (w 0x443c98001001e 0xc64005840d0be6 0x60048013001a 0x60008b050025) (w 0xc0048b4900a9 0x1de400380810dce 0x600c800d0002 0x104077400b8796)) (q (w 0x4004879d09f2 0x1c3d28003000e 0x400287328003 0x388730016) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h27 h28 h33 h44 h58 h59 h64 h76 h78 h79 h91 h120 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2752634 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u57 (R u27 Z1239 27) 57),Z2221,(R u128 (R u120 Z3304 120) 128)⟩,⟨(R (R Z271 u5 5) u14 14),Z1553,(R u79 Z2427 79),Z3602⟩,⟨(R (R Z669 u69 69) u78 78),Z1797,(R u120 Z2674 120),Z3821⟩,⟨Z1037,(R u101 Z1985 101),(R u121 Z2937 121),Z4122⟩⟩,⟨⟨(R Z61 u130 130),Z1325,(R u37 Z2281 37),Z3351⟩,⟨Z405,Z1609,(R u121 Z2516 121),Z3645⟩,⟨Z897,Z1825,(R u120 Z2691 120),(R (R Z3943 u14 14) u78 78)⟩,⟨(R u21 Z1081 21),(R u120 Z2043 120),(R u121 Z2981 121),Z4153⟩⟩,⟨⟨(R u1 Z103 1),Z1433,Z2335,Z3443⟩,⟨(R u12 Z462 12),Z1729,Z2591,Z3697⟩,⟨Z929,Z1868,Z2824,Z4024⟩,⟨(R u21 Z1140 21),(R u121 Z2096 121),(R u57 Z3118 57),(R u21 Z1140 21)⟩⟩,⟨⟨Z151,Z1501,Z2388,Z3506⟩,⟨(R u27 (R u12 Z522 12) 27),(R Z1763 u97 97),Z2643,Z3757⟩,⟨(R (R Z983 u81 81) u91 91),(R u37 Z1914 37),(R u128 (R u120 Z2902 120) 128),Z4072⟩,⟨Z1194,Z2165,Z3209,Z1194⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u57 (R u27 Z1251 27) 57),Z2252,(R u128 (R u120 Z3308 120) 128)⟩,⟨(R (R Z326 u5 5) u15 15),(R u27 Z1560 27),Z2439,Z3609⟩,⟨(R u79 Z771 79),Z1801,(R u120 Z2678 120),Z3825⟩,⟨(R u21 Z1044 21),(R u101 Z1997 101),(R u121 Z2941 121),Z4126⟩⟩,⟨⟨(R u65 Z66 65),Z1337,(R u37 Z2290 37),Z3373⟩,⟨(R u1 Z415 1),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2548,Z3661⟩,⟨Z901,(R (R Z1840 u44 44) u164 164),Z2770,(R (R Z3950 u14 14) u78 78)⟩,⟨(R u85 Z1103 85),(R u120 Z2053 120),(R u121 Z3028 121),(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1447,Z2346,Z3470⟩,⟨(R u12 Z474 12),(R Z1737 u33 33),Z2606,Z3704⟩,⟨(R u27 Z941 27),(R u37 Z1875 37),(R u120 Z2837 120),Z4032⟩,⟨(R u21 Z1144 21),(R u121 Z2109 121),(R u121 Z3144 121),(R u21 Z1144 21)⟩⟩,⟨⟨(R u12 Z158 12),Z1513,(R Z2404 u15 15),Z3522⟩,⟨(R u79 Z556 79),Z1772,Z2647,Z3773⟩,⟨Z992,(R u101 Z1937 101),(R u57 Z2925 57),Z4103⟩,⟨(R Z1206 u56 56),Z2169,(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z1206 u56 56)⟩⟩⟩,⟨⟨⟨Z35,Z1305,Z2260,Z3318⟩,⟨Z372,(R Z1577 u15 15),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3632⟩,⟨(R u12 Z795 12),Z1811,Z2682,Z3872⟩,⟨(R u85 Z1060 85),Z2020,(R u121 Z2945 121),Z4134⟩⟩,⟨⟨(R u65 Z70 65),(R u27 Z1353 27),(R u101 Z2310 101),Z3384⟩,⟨(R Z429 u137 137),Z1653,(R (R Z2562 u58 58) u178 178),Z3668⟩,⟨(R Z908 u17 17),Z1845,(R (R Z2777 u53 53) u56 56),(R (R Z3954 u14 14) u78 78)⟩,⟨(R u85 Z1109 85),(R u57 Z2067 57),Z3052,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1458 21),Z2361,Z3491⟩,⟨Z495,Z1752,(R (R Z2616 u59 59) u179 179),Z3746⟩,⟨Z946,(R u101 Z1895 101),Z2849,Z4042⟩,⟨(R u85 Z1166 85),Z2135,Z3166,(R u85 Z1166 85)⟩⟩,⟨⟨Z164,(R Z1524 u14 14),Z2409,Z3546⟩,⟨(R u12 Z576 12),Z1782,Z2655,Z3800⟩,⟨Z999,Z1957,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4107⟩,⟨(R u120 Z1218 120),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3263,(R u120 Z1218 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2274 u76 76),Z3323⟩,⟨(R Z376 u136 136),(R u79 Z1595 79),Z2483,Z3639⟩,⟨(R u79 Z811 79),Z1818,(R u120 Z2686 120),Z3909⟩,⟨Z1076,Z2029,(R u121 Z2977 121),Z4141⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2325,Z3413⟩,⟨(R u65 Z441 65),Z1725,Z2586,Z3691⟩,⟨Z923,Z1859,(R u120 Z2795 120),Z4017⟩,⟨(R u21 Z1130 21),(R u57 Z2080 57),(R u57 Z3106 57),(R u21 Z1130 21)⟩⟩,⟨⟨Z141,(R u85 Z1482 85),Z2382,Z3498⟩,⟨(R u27 (R u12 Z515 12) 27),Z1757,Z2636,Z3752⟩,⟨(R Z959 u17 17),(R u37 Z1908 37),(R u128 (R u120 Z2893 120) 128),Z4068⟩,⟨Z1187,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3180 u58 58) u64 64) u190 190),Z1187⟩⟩,⟨⟨Z180,Z1537,Z2420,Z3551⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R Z1788 u33 33),Z2662,Z3816⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1969 37),(R u121 Z2933 121),Z4115⟩,⟨(R u120 Z1226 120),Z2217,(R u128 (R u120 Z3295 120) 128),(R u120 Z1226 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z1242 57),Z2222,(R u128 (R u120 Z3305 120) 128)⟩,⟨(R (R Z272 u5 5) u14 14),(R u27 Z1554 27),(R u79 Z2428 79),Z3603⟩,⟨(R u79 Z751 79),Z1798,Z2675,Z3822⟩,⟨Z1038,(R u101 Z1986 101),(R u121 Z2938 121),Z4123⟩⟩,⟨⟨(R u65 Z63 65),Z1328,(R u37 Z2284 37),Z3353⟩,⟨(R u1 Z408 1),Z1614,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3647⟩,⟨Z898,Z1830,(R u120 Z2692 120),(R (R Z3944 u14 14) u78 78)⟩,⟨(R u21 Z1082 21),(R u120 Z2047 120),(R u121 Z2982 121),Z4165⟩⟩,⟨⟨(R u1 Z104 1),Z1435,Z2340,Z3445⟩,⟨(R u12 Z463 12),Z1732,Z2593,Z3699⟩,⟨(R Z930 u81 81),Z1869,(R (R Z2828 u53 53) u56 56),Z4025⟩,⟨(R u21 Z1141 21),(R u121 Z2100 121),(R u57 Z3124 57),(R u21 Z1141 21)⟩⟩,⟨⟨(R u12 Z152 12),Z1504,Z2390,Z3517⟩,⟨(R u27 Z528 27),Z1765,Z2644,Z3765⟩,⟨(R (R Z988 u81 81) u91 91),(R u101 Z1932 101),(R u120 Z2908 120),Z4076⟩,⟨Z1196,Z2166,Z3211,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u121 Z1268 121),Z2254,(R u128 (R u120 Z3310 120) 128)⟩,⟨(R u79 Z331 79),Z1562,Z2444,Z3610⟩,⟨(R u79 Z772 79),Z1808,(R u120 Z2679 120),Z3854⟩,⟨(R u21 Z1046 21),Z2009,(R u121 Z2942 121),Z4131⟩⟩,⟨⟨(R u65 Z67 65),Z1338,(R Z2299 u173 173),Z3375⟩,⟨(R u1 Z417 1),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2551,Z3663⟩,⟨Z902,(R (R Z1842 u44 44) u164 164),Z2771,(R (R Z3951 u14 14) u78 78)⟩,⟨(R u85 Z1104 85),(R u120 Z2054 120),(R u121 Z3036 121),(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1449 21),(R Z2351 u14 14),Z3473⟩,⟨(R u12 Z475 12),Z1749,Z2610,Z3706⟩,⟨Z943,(R u37 Z1879 37),(R u120 Z2838 120),Z4033⟩,⟨(R Z1154 u151 151),Z2117,(R u121 Z3150 121),(R Z1154 u151 151)⟩⟩,⟨⟨(R u12 Z159 12),Z1515,(R Z2406 u15 15),Z3524⟩,⟨(R u12 Z566 12),Z1773,Z2649,Z3774⟩,⟨Z993,(R u101 Z1938 101),(R u57 Z2926 57),Z4104⟩,⟨Z1214,Z2170,(R (R (R Z3233 u59 59) u64 64) u191 191),Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2261,Z3319⟩,⟨Z373,(R u79 Z1582 79),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3633⟩,⟨(R u12 Z796 12),(R Z1813 u97 97),Z2683,(R (R Z3896 u14 14) u78 78)⟩,⟨(R u85 Z1062 85),Z2022,(R u121 Z2974 121),Z4138⟩⟩,⟨⟨(R u65 Z71 65),(R u27 Z1355 27),(R u101 Z2311 101),Z3385⟩,⟨(R u65 Z434 65),Z1712,(R (R Z2563 u58 58) u178 178),Z3670⟩,⟨Z920,Z1846,(R u120 Z2790 120),(R (R Z3958 u14 14) u78 78)⟩,⟨(R u85 Z1112 85),(R u57 Z2070 57),(R u128 Z3097 128),(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1461 21),Z2366,Z3493⟩,⟨Z505,Z1753,(R (R Z2618 u59 59) u179 179),Z3747⟩,⟨(R u27 Z953 27),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2850,Z4048⟩,⟨(R u85 Z1167 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3168,(R u85 Z1167 85)⟩⟩,⟨⟨Z173,(R Z1525 u14 14),Z2413,Z3547⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1783,Z2656,Z3810⟩,⟨Z1001,(R u37 Z1959 37),(R u121 Z2930 121),Z4112⟩,⟨(R u120 Z1221 120),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u128 (R u120 Z3292 120) 128),(R u120 Z1221 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1315,(R Z2275 u76 76),Z3325⟩,⟨Z400,(R u79 Z1599 79),Z2488,Z3641⟩,⟨Z883,Z1819,Z2688,Z3910⟩,⟨(R u21 Z1077 21),(R Z2034 u56 56),(R u121 Z2978 121),Z4146⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2329,Z3415⟩,⟨(R u65 Z443 65),Z1726,Z2588,Z3692⟩,⟨Z924,Z1865,(R Z2804 u117 117),Z4019⟩,⟨(R u21 Z1131 21),(R u57 Z2083 57),(R u57 Z3111 57),(R u21 Z1131 21)⟩⟩,⟨⟨(R u12 Z146 12),(R u85 Z1490 85),Z2383,Z3500⟩,⟨(R u12 Z516 12),Z1758,Z2639,Z3753⟩,⟨Z968,(R u37 Z1910 37),(R u128 (R u120 Z2896 120) 128),Z4069⟩,⟨Z1188,Z2158,(R (R (R Z3181 u58 58) u64 64) u190 190),Z1188⟩⟩,⟨⟨Z183,Z1539,(R u79 Z2421 79),Z3598⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R Z1789 u33 33),Z2663,Z3817⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1970 37),(R u121 Z2934 121),Z4116⟩,⟨(R u120 Z1227 120),Z2218,(R u128 (R u120 Z3298 120) 128),(R u120 Z1227 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z1245 57),Z2250,(R u128 Z3306 128)⟩,⟨(R (R Z298 u69 69) u78 78),Z1557,Z2435,Z3606⟩,⟨(R u79 Z755 79),Z1799,Z2676,Z3823⟩,⟨Z1039,(R u101 Z1995 101),(R u121 Z2939 121),Z4124⟩⟩,⟨⟨(R u65 Z64 65),Z1335,(R u37 Z2285 37),Z3359⟩,⟨(R u1 Z411 1),Z1620,Z2541,Z3649⟩,⟨Z899,Z1831,Z2693,(R (R Z3946 u14 14) u78 78)⟩,⟨(R u21 Z1083 21),Z2048,(R u121 Z3026 121),Z4166⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1443 u76 76) u91 91),Z2341,Z3447⟩,⟨Z469,(R Z1734 u33 33),Z2594,Z3701⟩,⟨(R Z932 u81 81),Z1870,(R (R Z2829 u53 53) u56 56),Z4026⟩,⟨(R u21 Z1142 21),(R u121 Z2102 121),(R Z3129 u53 53),(R u21 Z1142 21)⟩⟩,⟨⟨(R u12 Z155 12),Z1507,Z2394,Z3519⟩,⟨(R u27 Z532 27),Z1770,Z2645,Z3767⟩,⟨Z989,(R u101 Z1933 101),(R u57 Z2923 57),Z4077⟩,⟨Z1199,Z2167,Z3227,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1271 121),Z2255,(R u128 Z3313 128)⟩,⟨(R u79 Z334 79),(R u27 Z1566 27),Z2450,Z3611⟩,⟨Z777,Z1809,(R u120 Z2680 120),Z3866⟩,⟨(R u21 Z1050 21),Z2011,(R u121 Z2943 121),Z4132⟩⟩,⟨⟨(R u65 Z68 65),Z1339,(R u101 Z2304 101),Z3376⟩,⟨(R u1 Z420 1),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2553,Z3665⟩,⟨Z903,(R (R Z1843 u44 44) u164 164),Z2772,(R (R Z3952 u14 14) u78 78)⟩,⟨(R u85 Z1107 85),(R u120 Z2056 120),(R u121 Z3037 121),(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1452 21),(R Z2354 u14 14),Z3488⟩,⟨Z479,Z1750,Z2613,Z3742⟩,⟨(R u27 Z944 27),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u120 Z2839 120),Z4035⟩,⟨(R u85 Z1156 85),Z2124,(R Z3155 u117 117),(R u85 Z1156 85)⟩⟩,⟨⟨Z160,Z1518,(R Z2407 u15 15),Z3525⟩,⟨(R u12 Z567 12),Z1774,Z2650,Z3794⟩,⟨Z995,(R u101 Z1940 101),(R u57 Z2927 57),Z4105⟩,⟨(R u120 Z1215 120),Z2188,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u120 Z1215 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2263,Z3321⟩,⟨(R Z374 u136 136),(R u79 Z1587 79),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3635⟩,⟨Z797,(R Z1814 u97 97),(R u120 Z2684 120),Z3907⟩,⟨(R u85 Z1066 85),Z2024,(R u121 Z2975 121),Z4139⟩⟩,⟨⟨Z88,(R u27 Z1358 27),(R u101 Z2316 101),Z3390⟩,⟨(R u65 Z437 65),Z1723,(R (R Z2565 u58 58) u178 178),Z3689⟩,⟨Z921,Z1849,(R u120 Z2791 120),(R (R Z3959 u14 14) u78 78)⟩,⟨Z1128,(R u57 Z2074 57),Z3102,Z1128⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1462 21),Z2372,Z3495⟩,⟨(R (R Z506 u76 76) u78 78),Z1754,(R (R Z2619 u59 59) u179 179),Z3749⟩,⟨(R u27 Z954 27),(R u37 Z1906 37),(R Z2858 u117 117),Z4049⟩,⟨(R u85 Z1168 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3178,(R u85 Z1168 85)⟩⟩,⟨⟨Z174,Z1527,(R u79 Z2415 79),Z3548⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1785,Z2657,Z3811⟩,⟨(R (R Z1010 u28 28) u148 148),(R u37 Z1960 37),(R u121 Z2931 121),Z4113⟩,⟨Z1222,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u128 Z3293 128),Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1316,Z2276,Z3327⟩,⟨Z402,Z1606,(R u57 Z2490 57),Z3642⟩,⟨Z894,Z1821,Z2689,Z3911⟩,⟨(R u21 Z1078 21),(R Z2035 u56 56),(R u121 Z2979 121),Z4147⟩⟩,⟨⟨(R u1 Z99 1),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2330,Z3417⟩,⟨Z455,Z1727,Z2589,Z3694⟩,⟨Z925,Z1866,Z2806,Z4022⟩,⟨(R u21 Z1132 21),(R Z2086 u33 33),(R u57 Z3112 57),(R u21 Z1132 21)⟩⟩,⟨⟨(R u12 Z149 12),(R u85 Z1493 85),Z2385,Z3501⟩,⟨(R u27 (R u12 Z520 12) 27),(R Z1760 u97 97),Z2641,Z3755⟩,⟨Z969,(R u37 Z1911 37),(R u128 (R u120 Z2899 120) 128),Z4070⟩,⟨Z1190,Z2161,(R (R Z3183 u58 58) u190 190),Z1190⟩⟩,⟨⟨Z186,Z1544,(R u79 Z2424 79),Z3599⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R Z1791 u33 33),Z2667,Z3818⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1972 37),(R u121 Z2935 121),Z4117⟩,⟨(R u120 Z1228 120),Z2219,(R u128 (R u120 Z3299 120) 128),(R u120 Z1228 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u57 (R u27 Z1248 27) 57),Z2251,(R u128 (R u120 Z3307 120) 128)⟩,⟨(R (R Z321 u5 5) u15 15),(R u27 Z1558 27),Z2437,Z3608⟩,⟨(R u79 Z759 79),Z1800,Z2677,Z3824⟩,⟨Z1041,(R u101 Z1996 101),(R u121 Z2940 121),Z4125⟩⟩,⟨⟨(R u65 Z65 65),Z1336,(R u37 Z2287 37),Z3372⟩,⟨(R u1 Z414 1),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2547,Z3651⟩,⟨Z900,(R (R Z1839 u44 44) u164 164),Z2753,(R (R Z3949 u14 14) u78 78)⟩,⟨(R u21 Z1085 21),(R u120 Z2049 120),(R u121 Z3027 121),Z4167⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1445 u76 76) u91 91),Z2343,Z3449⟩,⟨(R u12 Z473 12),(R Z1735 u33 33),Z2604,Z3703⟩,⟨Z936,(R u37 Z1873 37),(R (R Z2830 u53 53) u56 56),Z4027⟩,⟨(R u21 Z1143 21),(R u121 Z2106 121),(R u121 Z3143 121),(R u21 Z1143 21)⟩⟩,⟨⟨(R u12 Z156 12),Z1511,Z2399,Z3521⟩,⟨(R u79 Z551 79),Z1771,Z2646,Z3769⟩,⟨Z990,(R u101 Z1936 101),(R u57 Z2924 57),Z4078⟩,⟨(R Z1205 u56 56),Z2168,Z3231,(R Z1205 u56 56)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1288,Z2257,Z3317⟩,⟨(R u79 Z335 79),(R u27 Z1571 27),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3613⟩,⟨(R u12 Z794 12),Z1810,Z2681,Z3868⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2016,(R u121 Z2944 121),Z4133⟩⟩,⟨⟨(R u65 Z69 65),Z1340,(R u101 Z2307 101),Z3382⟩,⟨(R u1 Z421 1),(R u128 Z1650 128),Z2560,Z3666⟩,⟨(R Z906 u17 17),(R (R Z1844 u44 44) u164 164),(R (R Z2776 u53 53) u56 56),(R (R Z3953 u14 14) u78 78)⟩,⟨(R u85 Z1108 85),Z2064,(R u121 Z3039 121),(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1456 21),Z2356,Z3489⟩,⟨(R Z484 u14 14),Z1751,(R (R Z2615 u59 59) u179 179),Z3745⟩,⟨(R u27 Z945 27),(R u101 Z1889 101),(R u120 Z2840 120),Z4038⟩,⟨(R u85 Z1159 85),Z2126,Z3158,(R u85 Z1159 85)⟩⟩,⟨⟨(R u12 Z161 12),(R Z1521 u14 14),(R Z2408 u15 15),Z3545⟩,⟨(R u12 Z570 12),Z1775,Z2651,Z3795⟩,⟨Z996,(R u101 Z1941 101),(R u57 Z2928 57),Z4106⟩,⟨Z1216,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191),Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2271 u76 76),Z3322⟩,⟨(R Z375 u136 136),(R u79 Z1589 79),(R u128 Z2477 128),Z3637⟩,⟨(R (R Z801 u14 14) u15 15),(R Z1817 u97 97),(R u120 Z2685 120),Z3908⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2026,(R u121 Z2976 121),Z4140⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u101 Z2317 101),Z3412⟩,⟨(R u65 Z440 65),Z1724,(R (R Z2567 u58 58) u178 178),Z3690⟩,⟨Z922,Z1857,(R u120 Z2792 120),(R (R Z3960 u14 14) u78 78)⟩,⟨Z1129,(R u57 Z2076 57),Z3105,Z1129⟩⟩,⟨⟨Z139,(R Z1470 u157 157),(R Z2379 u78 78),Z3496⟩,⟨Z512,Z1755,Z2630,Z3750⟩,⟨(R u27 Z956 27),(R u37 Z1907 37),(R u128 (R u120 Z2887 120) 128),Z4067⟩,⟨Z1182,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3179 u58 58) u64 64) u190 190),Z1182⟩⟩,⟨⟨Z177,Z1533,(R u79 Z2417 79),Z3550⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R Z1787 u33 33),Z2661,Z3813⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1961 37),(R u121 Z2932 121),Z4114⟩,⟨Z1225,Z2213,(R u128 Z3294 128),Z1225⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1319,(R u37 Z2278 37),Z3328⟩,⟨Z404,Z1608,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3644⟩,⟨Z896,Z1822,(R u120 Z2690 120),Z3916⟩,⟨(R u21 Z1080 21),Z2042,(R u121 Z2980 121),Z4152⟩⟩,⟨⟨(R u1 Z102 1),Z1431,Z2332,Z3418⟩,⟨Z459,Z1728,Z2590,Z3696⟩,⟨Z927,Z1867,Z2823,Z4023⟩,⟨(R u21 Z1133 21),(R u121 Z2093 121),(R u57 Z3117 57),(R u21 Z1133 21)⟩⟩,⟨⟨(R u12 Z150 12),Z1500,Z2387,Z3505⟩,⟨(R u12 Z521 12),(R Z1761 u97 97),Z2642,Z3756⟩,⟨Z972,(R u37 Z1913 37),(R u128 (R u120 Z2900 120) 128),Z4071⟩,⟨Z1193,Z2164,(R (R (R Z3184 u58 58) u64 64) u190 190),Z1193⟩⟩,⟨⟨(R Z189 u76 76),(R Z1550 u78 78),(R u79 Z2426 79),Z3601⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1796,(R Z2670 u56 56),Z3820⟩,⟨Z1029,(R Z1983 u167 167),(R u121 Z2936 121),Z4121⟩,⟨Z1235,Z2220,(R u128 (R u120 Z3301 120) 128),Z1235⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
