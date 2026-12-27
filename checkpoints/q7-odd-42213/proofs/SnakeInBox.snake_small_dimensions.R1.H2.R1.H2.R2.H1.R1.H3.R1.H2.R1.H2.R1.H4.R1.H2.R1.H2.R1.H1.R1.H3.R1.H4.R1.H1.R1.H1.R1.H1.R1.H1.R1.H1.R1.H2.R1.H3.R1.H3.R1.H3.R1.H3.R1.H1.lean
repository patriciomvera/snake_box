import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s2753084 : Store4 := (node (node (node (node (node (lf 57349) (lf 32988906012708) (lf 123709890978005) (lf 3277107)) (node (lf 10403111059) (lf 864795044787683500) (lf 9003074085041039229092) (lf 126455917625396)) (node (lf 4362346513) (lf 126457663250566) (lf 131407143362735) (lf 4362346513)) (node (lf 3288703013) (lf 50583239802900) (lf 68726792364093) (lf 3288703013))) (node (node (lf 11074084997) (lf 12416508055) (lf 12913288357382577635406) (lf 3195211)) (node (lf 46732801122309) (lf 12953575599) (lf 1071984270166999238) (lf 1867876)) (node (lf 10773348923201055662084) (lf 14027432133) (lf 1007699) (lf 10773348923201055662084)) (node (lf 7449485359) (lf 52232641470487) (lf 69826438225983) (lf 7449485359))) (node (node (lf 11208351879) (lf 1116998273120764072) (lf 17114587343) (lf 3342701)) (node (lf 2214780949) (lf 35738289143840) (lf 136904835899561) (lf 138552827412566)) (node (lf 1324114368627269638) (lf 14966972615) (lf 1126034062429536434) (lf 1324114368627269638)) (node (lf 35737416622097) (lf 136903762043093) (lf 3293443) (lf 35737416622097))) (node (node (lf 11745222791) (lf 8389107771) (lf 6913040483) (lf 139647641436176)) (node (lf 414364153214615572) (lf 1459212463857246212) (lf 130307497500845) (lf 414364153214615572)) (node (lf 468400752277372936) (lf 6107603027) (lf 136904768684216) (lf 468400752277372936)) (node (lf 12953460905) (lf 9224371956933029675162) (lf 3211559) (lf 12953460905)))) (node (node (node (lf 1106053) (lf 103916265447589) (lf 139103322218709) (lf 3326271)) (node (lf 1220629) (lf 69823350956091) (lf 9003074085041038983332) (lf 1572928)) (node (lf 15100813457) (lf 1695949) (lf 16040960177) (lf 15100813457)) (node (lf 4094009381) (lf 119311307530437) (lf 68726725247036) (lf 4094009381))) (node (node (lf 13221666949) (lf 101167016493206) (lf 123710025162959) (lf 3342667)) (node (lf 116558232961156) (lf 17114325179) (lf 1071983720075411622) (lf 2080894)) (node (lf 99517145063557) (lf 15906480325) (lf 679987) (lf 99517145063557)) (node (lf 11879702695) (lf 51682885648406) (lf 69826371108926) (lf 11879702695))) (node (node (lf 13356032135) (lf 12819341499) (lf 53332622934096) (lf 3309935)) (node (lf 2147647496) (lf 106115691323553) (lf 68726792429645) (lf 138553498501216)) (node (lf 15503532199) (lf 16040714383) (lf 16712114357) (lf 15503532199)) (node (lf 11215841098488869093392) (lf 136354006221012) (lf 3211529) (lf 11215841098488869093392))) (node (node (lf 44533509398537) (lf 4362575917) (lf 1876069) (lf 117659019165736)) (node (lf 14966595735) (lf 125908377182341) (lf 69826438291535) (lf 14966595735)) (node (lf 8560081976655523119240) (lf 12470404365078758055954) (lf 8389615675) (lf 8560081976655523119240)) (node (lf 3959857203) (lf 6510321755) (lf 3162411) (lf 3959857203)))) (node (node (node (lf 1409359877) (lf 6936804533563976614036) (lf 53332690034775) (lf 3227973)) (node (lf 46732801122323) (lf 1432213955031851054) (lf 61029808136231) (lf 125357211287616)) (node (lf 1351717) (lf 1679437) (lf 15906709681) (lf 1351717)) (node (lf 12685025453) (lf 119311307415701) (lf 1139548161054703804) (lf 12685025453))) (node (node (lf 4764803079) (lf 12416622761) (lf 15101321423) (lf 3162451)) (node (lf 1252047976952643590) (lf 2089151) (lf 66527500754985) (lf 126458065109076)) (node (lf 125906229436549) (lf 7449747535) (lf 2007251) (lf 125906229436549)) (node (lf 16040452263) (lf 122610110881991) (lf 140203706269886) (lf 16040452263))) (node (node (lf 2751537157) (lf 16845889723) (lf 123710025212065) (lf 3219847)) (node (lf 119859250946194) (lf 869299194305118384) (lf 16980484325) (lf 139653278580836)) (node (lf 1035923583082487942) (lf 1513254010252525584) (lf 16443547861) (lf 1035923583082487942)) (node (lf 106114751783057) (lf 6241869907) (lf 3277079) (lf 106114751783057))) (node (node (lf 7674638256168252850312) (lf 8389107765) (lf 57731139018789) (lf 138549740404776)) (node (lf 999903581619536014) (lf 56630687948871) (lf 17114718439) (lf 999903581619536014)) (node (lf 483373) (lf 14698602707) (lf 16980599003) (lf 483373)) (node (lf 12550840499) (lf 68725987057749) (lf 3309867) (lf 12550840499)))) (node (node (node (lf 4630683653) (lf 9002857884217955877012) (lf 69825498701903) (lf 3227975)) (node (lf 3556941829) (lf 140200686117051) (lf 495453140528185382) (lf 139650862661696)) (node (lf 55528894308389) (lf 6241755205) (lf 130857723101360) (lf 55528894308389)) (node (lf 15906349229) (lf 9002984002601856041108) (lf 1139544861982818492) (lf 15906349229))) (node (node (lf 4765048839) (lf 16711622825) (lf 17114587355) (lf 3309923)) (node (lf 1237127) (lf 35738356260897) (lf 16712016103) (lf 123159664394326)) (node (lf 1368103) (lf 14027448519) (lf 2056371) (lf 1368103)) (node (lf 8781505959783715618958) (lf 972895731106496662) (lf 3195139) (lf 8781505959783715618958))) (node (node (lf 9887797121270329483268) (lf 1548349) (lf 1013431976714698912) (lf 117657408552976)) (node (lf 6241624085) (lf 869298094524989600) (lf 16980484269) (lf 139654620758136)) (node (lf 26940786663433) (lf 123709085556881) (lf 136905574121688) (lf 26940786663433)) (node (lf 11879686313) (lf 14832853203) (lf 3227941) (lf 11879686313))) (node (node (lf 5570224147) (lf 106115557138605) (lf 468429893160960036) (lf 116560312827956)) (node (lf 532513) (lf 118211393151111) (lf 17114718383) (lf 532513)) (node (lf 1532077) (lf 1744981) (lf 16846119099) (lf 1532077)) (node (lf 1482805) (lf 8389402717) (lf 3244337) (lf 1482805))))) (node (node (node (node (lf 155653) (lf 32988906012692) (lf 139103322218715) (lf 3309875)) (node (lf 14161207443) (lf 1135012671898730668) (lf 8707908163813707907236) (lf 136351522422836)) (node (lf 6509830161) (lf 126458200121478) (lf 1144045712428351662) (lf 6509830161)) (node (lf 4094042157) (lf 46734747664404) (lf 68727664902236) (lf 4094042157))) (node (node (lf 13221568645) (lf 12819161239) (lf 123710025195735) (lf 3244363)) (node (lf 117110136283283) (lf 140200686117039) (lf 1071984270166999206) (lf 1884262)) (node (lf 10773348927599370608644) (lf 14832771277) (lf 1007667) (lf 10773348927599370608644)) (node (lf 4228243495) (lf 47834326425623) (lf 69827176546398) (lf 4228243495))) (node (node (lf 13355835527) (lf 4228358203) (lf 1843297) (lf 3162479)) (node (lf 2147663892) (lf 35738289045536) (lf 16712016041) (lf 125359358771296)) (node (lf 11745435815) (lf 16040714439) (lf 16980582645) (lf 11745435815)) (node (lf 35737416605737) (lf 136904298930391) (lf 3326211) (lf 35737416605737))) (node (node (lf 13892968591) (lf 35738221977645) (lf 194620404039779) (lf 105564391079976)) (node (lf 414364153214566412) (lf 1459221259950268420) (lf 139104127393965) (lf 414364153214566412)) (node (lf 468400752277356552) (lf 5704933395) (lf 2056315) (lf 468400752277356552)) (node (lf 12953460881) (lf 1810525) (lf 3227943) (lf 12953460881)))) (node (node (node (lf 1204357) (lf 103916265447573) (lf 139103322218701) (lf 3350935)) (node (lf 172051) (lf 69823350956079) (lf 1892455) (lf 116561118134336)) (node (lf 15101075617) (lf 1794253) (lf 16040927409) (lf 15101075617)) (node (lf 3020201997) (lf 121510330785941) (lf 139105067180221) (lf 3020201997))) (node (node (lf 13221798021) (lf 104465954029718) (lf 140202833862871) (lf 3211601)) (node (lf 1237015) (lf 17114325179) (lf 1908841) (lf 117661971955796)) (node (lf 125906229469349) (lf 13758931085) (lf 67076786634802) (lf 125906229469349)) (node (lf 12819243183) (lf 47834259308566) (lf 140204511707358) (lf 12819243183))) (node (node (lf 1122313) (lf 12685107355) (lf 53332622934048) (lf 3342703)) (node (lf 1270064576834265106) (lf 106115557171377) (lf 68726792429613) (lf 139653010145376)) (node (lf 11745419399) (lf 1712209) (lf 16980549861) (lf 11745419399)) (node (lf 11215908654132681342992) (lf 136354476007638) (lf 3326217) (lf 11215908654132681342992))) (node (node (lf 2951623176328392572936) (lf 68723839311917) (lf 59930162520133) (lf 123156577386536)) (node (lf 14966513807) (lf 116561924366468) (lf 69826438291503) (lf 14966513807)) (node (lf 8560118005452542083208) (lf 14430150867) (lf 8523833435) (lf 8560118005452542083208)) (node (lf 3557187603) (lf 68725718605909) (lf 3195179) (lf 3557187603)))) (node (node (node (lf 2483101701) (lf 9002857885867424759972) (lf 69825498701915) (lf 3293509)) (node (lf 172037) (lf 1432213954964701230) (lf 495453140528414790) (lf 126456722931776)) (node (lf 29140078370853) (lf 5436448837) (lf 130857723298000) (lf 29140078370853)) (node (lf 15906250925) (lf 121510330671253) (lf 1139548161054572732) (lf 15906250925))) (node (node (lf 1543626759) (lf 16711622837) (lf 17114603743) (lf 3211615)) (node (lf 1237139) (lf 17114325167) (lf 66527500738601) (lf 136353669906516)) (node (lf 810742502202318980) (lf 6375989319) (lf 2007219) (lf 810742502202318980)) (node (lf 12819226767) (lf 119311441649815) (lf 1148555359906676926) (lf 12819226767))) (node (node (lf 2751602697) (lf 12550824091) (lf 123709890961569) (lf 105562780467216)) (node (lf 6241624091) (lf 869299194305118368) (lf 15906676941) (lf 138553901154406)) (node (lf 1384489) (lf 15101206735) (lf 16443547829) (lf 1384489)) (node (lf 12953460911) (lf 8255152219) (lf 3326231) (lf 12953460911))) (node (node (lf 1204243) (lf 106115557187765) (lf 59930162274341) (lf 139649252048936)) (node (lf 999903581216882830) (lf 56630687883271) (lf 16040911055) (lf 999903581216882830)) (node (lf 483375) (lf 14430134419) (lf 16980598971) (lf 483375)) (node (lf 12148170899) (lf 6510321749) (lf 3326251) (lf 12148170899)))) (node (node (node (lf 4630814725) (lf 9002857885867424645268) (lf 69825364451415) (lf 3293511)) (node (lf 5704425477) (lf 12953575599) (lf 128108608413863) (lf 1736788)) (node (lf 55528088969221) (lf 7315497029) (lf 130857454665904) (lf 55528088969221)) (node (lf 1433647) (lf 9003002017000365523092) (lf 2089087) (lf 1433647))) (node (node (lf 10134560903) (lf 106115288703145) (lf 140202699579599) (lf 3178861)) (node (lf 14429642887) (lf 35738221944865) (lf 15638257833) (lf 125358687682646)) (node (lf 56628003282983) (lf 14966989007) (lf 1859795) (lf 56628003282983)) (node (lf 1450033) (lf 999917878962077846) (lf 3227907) (lf 1450033))) (node (node (lf 112161729912964) (lf 35738222026805) (lf 1013431976446263456) (lf 125353990062096)) (node (lf 6241624077) (lf 1613893) (lf 15906480301) (lf 139654889193596)) (node (lf 26940786647049) (lf 15101206673) (lf 136905574121656) (lf 26940786647049)) (node (lf 106114751766673) (lf 14967070931) (lf 3309861) (lf 106114751766673))) (node (node (lf 10134659219) (lf 139101174472885) (lf 486445941139210276) (lf 117659824472116)) (node (lf 794657) (lf 127007486173319) (lf 16040714415) (lf 794657)) (node (lf 1532079) (lf 51132995624981) (lf 1144052860663316666) (lf 1532079)) (node (lf 33538661834789) (lf 68725718556749) (lf 3326257) (lf 33538661834789))))) (node (node (node (node (lf 155655) (lf 29140413874196) (lf 139103053766869) (lf 3211583)) (node (lf 14161240211) (lf 1135011022429913260) (lf 9003056068993060733092) (lf 138550545711156)) (node (lf 6510092321) (lf 745549) (lf 16040960233) (lf 6510092321)) (node (lf 3288702989) (lf 50583239688212) (lf 68727664902204) (lf 3288702989))) (node (node (lf 13221601413) (lf 104465954128038) (lf 140202833862875) (lf 3260747)) (node (lf 117110136283269) (lf 17114341567) (lf 1044962122311188646) (lf 2031736)) (node (lf 99517413531813) (lf 15906513101) (lf 811091) (lf 99517413531813)) (node (lf 7449468967) (lf 52232641372183) (lf 69827176546366) (lf 7449468967))) (node (node (lf 11208417415) (lf 4228341811) (lf 53332690051153) (lf 3211631)) (node (lf 1476558856) (lf 35738154827808) (lf 1117020816129425576) (lf 126458870415456)) (node (lf 127005338443943) (lf 13893165199) (lf 16712114405) (lf 127005338443943)) (node (lf 35737416605713) (lf 136904298930389) (lf 3350935) (lf 35737416605713))) (node (node (lf 927837190414786694) (lf 4362575925) (lf 15504023779) (lf 1376296)) (node (lf 10805797015) (lf 125908377247941) (lf 1135037413527748780) (lf 10805797015)) (node (lf 6789194545579406164104) (lf 6107619411) (lf 8523849851) (lf 6789194545579406164104)) (node (lf 7084346957107568115856) (lf 53332555817045) (lf 3260711) (lf 7084346957107568115856)))) (node (node (node (lf 1204359) (lf 101716973625493) (lf 139103053717709) (lf 3178821)) (node (lf 3556941843) (lf 1432179870104240174) (lf 61029942616135) (lf 117660629778496)) (node (lf 123708011454609) (lf 1794255) (lf 16040730801) (lf 123708011454609)) (node (lf 7315365933) (lf 121510599237829) (lf 139104127525053) (lf 7315365933))) (node (node (lf 1543577607) (lf 104465551376534) (lf 15101321431) (lf 3244369)) (node (lf 5838659603) (lf 1564847) (lf 66527500755045) (lf 123159530176596)) (node (lf 125906229502117) (lf 5436465223) (lf 2056437) (lf 125906229502117)) (node (lf 12819226791) (lf 51682885550102) (lf 140204511707326) (lf 12819226791))) (node (node (lf 2751537159) (lf 16845873339) (lf 53332622835744) (lf 3252619)) (node (lf 12550627475) (lf 106115557171361) (lf 1639370194458083372) (lf 126459138850916)) (node (lf 15503581351) (lf 53331750412305) (lf 16980549845) (lf 15503581351)) (node (lf 106114751783081) (lf 136354476007636) (lf 3195149) (lf 106114751783081))) (node (node (lf 7674638247921714299016) (lf 8389140541) (lf 59930162520101) (lf 126455112319016)) (node (lf 999903581619568790) (lf 125358017388676) (lf 1648378493358686254) (lf 999903581619568790)) (node (lf 8560118009301034123400) (lf 14698586323) (lf 8523833403) (lf 8560118009301034123400)) (node (lf 1378133375302656018) (lf 6241869909) (lf 3244331) (lf 1378133375302656018)))) (node (node (node (lf 4630585349) (lf 9002857885867424759956) (lf 53332690001999) (lf 3342661)) (node (lf 434197) (lf 12953575611) (lf 495453140528414758) (lf 136352327729216)) (node (lf 55528357437477) (lf 6241787981) (lf 130857723297968) (lf 55528357437477)) (node (lf 12684992677) (lf 9003002018649834406084) (lf 1139548160517701820) (lf 12684992677))) (node (node (lf 2617434119) (lf 12953526441) (lf 140202699612375) (lf 3293535)) (node (lf 14429642899) (lf 1581121) (lf 15638257893) (lf 138552693194836)) (node (lf 1026915284316102788) (lf 7449731143) (lf 2056419) (lf 1026915284316102788)) (node (lf 16040583343) (lf 999917878962176198) (lf 3162371) (lf 16040583343))) (node (node (lf 9740061023700435124228) (lf 16845856923) (lf 1013431976714764496) (lf 1179664)) (node (lf 6241624097) (lf 869299194305052832) (lf 15906676909) (lf 139653412798566)) (node (lf 26940786663461) (lf 123709085573265) (lf 16443416757) (lf 26940786663461)) (node (lf 11879702673) (lf 6376087635) (lf 3244315) (lf 11879702673))) (node (node (lf 1543675923) (lf 139101174472891) (lf 486445941139456068) (lf 105565196386356)) (node (lf 1318945) (lf 1468229558850871302) (lf 16040911023) (lf 1318945)) (node (lf 163831125229612) (lf 14698569875) (lf 17114816731) (lf 163831125229612)) (node (lf 1532083) (lf 68725987057741) (lf 3178801) (lf 1532083)))) (node (node (node (lf 9463472261) (lf 12416606375) (lf 69825364418639) (lf 3342663)) (node (lf 5704687637) (lf 1581247) (lf 127008828350631) (lf 1753174)) (node (lf 55528894341157) (lf 7315628109) (lf 129757943038128) (lf 55528894341157)) (node (lf 3288719399) (lf 1761367) (lf 69827243663423) (lf 3288719399))) (node (node (lf 11208302727) (lf 136902151184565) (lf 14967038159) (lf 3195245)) (node (lf 1761431) (lf 292768064666468384) (lf 16712016101) (lf 126458199326806)) (node (lf 56627600613383) (lf 16040730831) (lf 1859763) (lf 56627600613383)) (node (lf 35737416622121) (lf 999917328870719638) (lf 3252619) (lf 35737416622121))) (node (node (lf 11745239183) (lf 4362575931) (lf 1013430876934635680) (lf 126453501706256)) (node (lf 270233571573268492) (lf 55531042086981) (lf 139104127590605) (lf 270233571573268492)) (node (lf 468400752277372964) (lf 1728595) (lf 136905573990584) (lf 468400752277372964)) (node (lf 12953460909) (lf 14698569883) (lf 3326245) (lf 12953460909))) (node (node (lf 10403094675) (lf 139101174472877) (lf 128108474179749) (lf 123157382692916)) (node (lf 4362346513) (lf 127008023044231) (lf 140203773452495) (lf 4362346513)) (node (lf 12483674284) (lf 51132995510293) (lf 2072701) (lf 12483674284)) (node (lf 29140480991253) (lf 6241820749) (lf 3195187) (lf 29140480991253))))) (node (node (node (node (lf 141838207991812) (lf 32988905898004) (lf 123709890928845) (lf 3277119)) (node (lf 7748434236364146507923) (lf 1564735) (lf 9003074083391570215076) (lf 139650057355316)) (node (lf 12953329809) (lf 181425459019852) (lf 16040960209) (lf 12953329809)) (node (lf 7315267629) (lf 121510599237843) (lf 68727664771132) (lf 7315267629))) (node (node (lf 11074183301) (lf 104465954128022) (lf 15101321435) (lf 3293515)) (node (lf 98966046916740) (lf 1564859) (lf 1071984270166769830) (lf 2064508)) (node (lf 125905692598437) (lf 14832738501) (lf 811059) (lf 125905692598437)) (node (lf 7449600047) (lf 51682885648454) (lf 69827176415294) (lf 7449600047))) (node (node (lf 13355901063) (lf 4228341787) (lf 53332690051105) (lf 3285391)) (node (lf 2147663880) (lf 106115691421857) (lf 1941613) (lf 136354475212896)) (node (lf 11342766215) (lf 16040845519) (lf 16712114389) (lf 11342766215)) (node (lf 35737416572945) (lf 123159866687700) (lf 3178761) (lf 35737416572945))) (node (node (lf 26939175837705) (lf 68723839311925) (lf 15436906723) (lf 116559507521576)) (node (lf 10805764239) (lf 125907840311429) (lf 1957999) (lf 10805764239)) (node (lf 8560118009301034123428) (lf 5839151123) (lf 8389615707) (lf 8560118009301034123428)) (node (lf 1466419) (lf 68725987057755) (lf 3326247) (lf 1466419)))) (node (node (node (lf 9798992004) (lf 103915996881045) (lf 1826911) (lf 3195205)) (node (lf 5704425491) (lf 1432213955031851066) (lf 61029808365639) (lf 123158187999296)) (node (lf 123158188531856) (lf 14631420108) (lf 15906709713) (lf 123158188531856)) (node (lf 11879686309) (lf 121510599237781) (lf 1139548161054703836) (lf 11879686309))) (node (node (lf 2617319431) (lf 12953526453) (lf 140202833862863) (lf 3293521)) (node (lf 5838659591) (lf 17114325167) (lf 57731273498665) (lf 125358553464916)) (node (lf 125905692565637) (lf 6376005711) (lf 2007267) (lf 125905692565637)) (node (lf 11745419407) (lf 119311441748167) (lf 140204511576254) (lf 11745419407))) (node (node (lf 1140924421) (lf 12819325083) (lf 53332488618016) (lf 3187075)) (node (lf 14698373275) (lf 106115557105825) (lf 1639378441399271468) (lf 136354743648356)) (node (lf 15503515783) (lf 53331750395921) (lf 16980549813) (lf 15503515783)) (node (lf 11879702697) (lf 6376104027) (lf 3244301) (lf 11879702697))) (node (node (lf 7674638256168252850316) (lf 4094074925) (lf 59930430971973) (lf 136350717116456)) (node (lf 999903581619568782) (lf 1630279) (lf 1648386740299874350) (lf 999903581619568782)) (node (lf 8560118009301034107016) (lf 14295916691) (lf 17114833147) (lf 8560118009301034107016)) (node (lf 1482931) (lf 53332555767885) (lf 3260715) (lf 1482931)))) (node (node (node (lf 2483200005) (lf 9002839869819446395028) (lf 69825498701911) (lf 3211591)) (node (lf 696341) (lf 12953575611) (lf 468430992672604198) (lf 138551351017536)) (node (lf 29139809902597) (lf 7315529805) (lf 1071986469257216176) (lf 29139809902597)) (node (lf 15906218149) (lf 9003002018649834406036) (lf 9335178535360133824700) (lf 15906218149))) (node (node (lf 4764917767) (lf 16711688377) (lf 14967070935) (lf 3318163)) (node (lf 14429642899) (lf 35738356260913) (lf 136904835916005) (lf 139652204838996)) (node (lf 1026919682631049348) (lf 7449862223) (lf 2056403) (lf 1026919682631049348)) (node (lf 16040452239) (lf 999917878962176150) (lf 3187075) (lf 16040452239))) (node (node (lf 92368171745412) (lf 9224227824150620029082) (lf 1013431976714764448) (lf 116557896908816)) (node (lf 6241296397) (lf 869299194036617376) (lf 16980484301) (lf 138555109113976)) (node (lf 22542605918217) (lf 15101206733) (lf 2039929) (lf 22542605918217)) (node (lf 106114751766697) (lf 6376087579) (lf 3195173) (lf 106114751766697))) (node (node (lf 5570207763) (lf 139100906021045) (lf 486445941139456036) (lf 1474612)) (node (lf 270353) (lf 127008023109831) (lf 17114718415) (lf 270353)) (node (lf 1433773) (lf 981902380739747986) (lf 17114816699) (lf 1433773)) (node (lf 1466515) (lf 6510321741) (lf 3211569) (lf 1466515)))) (node (node (node (lf 10000343173) (lf 12819308711) (lf 12913288357932669026382) (lf 3162443)) (node (lf 5704687637) (lf 17114341567) (lf 131407143297191) (lf 1835104)) (node (lf 55528894275589) (lf 7315496973) (lf 1007715) (lf 55528894275589)) (node (lf 4228259887) (lf 52232641470535) (lf 69827243532351) (lf 4228259887))) (node (node (lf 13355786375) (lf 136902151184553) (lf 17114587351) (lf 3309933)) (node (lf 14429642887) (lf 35738289143856) (lf 15638241449) (lf 136353804124246)) (node (lf 1324083581899038726) (lf 14027448463) (lf 1728691) (lf 1324083581899038726)) (node (lf 26941189333009) (lf 123709622509781) (lf 3260675) (lf 26941189333009))) (node (node (lf 13892722831) (lf 68723839311931) (lf 1859683) (lf 136349106503696)) (node (lf 414348759649124364) (lf 55531042021381) (lf 139104127590573) (lf 414348759649124364)) (node (lf 468396903785332744) (lf 5839167571) (lf 1121530463204868280) (lf 468396903785332744)) (node (lf 11879686289) (lf 16846119067) (lf 3162407) (lf 11879686289))) (node (node (lf 14161191059) (lf 139100905971885) (lf 9003074085041039229124) (lf 125356405981236)) (node (lf 6510092321) (lf 117661570228358) (lf 140203773452463) (lf 6510092321)) (node (lf 1417261) (lf 50583239802948) (lf 68727732019293) (lf 1417261)) (node (lf 33538661720085) (lf 8389369941) (lf 3227955) (lf 33538661720085))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x84610885330435 0x169a36ec1ef044d 0xd7c1d446df8aca 0x160c290837e8dc3) (w 0xa64151817c8dc7 0x1b9629085a68533 0x16562cc852d0b29 0x112a2ccc09d0405)) (q (w 0x14bc24446e787ea 0x6dc03244838906 0x1ba629e84a28913 0xe5c268802905d9) (w 0x15342b8858f072a 0x14a41d446eb86da 0x163c29b83968ddb 0x15bc2c746ef8a9a))) (q (q (w 0xd7c1c046f18a9a 0x1bd604a82028de7 0x34237bc52904ca 0x179237cc1f703ea) (w 0x42c34b45e58c8e 0xa840be46fb8d92 0x11842494297852e 0x1bf62b785928543)) (q (w 0x1bf237fc6510c41 0x151c2ac47018a9e 0x1c16159817c8e07 0x8aa383c2a50b5d) (w 0xac411347098562 0x1572386c6990e17 0x10b41db470f8a86 0x1c4e29085a28e23)))) (q (q (q (w 0x1c2a38ac56f0b21 0x12b4361471783de 0x1c6e092817c8e33 0xa4a38ec1d702f9) (w 0x1c7e29181e90b46 0x1aca390c4d10b29 0x19e2391c5430a9a 0x189a392c54f0a9a)) (q (w 0x5d418385f10c6e 0x9f427c817c8e4f 0x1574352472984ea 0x153c2a186828e57) (w 0x1cbe2a486768e5b 0x1cc605181f30429 0xb42399c0a3001d 0x13e428a473583c2))) (q (q (w 0x1ce614382268e6f 0x1cee2a7827b0b25 0x3741f182590b25 0x17142f9473d81be) (w 0x51c11545f382ea 0x149c23c473f853a 0x1d0e2b9817c8e83 0x5f22e9c5c50ba5)) (q (w 0x135c2ca4745831e 0x1d260a1822a8e8f 0x1652154c2a902f9 0xd7c1c1474b898e) (w 0x1d3e2b585a68e9b 0x11523a8c57107c1 0x14a41c147538816 0x17c62f881748eab))))) (q (q (q (q (w 0x14723abc5330b1d 0xea23acc4d903b2 0xfe4071475b8dca 0x1d76132820281c7) (w 0xfe43afc2710b0d 0x1d8e05287328ec3 0x1d960dd80f50589 0x99c3b3c5650b0d)) (q (w 0x15e62bc85408ed3 0x161a3b5c2710401 0x14a4101476d8a46 0x1dc620b83a68edf) (w 0x1dce18386ff0c89 0x16aa3bac2650589 0x19342dd47778ade 0x1dee00385ed0ef3))) (q (q (w 0x1df613b827f02f9 0xc1c00387790c45 0x1dfe26385848ef3 0x188a2bdc2550af5) (w 0x46423c47818c9a 0x170e2e285c28f07 0x160a2e2c1f3010d 0x149423a4785898e)) (q (w 0x6540be478786fe 0x1b7410b8215054e 0x7d42a0478983de 0xdfc16d847e8f17) (w 0x1e3e08c815c8f1b 0xe023c8c1f502f9 0x1e561f98793813e 0x112a3cbc2670b0d)))) (q (q (q (w 0x134c23f4799820a 0xce426d830e8f37 0xf1a3cec51b0a2a 0x16b429685590762) (w 0xde4221821f0b62 0x146c0c985128f3f 0x14b415885ac8f43 0x127c24d879f0ab6)) (q (w 0x14b41d885aa8f3f 0x15623d1c55b0ac2 0x16c42d683b10a5a 0x151c1e085588763) (w 0x144c3d084e48f4b 0x1e9e1a082fe89cb 0x151c1e347a98b62 0x87c3d5c55b0ac2))) (q (q (w 0x124221839d0f52 0x1aaa3d4c49f0936 0x1eb62ad87a30a8e 0x5f21d8c21f0761) (w 0x16ac0d487af8aee 0xce41a0851b0f42 0x1eb41d8c3b105fe 0x126c024879f0f52)) (q (w 0x99c162479f893e 0x1a3433d81050f53 0x146c0dd82370466 0x127c02482ff0672) (w 0x15ec2a047ad8936 0xd0407983a706ba 0x15f417782ff061a 0x88410e82ff068a)))))) (q (q (q (q (q (w 0x12740248417043e 0x254064457b8f5a 0x15ee2bd86a88f5b 0x1ea40dd877f0a29) (w 0x8cc33c8267020a 0x1dfe2b2849f0936 0x1a2c11e87610cf1 0x1e9435b85650efe)) (q (w 0x1d822bdc49b0af6 0x19e435b87618aca 0x1e7c2bd85490a8e 0x15243b086788af7) (w 0x1adc24d855b0a8e 0x126c2bd855b0a8e 0xd2c227457b8f3e 0x1dfe2b285828ec3))) (q (q (w 0xe023c2c7850901 0x16ec00347a58a42 0x15143c245bb8b7a 0x16f608881190da2) (w 0x2743d8c5290701 0x1ed62a2847e8f67 0x2743d985bd0409 0x127424d86730f4a)) (q (w 0x2743cf814907e2 0x6a416845bd8af6 0x15943af479f835a 0x15ee2bd85bd07e2) (w 0xb522dec7b10409 0x89a3afc1ad0352 0xf7c04347a5853a 0xf7e1198676810f)))) (q (q (q (w 0x15ec3d8c72f0ab6 0xdc42bc457b8936 0x1ede2f9864a8f67 0x160a3dcc0ab0185) (w 0x1e4411347bb8636 0x84a3dfc14d0f7b 0x9442a047c183de 0x5340be87bf03ea)) (q (w 0x1f160a2817c8f87 0x5d23e3c2870b49 0x148c101477b8ef6 0x1e5c133809d0f93) (w 0x17b62f681748f2f 0x1f2e1c085210b05 0xc1a3e6c51f08e9 0x9cc0be46238c46))) (q (q (w 0x1f4629085868f9f 0x15cc3c547d386fe 0x146c3d081a902fa 0x1f5e26884808fab) (w 0x8523ecc0270429 0x27410247db832a 0x1f7e11987c08fbb 0x12023f0c2330db9)) (q (w 0x6442ca47e389be 0x138c3ea83230f3a 0x15c42b9830f02fa 0x150c2ac44e38a82) (w 0x1f9e29185a68fcb 0x16d62db85b5000d 0x1bca2dbc3f30701 0x1fae04b87e987e6))))) (q (q (q (q (w 0x112a3f6c3f30895 0x27437947ef81f6 0x1fce05583ac8fe3 0xe023fac2b10b65) (w 0x103c22547f7812e 0x1fee04480c28ff3 0xeaa3fec56f0b59 0x8dc2ad47ff86be)) (q (w 0x92c0cc82809003 0xe1c401c5930b1e 0xa243db43878a82 0x168c2d381a709da) (w 0x14dc1c380f28f6f 0xd1419c83410faa 0xbdc1d784e2870f 0x127c24d8443078e))) (q (q (w 0xbfa1d7c21d093a 0x8741d783c1070e 0x5341198221043e 0x156424e849f0092) (w 0x8dc2a1849b0ab6 0x8762a1849b0ab6 0x31a1c3c2e90909 0x105c22543af81f6)) (q (w 0x138e04c80c8893b 0x80a3eac40f076d 0x79c10148058eda 0x20261fc844a900f) (w 0x202e1b781f70a81 0x1a9a406c1490cc5 0x1fa210ec21d0af6 0xdac1db457b813e)))) (q (q (q (w 0x9541298540901f 0xc1c37f863284a7 0x6bc03242558842 0x1bfe13c87ce80cb) (w 0x1f3e1f180f508b1 0x127c24d80490761 0x14b43d385aa8763 0x1241d8855b0f46)) (q (w 0x156a1d8c49f0936 0x81a24dc5490466 0x1e9e08c87a3813a 0x1aa2408c111040d) (w 0x3e416243b18762 0xffc2c3481384da 0x11da40bc271102b 0x1bca40cc2050a4e))) (q (q (w 0x207604f881b87fe 0x207e28d83250a29 0x156a410c0971035 0xf0c2ae4823897a) (w 0x14e40c78212904b 0xb5a413c1930b22 0x174038482983a6 0x20b61ff83809057)) (q (w 0x151c417c3c50ab9 0x20ce25c855a9063 0x20d625b84650949 0x1f7a41bc5491049) (w 0xed23ecc1ef0fb2 0x16ba41cc3710846 0x195241dc29f0856 0x10cc2d7483d80a6))))))) (q (q (q (q (q (q (w 0x21060ee82d8907f 0x2052307c6510c1d 0x2ac38648158aca 0x7c409a82128e1b) (w 0x124114484382f2 0x13ac3934845808e 0x12e42b044e989d2 0x212623284a2908f)) (q (w 0x2102425c1d30dfd 0x77414b484184f2 0x12a2426c2d305b2 0x8a2427c4e705de) (w 0xb5a428c1390156 0x76c14b48538352 0x89242ac2d305b2 0xa7c1124857829a))) (q (q (w 0x203e1df880e90b3 0x164242dc4b10d45 0x6ac3a2485d89a2 0xb6410a821b03e2) (w 0x1d1629a85ac8437 0x16aa42fc2991051 0x170c003486189e2 0xa6c42982248b87)) (q (w 0xb5c14d86fe90a7 0xabc154486385b2 0x21960bd82828553 0x219e2a98131042d) (w 0x16b4434c1b10449 0x8a2435c56f055e 0x6b60f786dd035a 0x1252436c57302fa)))) (q (q (q (w 0x1f6c10b486f88c2 0x21c612685408fb7 0x1e22439c461092d 0xa7c36e4789835a) (w 0x7bc435877c90eb 0x21de3d785ac90d7 0x21e6085829705ad 0x21ee00680090151)) (q (w 0xe5a43ec0450449 0xa6c414487f8812 0x20a613e827502fa 0x220613e827502f9) (w 0xa160bb817b0509 0x1282441c5390b59 0xa74115488588ca 0x22262b285a4910f))) (q (q (w 0x16c42d784f90f5d 0x223613686d29117 0x1842447c26d0d4d 0x1e0617183070f02) (w 0x2132382c7051115 0x121a431c8631096 0x224e2c788918a6a 0x86e13d821b05a5)) (q (w 0x1921a4c3490911 0x15243ef40658082 0x1f7e11788748913 0x1f8a39fc0b90e7d) (w 0x8cc3ec47e38a96 0xe1e2a883868fb3 0x209a43ac54b1125 0x1704003482784fe))))) (q (q (q (q (w 0x16e62dc80068b83 0x5d2003c5bf000d 0x17ac0ba45bf8bd2 0x5d62f781748bd3) (w 0x7b22f5c5ff03d9 0x17f40f645ef8c02 0x7b630181ec8bfb 0xc1a2ffc61f060d)) (q (w 0x189418346018c42 0x187e31383068c07 0xda2183c629060d 0x18e423143698c62) (w 0x177e32785de88c7 0x16fa310c64f0c85 0x193c2ff45bf8c9e 0xda632783688bff))) (q (q (w 0x175a2e6c6510b99 0x194431e45d78ca2 0x16e632885b88c4b 0x17f22f4c6510bd1) (w 0x194430045fd8ca2 0x176632685d88c03 0x18422f1c64d0bc5 0x193430c46118c9a)) (q (w 0x17ae32685ea8c33 0x5d2003c647000d 0x191c30141758c8e 0x184e31b86128c07) (w 0x18ba30dc6370c35 0x18dc31a46278c6e 0x170631b85c08c53 0x182230fc6370c3d)))) (q (q (q (w 0x182c2ee46098c16 0x179e30585e68bbb 0x17ea2e5c60b0b95 0x8d439f45fb8c16) (w 0x18be2a487d88c17 0x8aa318c54f104d 0xc2c37546358f7e 0x18e629382048c6f)) (q (w 0x11ea31ec1191031 0x1d0410046438232 0x12cc35046478232 0x7ac0f4877a8c9b) (w 0x81c10181170c9f 0x1bae0a484a48ca3 0x85239fc1990b25 0x14e42bb87db0506))) (q (q (w 0x4ac0f982168e83 0x1f6615482268f7f 0x11e40c3831b0e4d 0x4a410b481988ee) (w 0x224e2a781ef104f 0x11523a0c52d0e81 0xa6c16b489586a6 0x215444081d1112f)) (q (w 0x226e16d839a9133 0x158c25484e70b49 0x9c109489d8a6a 0x210e42181f1113f) (w 0xb4c31881ab02fa 0x1de2450c21b05b2 0x134451c36306c2 0x1d563aa8202914b)))))) (q (q (q (q (q (w 0x16542c981930e85 0x151c1e0855c8327 0x4ec09e877a8e87 0x229e2b785ae8277) (w 0x228613d854f1141 0x85401381970269 0x16542c985390426 0x7c442182149153)) (q (w 0x76c0e8817c9087 0x1d3e209874e83b7 0x1742455c0930191 0xd4003c0b1000e) (w 0xe0402888a48ba3 0x22961f980970192 0x7bc11780bd0f49 0x22be235852a915b))) (q (q (w 0xf94458c4130895 0x57442880c29167 0x22d621f88a690a3 0xa4245bc3e30e95) (w 0x1f02147c28f02e6 0x15cc2c94291845e 0x22ee15288a69173 0xfa445848bd887e)) (q (w 0xcae195805a9163 0x11d423b811b05c1 0x4440448850917f 0x7bc11787c1042a) (w 0x230628f88be90a3 0xc3a06fc08b01bd 0x1702461c43d086e 0xf8c1c048c58116)))) (q (q (q (w 0x23261178226918f 0xb82465c0bf001d 0x23360b1847b00a2 0x984467c5690b0d) (w 0x2d605a88ca91a3 0x232e0cf81a10b49 0x234e0cf81a10b51 0x31c0af80350b69)) (q (w 0x14c04d808f08e6 0xd841a8838106fe 0x18ec31f85ff0c4e 0x112c18b832f099e) (w 0x180431548d5889e 0x23660f7821891af 0x134063803502bd 0x235e46b835091b7))) (q (q (w 0x17da46ec2b1114d 0xc5c0e584cf0c4a 0x18ec26748df830e 0x61c18b85ff8bfe) (w 0x23560c388d491c3 0x112c19782dd1149 0x3ec46a8787089e 0x2356028815e914b)) (q (w 0x168a471c1870bfd 0x206428f846109da 0x19140e581710302 0x17d2472c6010bee) (w 0x133a473c1cb0b7e 0x170c30a48e9830e 0x852475c01905c2 0x322476c1ef045e))))) (q (q (q (q (w 0xbdc18748ef8032 0x11842a086a30ae2 0x7bc23a83bd08be 0xdac05e83110626) (w 0x153c34d88d711c2 0x2c42e9830688bf 0x5343be40b191b6 0xcbc207845e8ba7)) (q (w 0x71c344445f8826 0x1504278846691c3 0xdac2b7877703de 0x23c62a7869b0d52) (w 0x17ae12285eb0bd9 0x1df22e9c5d30da9 0x103c47848f38362 0x229445688e108be))) (q (q (w 0x117e07d844f0896 0x222a452c4ed0b49 0x8bc14f82d104f2 0x117e22f86a691e3) (w 0x113c19782610e4d 0x1d9c0c188cb0826 0x23d62b285830992 0x23de27684610a55)) (q (w 0x132c47cc1830b11 0x17c4313835091f7 0x233e12f88ce91fb 0x23fe47d88d111cd) (w 0xd4431585fd0a55 0x31c0af807508da 0x37a2fec1f90192 0x18ac2e685b900b2)))) (q (q (q (w 0x17f4028804d06a2 0x159c1ea83d70b06 0x37e227832f04aa 0x132418987cd0b05) (w 0x5cc0ce80de87af 0x113c1eb88fb11fe 0xcbc47e40df81f6 0x6f4467844f07ae)) (q (w 0x37e07d88fb01be 0x236c2f7846d0a55 0xf542c180930b76 0x17b431484210ace) (w 0x7e446885f102ea 0x6fc06480c700ea 0xcbc47a80df00a6 0x117c47d80fb089e))) (q (q (w 0x5ce21f869881bf 0x125a06fc0df0fdd 0x67443741bf806e 0x26c06443d78342) (w 0x118423b442180a2 0xe1416e88a288bf 0x1bfc108446d8702 0xcdc24944c9845e)) (q (w 0x23ba2f7c3330b9b 0x1d42e145fd80a2 0x56c08d80c9018e 0x153c13d88ec8c53) (w 0xd601a81be8f9b 0x15bc158843f0b5d 0x17e20dfc6970d32 0xc4c17045f98b76)))))))) (q (q (q (q (q (q (q (w 0x23be21f86da91db 0x235247ac4f10a35 0x18ec32085b50c52 0x153c3be82188c53) (w 0x13260f784c90d2e 0x8bc2a7827b0f81 0x32404484c891ab 0x13e415787fc8993)) (q (w 0x23f614f82d091f7 0x72c2fb83f70c01 0x6040ad84c90336 0xc742ff48ff8222) (w 0x17fe40c847702e2 0x240618c831d08f5 0x240e311808b0b75 0x13b40b8828d0b49))) (q (q (w 0x17ec32488cb0396 0xc1c30f851f0c0e 0x238c22f84770c06 0xf3c22388ff1202) (w 0x35c03541718832 0x1d408d80070066 0xcc48080b08067 0x14c06380c900ea)) (q (w 0x11141e7841902e2 0x1dc1b44033888e 0x8b2035c37b07a2 0x2c60f78077817a) (w 0x168c2f5833111ed 0x1d4310806b0b4e 0x31c06485f50ada 0x6040ad81cb11ce)))) (q (q (q (w 0x23b2035c8d303f2 0x239432283e50c1e 0x17f42d1833109da 0x117c23b847b0a3e) (w 0xc5446988df00d6 0x8bc470406b889a 0x31c05584c9035a 0x147c2ff40d780a6)) (q (w 0x8b4143874f0b4e 0x35c088815f0272 0x14c1a680c70156 0x234c07d844d00d6) (w 0xce06f81ef0066 0x1ae45f837d08e9 0x86406bc5390b25 0x72e18e88e282e3))) (q (q (w 0xb0414483f70e4d 0x32404488d904b2 0x6f4082811102b6 0x10641e7854f0386) (w 0xa2432288a486d3 0x117c28f87270c02 0x72c1b4890108ee 0x6f406f83cf0832)) (q (w 0x19021b4c0330386 0xf46474837b8be6 0xcc4035851f0b45 0x17cc30a83e90e4e) (w 0x964160828907a2 0x56c064808911b2 0xc540e181bd0222 0x1d3a035c105089a))))) (q (q (q (q (w 0x72e1e881cb0512 0x11dc22f851f0f6d 0xf4423b41cb8396 0x16a42d182890a3e) (w 0x1ac18a81cb0662 0x37c2a78369089a 0xcc0e181bd020a 0xa242b685a68067)) (q (w 0xce01986a680d7 0x23aa0e5c3cf04a9 0x22b40df425586fa 0x111618e847486d3) (w 0x16c20b8c54f02e1 0x1b4c477847589e2 0x155435a44c98db6 0x95604582548bd7))) (q (q (w 0xd21b4c03306d1 0xac426445f588c2 0xdac1cd44c98db6 0x174c47987fc8bf7) (w 0x9641608287045a 0x17d426481ef02e2 0x4441f180ab000e 0x32403a80890236)) (q (w 0x37c082815b018e 0x72a0b8c3690066 0x22c31441cb9202 0x56412a847b11d2) (w 0x240446d80c70186 0x23b41f2860084ab 0x183c31288e908f6 0x174e48083510c56)))) (q (q (q (w 0x23a42ffc45f0281 0x170c2dc86410bc2 0x1d60af80c900ea 0x72e0e585d30899) (w 0x164c14382590581 0x153c354856f114e 0x103c19988730992 0x23cc11645d387c6)) (q (w 0x96416082870ffa 0x153c354856f0b26 0xcb443981ef0992 0x5640e585d3089a) (w 0x240446d83e300ea 0x71c0de82550156 0x177c0a04075820a 0x11e447484610c76))) (q (q (w 0x1442fe815f08f6 0x5c446d890100ea 0x6f4082803301be 0xcc42d1403386d2) (w 0xb0203ac419089a 0x7bc46441718512 0x956015800e8397 0xce06f83f90065)) (q (w 0x9c2ca84d90269 0x37e13d88d50f9a 0xe02019c0330d41 0x23e203cc08f00f2) (w 0x13c42d94369830e 0x57446d85fe88f7 0x17a42f28115031a 0x1d2264c6050c0e)))))) (q (q (q (q (q (w 0xfdc30f84cf1182 0x17c4306863b07d2 0x90c26482930b7e 0x1852264c2c3058a) (w 0x117c46681410bce 0x6340ae890111b6 0x45616284c9022a 0x50608d805102c5)) (q (w 0x153c354856f0e79 0x36c06c80d30d4e 0x45416282c30516 0x34e01983f307f2) (w 0x1a2206cc54f0bd5 0x1f3434440db8396 0x36c05587fb0d4e 0xa6c37f885081b7))) (q (q (w 0xfe434480d901b6 0x129a069c0d30066 0xfcc06940db89e2 0xa1c2d340d381f6) (w 0x57409c80b0822b 0xb0c14388d90222 0x8b402483bc8163 0xb0c143800f03de)) (q (w 0x29405180c30156 0x112c20780b10112 0x1a22058c68906d6 0x1a6c0588259058a) (w 0xb12058c0d30066 0x155406c868b04da 0xce45680330162 0x2c618983170f0d)))) (q (q (q (w 0x14c2dd862d06a1 0xe040648363009a 0x112c19780b1012e 0xcc0698421089e) (w 0x136438a403381f6 0x1f1a069c54f04fe 0xc5c37144c989ce 0x192c27645d38626)) (q (w 0x193401986a08bbf 0x17962b385868067 0x5c2019c0330d39 0x70c2f8417184be) (w 0xa2c16145eb837a 0x13d40a684a28bfb 0x34c15488a68bff 0x23c40ee888a8c07))) (q (q (w 0xa6c168460f853e 0xa741684615845e 0xa4a312c22f0c43 0xcc35242938c0e) (w 0x181e29a85b28067 0x1c9a314c13902bd 0xd841bf462b80d6 0x18b614c888a86c3)) (q (w 0x7740e9829910ed 0x192e23084788c93 0x1b8e0f1810705a9 0x1d0a39ec4b90935) (w 0x21ec0a8474f8466 0x2f40d687890452 0x15240a9873d0e9e 0xbb239ec23303de))))) (q (q (q (q (w 0x1d3e1cb8399064e 0x16423c3c00b0146 0xcbc22547b78ae6 0xce39e80328f8f) (w 0x15243e0862f0269 0x13d4253473d8466 0x214626c85908ff7 0xe5a43bc17d0efa)) (q (w 0x112a452c36b0782 0x2f438548bf87e2 0x7740e9817c9183 0x18a631482289193) (w 0x168a44fc89f0429 0x7bc46048cb8aca 0x135c20686f0919b 0x8cc435873c91b7))) (q (q (w 0x215e156885691bf 0x1222019c0330d39 0x21ac46f8591032e 0x237e11985490ade) (w 0x20b2470c26b0589 0x11bc1bf48e3812e 0x239e06880f291cb 0xbb2474c3d70585)) (q (w 0x17bc22648eb8652 0xb8c309863e8bdf 0x63400c863f899a 0x11bc1b048ed8702) (w 0x1f1e3e3844e88df 0xcc6198832d0925 0x71416245ef8bde 0x23be0a18224838b)))) (q (q (q (w 0xe12478c4350769 0x1252479c2df0136 0x158c28f85b309ce 0xec4251451f8b0e) (w 0x16121d8c59b0942 0xd0c18048f784ce 0x23fe31d84cc91f3 0x1bc038801d00b5)) (q (w 0x16e07f87ec803b 0x86a037c0ab0455 0x103c2d340718a9e 0x2406268858e8437) (w 0x241e2b889058a96 0x1922414c8291099 0xd04180490989e2 0xa64169490b876e))) (q (q (w 0x11f409a490d9082 0x1834171447d8056 0x4b4240460d8b6a 0x874251490f89aa) (w 0x1194240421d8942 0x12dc23287b49223 0x21a60da88689227 0x2cc48ac0b9001d)) (q (w 0x24661b583b8922f 0x1f8241ac14f1069 0x5423f0c1ef10fa 0x1514411487d808a) (w 0x12dc232821c9047 0x24762a1855a9237 0x16c42d788690f5d 0x74c16848698552))))))) (q (q (q (q (q (q (w 0x24862048594923f 0xb1244cc10d1131 0xe02491c26b06d2 0xe0a1eac3cf07aa) (w 0xa41cb4925813a 0x24a62a38927872a 0x24ae04b80fb0185 0x30a40ac26d1029)) (q (w 0x24be07d892d812a 0x16c2498c41700b5 0xd6c22c493389f2 0x13dc21785b0926b) (w 0x1d7604f875c926f 0x1efa42ec54b10b9 0x11042d847bf8aa6 0x153443f493989ee))) (q (q (w 0x24ee13282c090ff 0xee61db83410771 0x1c4249ec3c1076d 0x9c437a47118786) (w 0xe5c19383988deb 0xe6625c8558872f 0xeda49fc4b70ab1 0xeea4a0c3b5008e)) (q (w 0x15624a1c0bb05f2 0xd5c22e49458786 0xec627883b0928f 0xef24a4c2090901) (w 0x14dc4a042f985f2 0x9b407c82c09297 0x253e0f0851c929b 0xb124a8c0530191)))) (q (q (q (w 0x13443db40fd81fa 0x116e218845a8f6f 0x1d424a9c1ab0a31 0x15d41f047518846) (w 0xcf42d84955884a 0x250400749578676 0x256e29b858e92b3 0x15341908325072a)) (q (w 0x25761b88940864b 0x156a3cbc3f10f2d 0x14524afc549047a 0x13ec28a4961867a) (w 0x13160a984c492c7 0x14624b2c0ff0581 0xdc41db495792ae 0x25a626a848292cf))) (q (q (w 0x24024b5c1e70459 0x13ba480c54b0ade 0x15341ca44ef834a 0x1024378496d8812) (w 0x25c60a4822892df 0x2472403c807044d 0xf8c2cb49738972 0x25de190851692eb)) (q (w 0x25e60f78553042d 0x8b24bdc4d50901 0x25c3a6497d8562 0x2606118821492ff) (w 0x260e118812b12f1 0x1c724c2c2670581 0x73c0b6471d839a 0xf143814987828a))))) (q (q (q (q (w 0x262601581328e07 0x14d424087b5032a 0x262e26887210b1e 0x124c24b81a5027d) (w 0x24405085c2834b 0x1f4e1f887d28123 0x26361b780a30b89 0x1d4620183710ea1)) (q (w 0x5f24c7c2a90ff9 0x164c2c781990492 0x9c00f81649323 0x193e3278202803f) (w 0xbd2478c37111e1 0x105c3f64993865a 0x265e1e2870e932b 0xb024ccc0f90185))) (q (q (w 0xa6c477499b850e 0x15540528826933b 0x202607f8808904f 0x11da424c14d1091) (w 0x2f41de499f898e 0x25d64ba837e9343 0x1c52389c7130751 0x4b43f149a389ae)) (q (w 0x269e27887fc934b 0xeda4d4c32905d5 0x105c2d149ab8a6e 0xfc437949ad8aca) (w 0x5160a287fa935f 0x1fe23fdc0f70191 0x217c37f47f981ea 0xbfa42fc90d1082)))) (q (q (q (w 0x7d4112490d8686 0x157e11c855e9363 0x1d2a4d9c3f10701 0xe34489474b84b2) (w 0x26de19d845c936b 0x1dc23ccc4170f31 0x26e603a832d0a42 0xec24ddc1050589)) (q (w 0xac17543b18972 0x135c1ab851c937b 0x27062a18714937f 0x1f82452c5471149) (w 0xdac49e47e18466 0x224e1188892927b 0x21ba439c4ad10e5 0x12b42fa49c3895a))) (q (q (w 0xc9619183248beb 0x261a3dbc54b0f6d 0x12ec0a249878976 0x18de2028636828b) (w 0x117a3a0c56f0e81 0x15543c3445f895a 0x218e11788628f0f 0x262a454c54f1151)) (q (w 0x153c43b498b8a8a 0x1fb607d87ec90ef 0x2c23c3c36f0f0d 0x12f44c540b1862a) (w 0x174e1fd85d29317 0x271625884b30d99 0x196e32d84ad0cb9 0xc1a32ec12511a9)))))) (q (q (q (q (q (w 0x1e0a4e3c3e507de 0x24c462478388c2 0x231642d86648127 0x8124e4c4ad0f05) (w 0x1340af49cb823e 0x8e42ad49cd827a 0x27462338540939f 0x1572194c3290b29)) (q (w 0xc9c4de49d38466 0xeaa4ebc48113ab 0x273a4ecc367015a 0xf2422b49cf8986) (w 0x17e62fc81c893b7 0x16524eec56f0a81 0xc3a4efc4d904fe 0x1de24f0c4030816))) (q (q (w 0xe9c056877985e2 0x18cc20f49e38dc2 0x1eec1bf441f8c02 0x604091463387f6) (w 0x26de4db84568f77 0x8aa4f2c42b0779 0x25b24f3c29d046a 0x27431e49e9877e)) (q (w 0x26060f7898093d7 0x1e1a0e2c1010389 0x168a3c3c0a30f7e 0xbd22b5c56b0836) (w 0x107439347bf8c3a 0x7a42cc49ed8836 0x14bc29d839a8b33 0x113418a844a8a77)))) (q (q (q (w 0x27be0a1817c862b 0x27c629c85730452 0x171e02a85b50b8d 0x48609085c10bb5) (w 0x4fa2edc545139d 0x273a2f1c5ed0bc6 0x2dc1db49f38a86 0xc9c19449f586e6)) (q (w 0x27de08c82048653 0x59a4fcc7290ff9 0x1d5a010c16d0042 0x1f1425347578a72) (w 0x1594101868693f7 0xa024fec5870a46 0xa4a4ffc17702f6 0x474100417582ea))) (q (q (w 0x280611887c08527 0x280e20a84110c45 0x1e420d0c1a109d9 0x13b611587d90286) (w 0x28161ff809f1009 0x209a503c2a90b65 0x4642de48278462 0xfe01f82fe9413)) (q (w 0xbd2505c4b50945 0x89a30cc6230c32 0x892506c22510fa 0x21f60f781cb10fa) (w 0x1efa507c10b01e1 0x17cc2ef47bf8b86 0x8b417787f28bbf 0x12044c4847e8be7))))) (q (q (q (q (w 0x284608282c28fe7 0x27a2509c3c305fd 0xdac49349e986d6 0x1e6250ac4090a9a) (w 0x7bc1124a1787c6 0x6240c684769433 0x7a40f5813a9437 0xa1c055822c943b)) (q (w 0x159c1f58582943f 0x288e158883e9443 0xc02037c28700dd 0x4441004a258092) (w 0x28a62b28584944f 0x1d52515c1190401 0xd741c04a2d813a 0x28c60218300945f))) (q (q (w 0x21f2099c0270265 0x2644e5487d845e 0x17d41d281a49397 0x23c0624a3388c2) (w 0xb7c23c4a35815a 0xbcc439411b8236 0x1074183413d827a 0x28e603c8006946f)) (q (w 0x28ee06480510b81 0x28f605680af0b85 0xbfa51fc2590b29 0x4144c24a41808e) (w 0x290e1fc87ee930b 0x152522c23505ad 0xa242f84a47838a 0xa745224a498516)))) (q (q (q (w 0x18ce1af8632948b 0x1462525c335060d 0x69c24a4a4d86b6 0x14a43ca4a4f8346) (w 0x2bc0624a518eba 0x9a45244a53809a 0x10cc46e4a55858a 0x296600d816294af)) (q (w 0x28f42e182f30755 0xb74222837e94b7 0x278c17885cc888b 0xe9c19a88ca8b9b) (w 0x40402a4a5d883a 0x16ec2e6862294bf 0x3e406445cd86be 0xd6c084845c94c3))) (q (q (w 0xe041f18a61107a 0xe741e4869f06be 0xe9a531c3790aae 0x1fa453149939326) (w 0x2996219893494c7 0x269a531ca630cc9 0xfac2f24a678562 0xcb41f286228bcb)) (q (w 0x11341d383150896 0x25c531462386be 0x132e265858494c7 0x25c1af83ed0701) (w 0x118408d84450b9a 0x1b8405780ad06be 0x29ae14e81ca94d3 0x29b63478a570d31))))))))) (q (q (q (q (q (q (q (q (w 0x1df42c94a6f94d6 0x153c2d4828d0336 0x29bc2d185630ada 0xf8c0558a6307e6) (w 0xcd42dc86050702 0x2bc1c182df0f7e 0xe9c53486e1015a 0x29ac34b4a6986be)) (q (w 0x298c5348a719036 0x29a604b86e10156 0x194e32989350d1d 0x1f3446a80270151) (w 0xf8c1bc8653004f 0x29cc41686a694e7 0x30c02980f5088e 0x173403980ad146a))) (q (q (w 0x103c531838107aa 0x111408d813d14d2 0x46e04b835f08c2 0x30c222ca3d138d) (w 0xd7c1c08447082a 0x170c02680c48b9b 0x1417a4a35947a 0x28f451a86170756)) (q (w 0x29ba30bc3070c02 0xccc20e83ab0156 0xc641ea86170b9a 0xd7c1c182df0702) (w 0xeac0558a7094df 0x29bc30b835f0666 0xe0c1ea831905be 0x57a30bc35f0702)))) (q (q (q (w 0x2bc02683ab0072 0x46c04b86168073 0x29aa08dca6314d2 0x9ec45446178156) (w 0x29a440d867094d3 0x11a41af838107c6 0x298c08d8663045e 0x2b4306411b812e)) (q (w 0x29ae18c80af14c7 0x29be53580f90841 0x1612538c1ef12f9 0x29bc34445698ad2) (w 0x1b841af83810706 0x221a537c11b012e 0x221e0af8139045e 0xe0c53580150036))) (q (q (w 0xd7c37080ab0702 0x29be08d8a6f012e 0x103c07c80f70ca5 0x108422380f507c6) (w 0xe0c529831914c6 0x29bc1af83810236 0x29c653886988ca7 0x5400d88870ca5)) (q (w 0x294c08d80ab14c6 0xd7c1c083830632 0xccc02887808ca7 0xc6432983ab018a) (w 0xd7c1c0838307aa 0x1a62329ca6f0236 0x1eec0b0488791ba 0x25c32947bb82be))))) (q (q (q (q (w 0x29be00a860c8ca7 0x1b8405680af14c2 0xe041c183190236 0x543c04a7386be) (w 0x29d61d580c50666 0x111c53bc0150191 0xd7c1c183810b9a 0x28f451b8672888f)) (q (w 0x324338801514ae 0x111c33580f9105a 0x46c53983d514ea 0xd7c1c083830632) (w 0xf5453a45cd8ca6 0xe041c183190dc2 0x198c30b882d86be 0x25c329811b0b9a))) (q (q (w 0x17362c082068237 0x185e2f58a550585 0x1a1433e8a570d0d 0x28de13282068ca7) (w 0x3541034a558232 0x81c0c684ce81ab 0x190433b89eb0232 0xe0c18c86e1147a)) (q (w 0x1b84535835f0702 0x206c1af83810706 0x35433b4a6b812e 0x29e614e822c94e7) (w 0xe041c1801b14e5 0xd7c535809b0842 0x298c53a4a6b8236 0xe0c18c83d514a6)))) (q (q (q (w 0x133a531c35f0702 0x7ac50d8a350c82 0x46423587dd040e 0xe0c18c867713d6) (w 0x206c531835f0702 0x7b2235ca6b0236 0x25c23541ed8b82 0x206e07c867488d7)) (q (w 0x1c324f5c11b0ced 0x60c53c824113da 0x81c0f381e90576 0x4e40ce89eb0fba) (w 0x6c055815f02c6 0xe041c180c50632 0x11ac04d80510842 0x155c08d835f14d6))) (q (q (w 0x16ec06086228237 0x2b405787e90136 0x474103419d8dc2 0xf4c525446b84c6) (w 0x170452485a70b52 0xb7c2358a3d07a7 0x2bc0568319013a 0x27ae08d86648c47)) (q (w 0xb540c9875f0459 0xc452f475f8a96 0x28f41d580c50186 0x3dc02a49ed8b96) (w 0xeac06280c30062 0x107418385cb147a 0xb7c1ea83810632 0x3de1af809d0706)))))) (q (q (q (q (q (w 0x5400d80d509c5 0x182414640d5947a 0x132a0d3c1a7060e 0x295c354428d84d6) (w 0x13c4219877687ab 0xf4e2e183d28997 0x12922e5c01514b1 0x4541134a35829e)) (q (w 0xa5c11341158ac6 0x4400b81629497 0x44c1318206802f 0x1d7c2a580d694b3) (w 0x15b412185a681af 0xe0c18c860c8487 0x1f34343456d8702 0x204443a475f8db6))) (q (q (w 0x2046268872104b2 0x125252fc8dd0d95 0x9bc103413b8276 0xc6c26641138226) (w 0x13c4505426f8b12 0x22ec33a4a0b88ca 0x14d423f4a638d0e 0x29ce46e868694d7)) (q (w 0x29d623284b508fd 0x22ba05cc0b90455 0x298c342457f8afe 0x24d60848934915f) (w 0xc1a08dc1530235 0xac41124a6394b6 0x1fde1af87f694f3 0x1c7253dc1e11489)))) (q (q (q (w 0xa9416b82d304e6 0x12fc093896884e7 0x29f6154888a92d3 0x29fe14e810b05a5) (w 0x1c72540c2750e39 0xa5616c82d3052a 0x9d4440871d112d 0xacc4994295852a)) (q (w 0x95a16cc77d0567 0x13b40be81f501ca 0x148c513848289db 0x69244bc587098e) (w 0x99c2c44035806a 0x170c01883aa834b 0x4140478a3d018e 0x148c1004a2786be))) (q (q (w 0x2a1611889ea9507 0x2a1e12d82630be1 0x120a544c19b0ef9 0x19fa545c4bf09a2) (w 0x98c3934a8d813a 0x289e04d8a26951f 0x1b1216cc2d90e01 0x89409c81490932)) (q (w 0x107c1588333066e 0x7bc3fb83cf07fa 0x1fac08d866b150a 0x30c055870a8e03) (w 0x1fae0f780f50e17 0x9cc34b80f90e15 0x7bc04b8a570fd6 0x1c0441089eb150a))))) (q (q (q (q (w 0x1c061e7841e84e7 0x1a12385ca27088d 0x1fdc20783f111ba 0x1c043fb47eb84e6) (w 0x1fac41086528e03 0x7640be427384e6 0x27422347eb839e 0x103c52f4a2784e6)) (q (w 0x289e4108a270d92 0x19c434b860b001d 0x1bec0858a6c8ce3 0x1dd252fc9db0886) (w 0x62c32780590382 0x173c2ea80cb01ba 0x1664103801b0b76 0x2b452f826501f2))) (q (q (w 0x107c19983ab015e 0xd7c1ce83790706 0xf3c1f1840f0aae 0x9cc04f8a270886) (w 0x9ce3fb83fd07fe 0x107e2a9812b1401 0xa9e15682a702f9 0x1cec4f8807b004d)) (q (w 0xde4343875f0cba 0x1a6411a86db07c6 0x42c5408a448ebf 0x111c3658a2794fe) (w 0x1a6411a875f013a 0x1b6c08d86730fee 0x271a223c2731042 0x107a385c4150e16)))) (q (q (q (w 0x1264368813f1512 0x16e436a85e11466 0x2bc056801512e2 0x32419983370156) (w 0x3e438083830186 0x7bc54283fd012e 0x1b6c08d867306be 0x9cc223870b1042)) (q (w 0x19c02c43fd8fee 0xa1c06e82bd0316 0x173c2ea822d0196 0x5436a85bb0292) (w 0x7a406482070926 0x3e413281e70a4e 0x2ac05780ad0eba 0x1c0419983370756))) (q (q (w 0x1a1c04e83830632 0xd7c223870b07fa 0x46c33987f7079e 0x1f7c386405984e6) (w 0x2a1411a867480cf 0x37602c819c8197 0xb440e681d709d9 0x1104187418b853e)) (q (w 0x13e428c419d8872 0xc8c13b877d0fd6 0x15bc26b858f0b22 0x7bc03341cd8a9e) (w 0xffc32940678156 0x32c3fb86e100ce 0x19e4f580dd00b2 0x16437080ab0e2d))))))) (q (q (q (q (q (q (w 0x118434041d78cee 0x158c278867f0a56 0x222c41f85b112d2 0x233c04d82db03da) (w 0xe9c01b838106fe 0x1b8421980ad06be 0x19f432982b107fe 0x37402c81d7150a)) (q (w 0xb62033c9eb00ce 0x6c2b641d78866 0x37606e869e83db 0x1c32139c2630525) (w 0x19a149c0ab0f4a 0x10cc52f43fd903a 0xe041f183fd073a 0x2742ab835f06f2))) (q (q (w 0x19a06ec06701ba 0x52435143fd813a 0x70415e8287045a 0x11ac2e485f100aa) (w 0x29bc2dc85c113c6 0x7a410380c90036 0x9941f680f903ce 0xe0c18c80ad0eba)) (q (w 0x27ac08d83fd0702 0xd7c1d380370156 0x16403380dd0dc2 0x13c40ec851480b3) (w 0x98c09040678976 0x16435440dd8036 0x7060f7897080b3 0xc5451e832d060d)))) (q (q (q (w 0x30404d844d1166 0x1dc420b86e1082e 0xd7c2db835f00b2 0xfb629e8224857b) (w 0x19c21fec7cd0df5 0x1c40f78a4b0166 0x1c610881250252 0x1bfc14d81431431)) (q (w 0x46c1fe80710537 0x279c12b89ee80e3 0x1ec03e89f1052e 0xde40f7865d004e) (w 0x1c443186fb04f6 0x27ac15e882100e3 0x1106059800e87fb 0x50c15689170455))) (q (q (w 0x153c44989810efa 0xb7416f8a62888f 0x704349846108f2 0x444054807300f6) (w 0x107c500889f0d22 0x107420d835f06f2 0x7a039c1ef00b2 0x8ac03d80a9039e)) (q (w 0x1cc3be8143055a 0x7e223854f06f2 0x1a5a039c1470171 0x20844f583fd003e) (w 0xb765138684803f 0x27ac00f867d0cea 0x27ac0658821057a 0x14ac2478462803f))))) (q (q (q (q (w 0x90c2b482450afe 0x69a121c5650b46 0xd7c1d385a3066a 0x168c19a861f0486) (w 0xfec1f58383074e 0xd7c2b286df0de6 0xaf403841a780b2 0x25c0d389eb0476)) (q (w 0x95c0be4071803e 0x8ac007814300fa 0x49415389f100e6 0x153c0f78a01113e) (w 0xa9c3a4407d888e 0x2ac03e827f0efa 0x25c0d386970dc2 0x7c4f580710196))) (q (q (w 0x25c0d382dc80e3 0x1c433e86750196 0x7e4f582bd003e 0x29da038c1810589) (w 0xc1c4f6807d81f2 0x25c37983830632 0x106c00f811b06be 0xa9a065c059083a)) (q (w 0x69e3be8a01024a 0x17241348a4714c1 0xe9c01b85b907a6 0x1bcc18c807d06be) (w 0x7c06586e1012e 0x2b44bf811b00b2 0x249200fc0cb0dc2 0xafa03ec01f06be)))) (q (q (q (w 0x1162065c5a50342 0x207400f41a186a6 0x3dc06a882c8487 0xc1c1be801f0236) (w 0x16420e841b0632 0xd7c00f879300fa 0x13442a58a6a81ab 0x81a07bc905097e)) (q (w 0x15b4064801b0572 0xd7c31180ad14de 0x1f9c01b831906fa 0x7c02c811b8eba) (w 0x354370835f074e 0x110c37d8a7a848b 0x9143448235144e 0x59a122c07d0486))) (q (q (w 0xe9a010c021026e 0x46e370835f0236 0x4de3a488810e69 0x1b243478235053a) (w 0x1f408d83f30156 0x90c122801f0dc2 0x7c3f8805901aa 0x2ac4be401f93d6)) (q (w 0x1f61f186f280b3 0x128a06ac1270fc5 0xd64187411b89ea 0x10c40d0424386aa) (w 0xaf627d8518848b 0xafe3be858d039e 0xb7626884bf0901 0x1202193c32705d5)))))) (q (q (q (q (q (w 0xa44d443559352 0x1c6a1acc4850902 0x7c610a821103e2 0xafa1e9c2f10759) (w 0x137c14b42bf86a6 0xf4e20e83d287fb 0x1332231c01b0ea9 0x264c224437b86f6)) (q (w 0x1266156822c891f 0xe0a26fc2f30ef1 0x6e102856d0036 0xc276c3ef0f01) (w 0xe00d83830702 0x292200dc00109d9 0x3743ee44ed8b82 0x111206ec09d0406))) (q (q (w 0xd7c1c1838105be 0x111617f84a885bf 0x15a62ca84d902f9 0x152c482853505b9) (w 0x15b608d817c85bb 0xa9c116853d03ea 0x16361ab830e8aff 0x7b410345a586a6)) (q (w 0x4c10341ed8eaa 0x173e11a8a268b6f 0x175626c829705a1 0x8d414a856f0315) (w 0x142e28586488317 0x15bc2d68347114d 0x228422988a88c47 0x40c4a8464984f6)))) (q (q (q (w 0x54403d82288207 0x194e43d81770152 0x215416b827503b5 0x20a2338c29d020e) (w 0xe741bc83c70216 0x15762a182370aba 0x1a16112879f1419 0x1942379c1b10455)) (q (w 0x1d2c31e46518226 0x157434446fb840e 0x1f603e898a8abb 0x1642380c4d90531) (w 0x9f419445d58baa 0x1204015898905d6 0x152c26884b508fe 0x1c0428a470b88ca))) (q (q (w 0x1c0648484f1134e 0x1872386c88105a9 0xd7c1c0848f0122 0x1994385864c8123) (w 0x18762a587d6891f 0x1cda38bc4ff0ff9 0x217413a88811192 0x15bc25589c509a2)) (q (w 0x12ac38086a88e37 0x1b5438d866c8e6b 0xf8c29a878c8cdb 0x152c268872110ba) (w 0xe0445b863c8e37 0x1d2e02987fa8e6f 0x8923afc3e313b5 0xa6438b4779852e))))) (q (q (q (q (w 0x1a9214cc88104fa 0x1d7c1c047178aba 0xb4432e82968ebf 0x1a8a32ec23b03c2) (w 0x7e42588153091e 0x19b2247c01f06f2 0x2243e6466d8e6a 0x45239ac48f0cee)) (q (w 0x2ac39d8539045e 0xd7c1c086e107c6 0x1cd4336848f0cee 0x123e00f84b102a6) (w 0xe741bc810b0ebd 0x1a7c39a840f06be 0x54c336848f082e 0x1882247c01f0962))) (q (q (w 0x19b60f08621846a 0x18363a68a770c19 0x1c5c247866d0cc9 0x50c010466d8aba) (w 0x231c07b4021846a 0x25c1af874d05b6 0x1c7400f84ab0042 0x9d413e88810cca)) (q (w 0x1c5c336848f04f6 0xf8c40840218aba 0x15760cd8650891f 0x27e2336c7b71191) (w 0x1c760c58717853e 0x15c439ac4f3061d 0x63c194885d0a2a 0x12043f9847f032a)))) (q (q (q (w 0x1a4c2a584d108ca 0x54c25984b10d22 0x84344475f8956 0x19e26c80668043) (w 0x15a23c6c4170fd9 0x164c29a85730bfe 0xd7c04e88c70ad3 0x12e435247938cee)) (q (w 0x13640c885148f3f 0x1f5e0ea882a8f9b 0x1e4c12c87a30ced 0x1e7c33b86a10232) (w 0x17ac52482c28f27 0x1e8e13287a68f3f 0x1452396c72d0042 0x1cb436747dd8352))) (q (q (w 0x1cda367c7930a86 0x135c187472d895e 0x1a8439686a28e6f 0x19dc367835f013a) (w 0x9643d386a08d9f 0x6c43ee46cf8d9e 0x1b3e36786768363 0x812282c505131d)) (q (w 0x63c28e472d83d6 0x11944eb89128f27 0x1f436747a7897a 0x120203ec677013a) (w 0x1202367c7f30f26 0x1a920c7c7f3031e 0x141203ec66500fa 0xa24274450589b2)))))))) (q (q (q (q (q (q (q (w 0x5f23c9c5a70b46 0x14d42b987dd8bfe 0x120419489bc8fc7 0x150c42e85350f6a) (w 0x24423f8c4bd09a2 0x1e5436147f7896a 0x20fe21884548f2b 0x113231ac2a70c69)) (q (w 0x4040644855869a 0x6c1c1489380a6 0xc3a001c0030702 0x1c7c100401b8872) (w 0x1c7e02680c68403 0xa0245bc3e31321 0x53424c48c78492 0x24960ca84869223))) (q (q (w 0xdda27fc4ff1091 0x1e2c12b808507ba 0x6dc222408583ea 0xcaa030c06300c2) (w 0x7bc4134025804a 0x6de1df8a1480c7 0x24fa0e0c2310381 0x12bc3c142578a8a)) (q (w 0xf760848a648657 0xf42222c43f0c05 0x8ec14d43d1830e 0xa5611a82948537) (w 0x452030c1af00c1 0xc453741158a72 0x1e0e1388a04895f 0xa4a223c231088d)))) (q (q (q (w 0x8cc4b942938b36 0x194c39e478b80fa 0x7bc119862f042a 0x1df43dc81ac8c5f) (w 0x150c1bc80f90c5e 0x8cc41180210466 0x1f64f9807d0f16 0x1a92317c5390459)) (q (w 0x29ac2cb407d80fa 0x2782329c3e305b6 0x4ac20f82dd057e 0x144c27a877c857f) (w 0x4c417583570652 0x12d423287f708fe 0x1f216ec4d10a9e 0x1df40f8407d812e))) (q (q (w 0xca6326866483e3 0xd7c3a686530701 0x144e03e801f0956 0x194e03e8329003d) (w 0x16a404e82b90f91 0xcb419a844d0b46 0x1cf61af84170ee2 0x2441f783e50c31)) (q (w 0x1cf41af83a9006e 0xde1af84170ee2 0x246268854b12e9 0xa1f2c32105d5) (w 0x15ac2d18523013a 0x105c3b8873d091a 0x242001c01f06be 0xb6c4d2877d0fc6))))) (q (q (q (q (w 0x17fc268854b08fe 0x6c408d409188ca 0x1fdc0ca87f28237 0x12ac462819588ca) (w 0x23120d8c4d10a96 0x194c38d81b10122 0x1f400f84ab06be 0x299c2bd86868123)) (q (w 0xaa20d8ca670d96 0x1ffa033c9a700ce 0x15fc37580ab05de 0x123600f84ab0292) (w 0x6c60d884cb0d51 0x132e36884ad0da9 0xc3c10384d7147d 0xe041f1879508e2))) (q (q (w 0x188c00f809d0e9a 0xd7c46e84390562 0x12b4340456b80fa 0x15ac26546198cfe) (w 0x1f400f81b10c32 0x188e38c86c48ad7 0x6c42b58a570995 0x16a20d8c07d003e)) (q (w 0x14f4273822d050e 0xbbc05584a5094e 0x15ae20b87710752 0x15a426c852f0919) (w 0xf8c10382590b2a 0xd7c3a6838108e2 0x1f4048801f0956 0x11c63508677013a)))) (q (q (q (w 0x186425680370d89 0x840d8801f08e2 0xc361403780fa 0x11c430c80370d9a) (w 0x1f401081b1003e 0xde25686a28007 0x123603e801f08e2 0xae44ed840f0fcd)) (q (w 0x183406e81ed01ea 0xc641f180af015a 0x2a343a68381105a 0xd7c1bc839d091a) (w 0x186404881530aae 0x840d8801f08e2 0x1472001c00300fa 0x37616281bb0ec2))) (q (q (w 0xb6c10381111515 0xd7c289838304b2 0x274268854b0122 0x1aa2001c6770006) (w 0xf6c18741b180ce 0x180c0e6898f068e 0x119c26589dd01a6 0x34e2a781ef0362)) (q (w 0x7a0d8c54f03e1 0xc048807d01a6 0x12ac1af856a81a7 0x2440a4807d003e) (w 0xb7a0e6c0d30d3e 0x1dc422684af065a 0x112c05683ef0192 0xd7c082874d0186)))))) (q (q (q (q (q (w 0x7c3118021082e 0x734069809700fa 0x2a403d81ac839b 0x107c4c1877d0052) (w 0x7340958a8b0462 0xa6001809106f2 0x51444e88b70701 0x153c1af87ff05de)) (q (w 0x89414381c10156 0xc118814903de 0x5140d840a98122 0x1ffc05482ef0112) (w 0xc11881c10156 0x5f2054c0d30122 0x34e2a7877d1172 0x8ac1ad81b30039))) (q (q (w 0x3d408080ab0cb6 0x5b402580c9018a 0x34c0a181cf137e 0xf8c4ef82310956) (w 0xd7c05480970702 0x2440018029003e 0x1a8200ec07d0042 0xfc4fd4021806e)) (q (w 0x1f60bd84f5130e 0xc01482bf0039 0x14bc2c940038122 0x2954350401d8a6a) (w 0x1bea014c6770cca 0x296452440918232 0x1343968a110b82 0x2b406140a980a2)))) (q (q (q (w 0x51605780c28203 0x11ac103811f0c9d 0x73652482c08367 0x13444c589b5078d) (w 0x1c0c3d341ed8732 0x12dc268898b03da 0xa40018723073a 0x13440ca87208053)) (q (w 0xa435241ed896a 0x1014206830e8053 0x1c8c400868883e3 0xa601484b90006) (w 0x19f415fc237132d 0x221a16fc6790cea 0x146a18cc40f082e 0xa4352435b89ea))) (q (q (w 0xb540e881928053 0x11c653386b683a3 0x103439a87770d51 0x112c2078471080a) (w 0x123600183e30f32 0x170420b806b0f3d 0x81a238c00308e2 0x4520adc2c502b6)) (q (w 0x15bc3548115882e 0x15340ad82590b26 0x2ac056848d08e2 0x3240618a5900a2) (w 0x2372238c67714a6 0x112c339848d881e 0x1cfc37844af8f32 0x163a265c54d0ade))))) (q (q (q (q (w 0x19cc08a85930332 0x18d425783e30996 0x199c2a680c30156 0xc15a824108e2) (w 0x112a08ac0290aae 0x22ec35443198632 0xc64225840f082e 0xa744d386a88633)) (q (w 0x744415888088e3 0x153414e81e3020e 0x11341a5869b0caa 0x3240258471082e) (w 0xf8c34480030206 0x45633281150632 0x45218cc55d1101 0xcd43df411581f6))) (q (q (w 0xa5c0a6896a866b 0x96413e88810406 0x12be0de85fc88e3 0x56c52b8a870d6e) (w 0x144e356868b0b82 0x1024347826502b5 0x8a426c87c28abb 0x164c2ca85370a72)) (q (w 0x1a240ad8259003a 0x144289854d0aba 0x2b405582410006 0x144e2ab80c9015e) (w 0x1ce22aec4d91241 0x9640cc82c10eae 0x19ac31a84090aba 0xc28986670cc6)))) (q (q (q (w 0x4542ab82410156 0x144e06186770052 0x131c2aec4b30c79 0x183607c868a8bfb) (w 0x102404881ed0d21 0x153407c868f0ebe 0x144c00181150c1a 0xa6289881b0052)) (q (w 0x1bb41d583330f7d 0x198a0f6c52903d6 0xa6289802901f2 0x17e218805f01e1) (w 0x18ba218c0030d35 0xb542c98193029a 0x45608a869e8327 0x2ac14e84710325))) (q (q (w 0x7420c9c4090a9a 0x1a820e8c4090a9a 0x248441e81d107fa 0x814101811904b2) (w 0x64c062805103da 0x199433b8a530916 0xa421881150216 0x4564cd822c8053)) (q (w 0x59a0c9c1ab02f9 0xb2414b8591032e 0x8d44b8822b0a72 0x2a3a0cbc2950292) (w 0x1b9410180750516 0xc54294852106ca 0x1d620b856b00d6 0x19f43438a170ad1))))))) (q (q (q (q (q (q (w 0x266450f82c08357 0x74610181e701f2 0x5240d581ed84ca 0xf8c3f741ab80ce) (w 0x1a642b484170593 0x6ae03381ab0d1e 0x15fa0e8c14903a1 0x11341a587590f72)) (q (w 0x19f43438105082e 0x746033814903a2 0x1a3c34c876f0ad5 0x6ac12c81d10cea) (w 0x7b2033c14900ce 0x1ba42f941ab8292 0x168c14384e7094e 0x105c2b585210dca))) (q (q (w 0x19e033802883a3 0x1d406180590d6d 0x1c94356868b020a 0xc03385330a9a) (w 0x129a02cc0290292 0xbbc0b484590a1a 0x1bb41d5804b081e 0x19da033c529018a)) (q (w 0x13243e640758356 0x19a0d5c57f045a 0x6ac05580c301ea 0x81c0f385230222) (w 0x5242b482590406 0x1a2c204844314da 0xa403a86750006 0x7b4345405980b2)))) (q (q (q (w 0xc02c854d0e4a 0xc3a02cc0290292 0x2a1c0d9406785f6 0xa2c15c81b280eb) (w 0x97413485f08357 0xa425d805883db 0x11c4299819680b3 0x8d406180ab12e2)) (q (w 0x62a0cbc29501ea 0x744343418b8532 0x173c0a481970cfa 0xa402c84bb0316) (w 0x16600a84788053 0x139c14383ed0951 0xeb438986e505de 0x1c4103418b8752))) (q (q (w 0x143c374407184c6 0xb9418741978eae 0xa604a802883a3 0xeb4389804d0669) (w 0xa433b4299818e 0xae6057871e8053 0xb04172c2890bd5 0x213c1d342fb858a)) (q (w 0x6ca19ac6e50b52 0x22444d43ed84ca 0xff62a680910c8e 0x1fda176c2ed12d9) (w 0x1ca42d844318a96 0xc3c0f884390dfa 0xa9449c88db0a9a 0x1326202830e88e3))))) (q (q (q (q (w 0x15bc46d819d0b5d 0x134425a81948a1b 0x144e29283a6832b 0x3ec11a87b90e91) (w 0x9f44408297012a 0x1942290c1e10c42 0x2540618095015e 0xa7437186608ad7)) (q (w 0x15aa2bfc0950206 0x964440819b01f6 0x78411d82d08b23 0x8ec09282128be7) (w 0x17cc2ea82970a72 0x175613d81e10476 0x17ce318866d0269 0x21dc18782ab1271))) (q (q (w 0x189444f85f28557 0x175411788d503de 0x64428c45d584f6 0x183619d85f389b2) (w 0x6e45389390035 0x236c2b7854d1322 0xac4286461991f6 0x137626e830e8a1b)) (q (w 0x8dc338883d0191 0x1886332809501f6 0x742311c38d0f69 0x3de48280f70ae2) (w 0x13cc1c6890703a1 0xe64268891b1226 0xe3424146318a9a 0x12f442e85590412)))) (q (q (q (w 0x15bc2a6890109a2 0x190a1c6c8df1046 0x14dc263839b05b6 0x149c4cf858e8c6b) (w 0x15341fe8a2b0a6e 0x164a1fec1190812 0xff412c89210c6a 0x10242a680910112)) (q (w 0x18d632683fd8d42 0x11744db86370b19 0x2042166c409059a 0x11762a6839b0112) (w 0x6841a3c3470a31 0x4cc1cd463d86a6 0x42c31e4133890e 0x121c1678244890f))) (q (q (w 0x220446482bc859f 0x18343bb427584ea 0x218215ec4f7131e 0x24043544487884a) (w 0x8bc44f81348c1b 0x190e13d81ef11aa 0x1aa4328c40903ad 0x196e0f880f68ca7)) (q (w 0x3543f5896302f9 0x12fc26885350ae6 0x18dc39b86ee81ab 0x255412587048cc3) (w 0x153437e836d084a 0x236c18784090996 0x231c2d8424b8d52 0x1bf427b84cb085e)))))) (q (q (q (q (q (w 0x132e35484090a9a 0x102426581d70d51 0x153449382ec83af 0x200c1f042ed8812) (w 0x10242a6857106da 0x35606a80f687c3 0x3c4077808101a1 0x3be118886a8103)) (q (w 0x24207bc07b014d 0x3e43d644cb812a 0x262c29a89488cc7 0x134448288230e42) (w 0x14dc1764671897a 0xb34490859309ae 0x25b2166c4090a9a 0x24842c988eb0a6e))) (q (q (w 0x25ba33fc20b014a 0x20fc18746cd8a0a 0x18dc20484d70a1e 0x64428185188dd7) (w 0xbb41408309064a 0x163c29b857313fe 0x153436686eb1242 0xe642ac82b50812)) (q (w 0x20fa140c54d078a 0xbb6204866106a6 0x1566204854d0cfd 0x74426e895b12d9) (w 0xeb226ec4090a9a 0x8d447e4661881e 0x116e1a9845a8cff 0x1c2a366c9df01a5)))) (q (q (q (w 0xd4c13a42dd85ba 0xc3c15e87148dd7 0x17ac01c85c0857b 0x14a40f481eb0032) (w 0x4645158647040e 0x101415540398966 0x6760ce82d90566 0x7a634c85910afd)) (q (w 0x11342f7810311ad 0x105c07d80951162 0xc6c256846103d2 0x19944e4811908be) (w 0x7e401486a28557 0x1a84286869f0556 0xace13985e28557 0xe43ba42d98a52))) (q (q (w 0xaac33280ff04ca 0x1a1a01cc6a10d3e 0xaae2a686990baa 0x153433b85d50d11) (w 0xfdc22740398072 0x22c430f861687ef 0x3fc18a844d1372 0x1aa42bfc41700d6)) (q (w 0x1a7c01c850d0cca 0x16460f682c48073 0xc1c46b804f0b85 0x2540648101028a) (w 0x105c22683151162 0xaac2388674828b 0x236c2b7819c8557 0x40e04a8102833b))))) (q (q (q (q (w 0x117a0aac1551385 0xb140d983d103fa 0x71613481c483fb 0xf464dc88d70e4e) (w 0x11c616281bd0ad5 0x22c41e8456b84ca 0x105c035844d062a 0x24c0808a3a87a3)) (q (w 0x16462f585908bab 0x409e80af0531 0x1ac2c885d5000a 0x16840aa8818800b) (w 0x118416282c10512 0xe940ab887282ab 0x131c06180c908be 0x9640f685950126))) (q (q (w 0x106c20e813d02aa 0x153415e4005800a 0x7a4206840509a2 0x5f209ec2ab0c1a) (w 0x19b446a8615025a 0x1a640aac27b0f6e 0x20209ec13d033a 0xcfc19d844d01ea)) (q (w 0x74434482750696 0x15cc29b84d108ba 0x169c14387210ae2 0x4f420b89050ac6) (w 0x55e13d86768103 0xb2404086890e42 0x1fba040c13d082e 0x204332413d882e)))) (q (q (q (w 0x6ec28c40818072 0x41422682c50696 0x1aa420b85a309ce 0x24142b184d11202) (w 0xe6a0cec72104b2 0x7a62a68875041e 0x7c407f899b1271 0x964238420f8ce6)) (q (w 0x67412c820f01fe 0x19cc07f856a841f 0x13442a6820f0e2a 0x83e0ce83e30f32) (w 0xb040dd828712ad 0x1a1c18784f7058a 0x1df213ac25909a2 0x1d8428c429989f6))) (q (q (w 0xc3c14c82c50376 0x10141f184d104ea 0x6741078259081a 0x83c38a86a8841f) (w 0x1e64268854d01fe 0xe4040819d07c6 0x7540be40398d3e 0x6760a782248103)) (q (w 0x28420eac4430071 0x83e1e8828b11a6 0x138a13ac0511155 0x26e4226429980a2) (w 0xb1215ec4170557 0x112a134c2690386 0x372164c41107d2 0x240442e83e304b2)))))))))) (q (q (q (q (w 0x240a06ec4d10ade 0xc541d6832d07d2 0xfda19dc44d0896 0x15419d8a03069e) (w 0x22c2dd85b90b92 0x148434c40118022 0xe7c249405583aa 0x2642e3408b8a4a)) (q (w 0xea406180c706ce 0x186219dc3ad05e6 0x240a19fc44b07c6 0xea406183650132) (w 0xaac0a2434f862a 0xaae33b833f00aa 0x9644b282870035 0x6e2a688db0dfa))) (q (q (w 0xeb41a68031069d 0xcee226833b018e 0x32446b804f09bd 0xbc617880950592) (w 0xaac22583e30035 0xeb401880108037 0x162008c0c70186 0xbc202cc4e3023e)) (q (w 0x7540a9833b015a 0x1bdc1d3844d062a 0x47c1078686823f 0x51208fc2ab0036) (w 0x1a0400d86d5057a 0xd200dc029023e 0xe9451e80130c72 0xd62f380c30192)))) (q (q (w 0xd404c808d14b5 0x22bc2468054806b 0x6c20b840f0afa 0x1a400985f880ab) (w 0x1c40cf81eb015e 0x81c10180c30192 0x1dd4132809512ca 0x22c277849680d3)) (q (w 0x191401a8525073e 0xfda01ac601060e 0x7540a9803500d2 0x6c2088415082e) (w 0x105c2078a7300aa 0x358036 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,16979255381),(2,2821343737200963115422359203462118060281110560),(3,387322213545590788),(8,3579091736496066265110),(11,468400752277233669),(13,626462041819669753525483266080),(14,139103456428220),(15,66527433515093),(16,126459139006569),(18,13221855373),(19,1139527266910773394),(20,139103724535895),(25,1026920227353051177),(26,5131977046586734652410904781185056),(27,126451958227045),(28,9335061424722827747415),(31,117661570228361),(44,3837377684773577949189),(45,53332622876737),(47,8301967182756507205777),(48,1040455773099253903),(49,117110136447109),(50,113260906021007),(51,1040451374381850759),(53,69825297129531),(55,101166210342935),(56,292763115857379348),(57,104465954054279),(58,122105234316143551899140102),(59,118210252128422),(60,50583239319571),(62,574474001590633498625774551209),(64,102266461061265),(66,619043772456578838027178574011),(67,75868175800576053846638739),(69,4058752127208572772435),(72,76472675126447617643716628),(73,27179261958),(84,2576106199678383647419493163106313),(88,468429892288651341),(90,14429642884),(92,104465954029703),(101,906210496653136089734894305340),(105,1139531664151920812),(106,9335183030712350187689),(107,626466878999012048245716418710),(108,134702322122836),(109,1148545463832068262),(110,77078356097894921062064160),(111,9335079442971306139816),(113,4612122900578739322892),(119,1148557005885448361),(123,98966181159044),(126,35738154827793),(128,47830903455763),(129,53329871052817),(137,29140078370836),(138,6567788570246478528544),(141,1062977070912258223),(144,30224768984008543076139012),(153,332154806985943009991273135773549839351976),(155,9334921800491069677718),(157,2231322579063310783879495375011844),(158,69825498677335),(160,468429889805295621),(170,139103590424757),(171,139101174472756),(173,19647258416739891621822473),(184,572025876515348512),(185,1004420927289540672),(186,567488191557648428),(197,69822255232231323395088406),(199,604186074354943536044875063464),(201,105015844151468),(202,76473561142190686250369192),(203,76473339781256855275593894),(206,1040435979876712583),(208,1013431976714690720),(210,563009333223759925),(211,9335151484621620101289),(213,314467297753792344709077827590),(214,101167217893526),(216,9334881263145949929620),(217,30527775292244086690578438),(219,1139534415213011077),(223,968379481457655872),(224,127005741097110),(226,4362444817),(229,106115624247446),(230,14905541204448148553760),(232,1031444175731146949),(234,9335011860384760733783),(235,9335065928325072945278),(237,106115355779217),(244,5132034006641536016460541922353333),(246,222105711386670),(248,139103053717710),(254,11327987024612126935276132092973844360765928374278),(256,787363113913812902760973451300),(264,846777897163456660),(269,122604070322238),(270,9187550532977523703905),(289,123709689569425),(290,123709823770784),(293,1139534415078735998),(297,1099002567986733211),(298,108312969494662),(299,136904701681880),(308,35737148137504),(311,110016861721360227189096492),(313,454899300049502253),(314,2751725573),(320,76473745596118427051130945),(322,138551150149807),(326,563017030409134125),(327,174830805057599),(328,1098984424568430756),(329,1148519071995133975),(330,139101174309024),(331,12953575596),(332,29139809861637),(333,106115557138601),(336,495453140528439366),(339,1564844),(340,17114325164),(345,2048684319705305776743618332385286),(348,47831507533831),(350,572010484829118496),(351,1139547610023633089),(356,53332421566496),(358,76472970819351584565633209),(359,8707876633667238895805),(364,2048728887662524715710651734220806),(366,76473081517835373067641000),(367,76473745379874717779361844),(370,14905541204448349921321),(374,1139534415280119956),(380,8191322758109539254407),(381,14905541204448148529184),(387,224306412503116),(394,53332622811168),(396,626455997522338329936298934278),(402,1139529467276435661),(403,121510263562372),(404,125355600846953),(405,463926291520200745),(408,468430992672694351),(410,69823804758733514997424190),(419,1062972121566273712),(420,131401304367238),(426,604184865318429938479120285828),(428,73753035317191154599231637),(429,1044962121103048879),(432,50583642480708),(436,68725651152941),(445,4021840609816753848364),(451,8560320698775009263749),(454,9408979025201089388712),(459,9002984002601856114836),(460,136905574113496),(471,6509740040),(472,140204444541154),(476,972895731106570390),(489,572013783364001814),(490,16980385918),(491,468430992873758767),(494,140202833838225),(495,16711622708),(496,76472860125377992693645492),(498,116562259910788),(502,3726535066005253816326),(510,76472970819349927982178345),(527,125906699329705),(528,46731995906053),(536,1139540463600836772),(544,10134536324),(546,140204712845493),(547,139100369002644),(557,123709555335328),(559,544994935452770340),(561,3136216737647807332357),(565,454899300049461268),(566,30528771529027799841030148),(567,4021863141561068118101),(570,140203236507838),(573,1148555359436914878),(574,1049447026616762533),(577,1062977070777794724),(579,1148555359436939483),(580,136901815607460),(583,9335083933370082041876),(588,97868280283286),(589,16712007861),(590,572010485164728352),(599,571992889958408224),(610,1117020816129425449),(612,1139532216055480524),(613,9335043350396437700649),(622,76473007712840831697854670),(626,9298230997419579539660),(628,38387490413869084560539692),(630,38385793133245025526792196),(639,1148545463832322223),(642,140204713025769),(645,140203370487985),(646,17114833109),(649,54432134520902),(655,5172564151737207253092909745405990),(669,1022438075987951764),(684,626466576952128180761130344597),(686,4464598510126361813012),(687,1121530463204868265),(692,9335151507164964290748),(694,8560329705972452130982),(700,9003029041896664555698),(701,53332153114677),(703,572010484829003817),(710,123709689569486),(714,139104060407996),(716,46733271195701),(722,15101280465),(730,213856219611140),(731,270245116042616837),(732,216055242866692),(733,218254266122244),(734,414377898519330836),(735,213858904293420),(736,222652312633348),(737,224851335888900),(738,7748447747163028619411),(741,468412297619251205),(742,4612176961917619044372),(743,139103321989289),(744,387331009974255620),(745,68725181653069),(747,3219749),(748,3252517),(749,16711983273),(750,3350821),(751,4095636594410358423596),(753,2140029502325107515398),(754,68725584339004),(756,216057927548972),(757,1819489987478298665),(758,217707194990636),(760,222105241501740),(761,1139541561568633005),(762,544992186538844167),(765,9003002018100078477460),(766,8744301682022133604372),(767,127558852821167),(769,140204712902837),(771,1148548762098712766),(772,3350847),(773,12953395335),(775,140202632290485),(776,3252549),(777,3318085),(781,3318087),(782,1139538264443338916),(783,222657145061452),(784,9335174003718395535413),(785,616565474747797338796618096853),(786,106115490029744),(787,3318097),(788,55617155418760304098836488),(789,314465183056012789434441646124),(790,140202632290476),(791,138001461330070),(792,9335174024613211054177),(793,563017029469773901),(794,76472970819349929123029033),(795,139102919524565),(798,8707876633667238756512),(799,4021840609817492029444),(801,76473561128660095622021288),(804,626466576952132673365574328488),(805,468430992873914404),(806,125352446599209),(807,18135842856281024290144260),(808,1148557008301629621),(809,1139534415078531198),(813,1139536614101991593),(814,1139516821214765225),(816,122601385541654),(817,4362510344),(822,1139536612759666865),(824,9335174031760036692136),(831,1148524020469465257),(834,69520355926840925075423400),(870,139102986346670),(871,604186074354943536046754136232),(878,104465954152598),(879,69827377741886),(880,51682885672982),(881,106115624304785),(882,69825297276990),(883,563003286044123168),(884,1071984270166614182),(885,9335115474518043795645),(886,51682885394454),(889,1076464776895651990),(890,8389042226),(892,14631198875),(895,106115557138606),(896,1148557008771539137),(897,136904768757973),(899,140204511576257),(900,140200081932438),(902,9334921800490532847776),(903,139104932790456),(904,1121520016703504534),(906,1148557009576886460),(907,140204712665277),(910,140204712665257),(912,139103590645948),(913,139104663568468),(914,139104663273524),(915,3320765255823988736044),(917,134154915610744),(918,29139474219027),(919,16712114228),(920,9002970478057333629075),(921,959366236432547972),(922,131407143452876),(925,1139548159443738805),(928,9408969986663807099028),(929,136903627808952),(930,140203706310846),(931,139102986543292),(932,855785096015585430),(933,2751627281),(935,73752887684684622807072900),(936,1139534415481462938),(937,9335065933273479381197),(938,382843355748802580),(941,572008835561537558),(942,46733606690866),(945,117110136283270),(946,97317584117820),(947,69827377725500),(948,572025878327337013),(949,68723033915428),(950,68725651243059),(951,45633759518740),(953,201766424133708),(955,140204713033950),(956,869295895099048102),(957,2140029502323630850052),(958,139100905971886),(959,69827377856604),(960,3689754181594427990020),(961,8389304373),(962,604184865318429912086009036892),(963,7969952807730374058131),(964,1098979476296089748),(966,69825498636373),(967,3837377660034230853670),(968,12013912236),(969,314473646016437503046470606892),(971,563003285440045109),(973,9003056068993060806852),(974,8781695134059420057773),(976,130857454665901),(977,454910295971110953),(978,106115221569686),(980,562985691106377760),(981,1121523865598214328),(983,140204578291884),(984,16712007732),(985,9003029041897000100018),(986,9187541525778134745284),(988,10133700628),(989,722988418703555085364703068164),(990,855785095948501142),(992,1098981675520925860),(994,1040433780048076967),(995,53332488609824),(997,563009333223923732),(999,1013431975908450337),(1000,68725651431484),(1001,563003285440069692),(1002,972895731106103391),(1003,936844940499099784),(1004,1148519071996018838),(1005,9002839869819446468756),(1006,1044962122311090348),(1007,140200686035094),(1008,136901949825159),(1009,1139548710005170348),(1010,139104932921560),(1011,69825297104947),(1012,53332153114644),(1013,12483698857),(1014,6510329941),(1016,1139547610292060348),(1017,604186074354943536044875022504),(1018,140204511707358),(1020,122606351818844),(1021,1342316552),(1022,140204713033918),(1026,563000534983155732),(1027,7010591492808464834580),(1028,68725987065921),(1029,1126034062429560979),(1030,1040437078246555688),(1031,1013431976379195542),(1033,8389140528),(1034,69827377668161),(1035,68727664713781),(1036,2109620692289712716710386317246500),(1038,68725315903541),(1039,130857454641328),(1040,8389320789),(1041,16711983288),(1042,1121530462735098040),(1044,139101174431904),(1047,1121530462735081656),(1048,136904298897592),(1049,136905574113464),(1050,1121523316177813639),(1051,1121520016703291573),(1052,1013430327178879174),(1053,1148555359034204353),(1054,9664012297),(1056,869295895300382880),(1057,73752887558569537844977832),(1058,109413756452999),(1059,136904701575352),(1060,1071984270167023791),(1061,106115557138609),(1062,106115490054304),(1064,1139548161054310573),(1065,869295895099072672),(1066,436900846203306001),(1067,127005942497455),(1068,1148524020201046182),(1069,126451958226985),(1070,139105000005820),(1071,1148524020201070752),(1072,140204511650014),(1073,12953493664),(1074,1135012671898640556),(1075,8449437547608159715461),(1076,1148539963119648940),(1077,1148557005885472949),(1078,9335183005970720981142),(1079,495453140528439334),(1080,9003029036947452944562),(1084,1013416031379914924),(1085,14228299911),(1086,8486371573100229017768),(1087,9335065929974743187604),(1088,139101174472878),(1089,140203706007731),(1090,1071984270167023814),(1092,69827377872958),(1093,140202632265900),(1094,1135033556780195901),(1095,16911966269),(1096,9261364533069014925476),(1097,35736879530001),(1098,1013431976714764495),(1099,574473396463276071850569334837),(1100,1139534413736378513),(1103,9002857885867424759941),(1104,76472970675218802156044448),(1105,3136320334185749331972),(1106,1121517267924459668),(1107,140204712902846),(1108,76472970796818191319736488),(1110,14429986997),(1112,69825498669088),(1113,572010485097603104),(1114,140204712845502),(1118,140204712845505),(1119,563003286044188704),(1120,140202162454706),(1121,14967038156),(1122,126455112474729),(1124,12953534641),(1125,69827377872990),(1126,140202162454709),(1127,68725651284027),(1128,8389361723),(1129,69825296998447),(1130,139101174407332),(1131,405368501919383568),(1132,1098981675319459988),(1133,140204712829133),(1134,17114833118),(1136,562985690770808864),(1137,8389304402),(1138,4021863141561068068946),(1139,67103426624814250410000526),(1140,31435871794158843363450912),(1141,130307430326404),(1142,269901155104287026273338302525),(1143,855785096216961193),(1144,1148538315999994054),(1145,55531511914501),(1146,1148545463832150192),(1147,563017030878896181),(1148,131407076188294),(1151,1747456585514975276),(1152,140204712960220),(1154,139105000005852),(1156,140203236270257),(1157,69521204589670402033369222),(1158,131406002446470),(1159,9003056068993060610221),(1160,127005539819670),(1161,1121526065091354820),(1162,10134634628),(1163,1237124),(1164,972895731307823254),(1166,139104932921528),(1167,869299194305118383),(1168,1139540463198052540),(1169,563000535318634528),(1170,73753182891143743202107565),(1172,9187469459386929922181),(1173,6510256150),(1174,3557031958),(1175,6509994006),(1176,572010484829167681),(1177,140202632265903),(1178,123709958094993),(1179,140202833731774),(1180,17114456254),(1181,35738289086496),(1182,1121518367436087446),(1184,999917878962176135),(1185,999917878962151559),(1186,1121530463204942039),(1187,1013430876934611104),(1189,1130525566757953671),(1190,8389140542),(1191,1062977069368484009),(1193,1071986467646464175),(1196,8191327264458146988164),(1198,999919528296767623),(1199,136904768495797),(1200,1062977069435707568),(1202,53330676531260),(1203,999919528296767638),(1204,125907236135081),(1211,8781713156154913759408),(1212,1031425481885646996),(1213,9003056068993060544676),(1214,140199679279254),(1216,1098981675319500948),(1218,563003284097843253),(1222,959366236768223379),(1223,140204713033900),(1224,9335178535359059845294),(1226,572010484829167648),(1227,1139547610023633080),(1228,4362256404),(1229,105007723020320),(1230,869295895099072681),(1232,122060220809414),(1233,1148557009576632508),(1234,9335097462319832539309),(1235,140204712976574),(1237,1130525566757953686),(1238,572025879535558743),(1239,563003285574426644),(1240,104466155503782),(1241,563003285440184340),(1245,53330676514864),(1248,1148557009912430780),(1249,544996034964398118),(1253,55528894382085),(1254,468430988847120391),(1255,16712106153),(1256,9224471041622993944754),(1257,136905573990581),(1258,121510263562405),(1260,5839044627),(1261,74961702850860256048349344),(1262,9408979022453182972082),(1263,139102986346669),(1264,139103322218702),(1266,9408852905719624155286),(1267,106114214838422),(1268,1139534415213011140),(1273,16980582569),(1274,122060287959187),(1275,454892702778335252),(1278,9371756706103030153236),(1279,105565801316527),(1281,1783478785128718412),(1283,1148555359906676908),(1284,3726656680787848798228),(1285,140203236565158),(1286,8486358059002610696360),(1287,8302034738402198470798),(1288,53330676531248),(1289,9187491977934352736390),(1293,468429893160902701),(1294,31131795439656287464644612),(1296,68726725238869),(1297,17114808545),(1298,126457663250599),(1300,69827377856572),(1301,454896551270432809),(1302,46733808074805),(1303,116004651442196),(1304,126457663250575),(1306,1044962122311188615),(1307,35737684967444),(1308,3394588265861299093508),(1312,117661570228375),(1313,8389402718),(1316,1819524072808636460),(1317,869295895099048086),(1318,1071986468787191953),(1319,468430992672546863),(1320,53332018733109),(1321,47831507435527),(1322,454899300049428500),(1323,17114833121),(1326,572025877991931983),(1332,76472970796820940098805928),(1336,7084364967106554347584),(1338,1099008066954502340),(1340,140200082030758),(1341,12953395360),(1342,17114579116),(1345,67623992074276),(1347,1819489987679658030)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753084,get4 s2753084 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753084 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x105c01a88dd0da9 0x6e014801b081e 0x164c1c5846713b9 0x7bc0778215083e) (w 0xd62b7854d0462 0x1a2402ac27b0cb9 0x1df2034c1d50036 0x9644b282870e92)) (q (w 0x21b42c9411f8462 0x8c408f87c1024a 0x441f180ab0a9a 0x7540a980690896) (w 0x182c39940118036 0xd434c8063088e 0x4943dc87d8806b 0x3bc4c087c10112))) (q (q (w 0x1ca034c23103de 0x28c092800f054e 0x245c08f89810f82 0x105c01a823100c6) (w 0x6c0ea854d0022 0x245c0e040358916 0x105c03486d501df 0x7542a680630022)) (q (w 0x4607d80350036 0x6e34984ad0d21 0xc3a01ac0210021 0x145431b8325067a) (w 0x1a2426881e1129e 0xd425585570796 0x440ea8443073a 0x1b340e7835a80d3)))) (q (q (q (w 0xa403180ee823f 0x372034c1d500d2 0x139c10040dd81fe 0x292430485170302) (w 0x187c1a581bb11a6 0xc5416282c1060e 0x99416482bd089a 0x374354841701fe)) (q (w 0x1a400884ab0cee 0x59a034c03509a2 0x9dc3be87eb0286 0x1a4118812b083e) (w 0x4425581d5006a 0x70201ac0290023 0x8c41e58787122a 0x155c1ce803500c6))) (q (q (w 0x460ea80110886 0x81c0f580af0241 0x25410180c300e2 0x16dc064403584ca) (w 0x99404a803500d3 0x3761fe8664806b 0x9f416781d10265 0xb1404982e481df)) (q (w 0x48607c80c90582 0x51604981010b81 0xb0416282890bd6 0x18d433b41c181f2) (w 0x3ba0e7c0390cca 0x14d439084d10a9a 0x102448285710a6e 0x3be01c81cf0d12))))) (q (q (q (q (w 0x277c2a686430d11 0x73e01c80ef0812 0x73c390827b0d11 0x3be01c840901de) (w 0xe446280dd0ced 0xb140e3865481bb 0x74412280f50212 0x24142b8872104b2)) (q (w 0x249409941d58812 0x14d429b866503aa 0x3742688721120a 0x3bc01c84090a9a) (w 0x3e40cd800481bb 0x194c35186a10d9a 0x37407784090cca 0x1462002c8c50072))) (q (q (w 0xa9c31784fb0352 0xd4c4ef89170d9a 0x15c40f482e903a2 0x134439089050a6e) (w 0xe420480dd000a 0xe604981ec800b 0x1206ec0110d3d 0x3be34480dd0b9e)) (q (w 0x14ac2f081eb0b71 0x4fe527859f027e 0x66e008850d0d95 0x168c17985230565) (w 0xa2c144886f0542 0xe9c2fa82d883ab 0x11aa0f4c491075a 0xbcc09f85e30132)))) (q (q (q (w 0x168443782a10116 0x22e145828908c2 0x3c3a480a30361 0x8c40318073122e) (w 0xbcc04a83ec827f 0x22c0ea81e9092e 0xa24145813f0cfa 0x442308153050e)) (q (w 0x17d4056877a8363 0x1f9c3ad84eb04e6 0x24ea035c5a900d6 0x272c035420181f2) (w 0x6c4100406b8fce 0x4fc15681a68363 0x6c433e413f8a9a 0x44361819b027e))) (q (q (w 0xad40eb824a8337 0x69e00280ef0336 0x1bb41b3827309d9 0xc6c0fe41b18752) (w 0x474060847908be 0x14ac5248a8700ea 0x6c405683a30b82 0x16740f4849705e6)) (q (w 0xa2c144846103aa 0x16404c81aa80eb 0x118404580750002 0x14ac1d080c28003) (w 0x20642b181fb03fe 0xf5c12c825b0b26 0x16623082c30582 0x11641ab83e1061d)))))) (q (q (q (q (q (w 0x106c02c80f50342 0x1534035840f083a 0x40fc8409056a 0x11043a440018afa) (w 0x8c403180d300e6 0x102433b89df054e 0x66c0d381530002 0x84350800501de)) (q (w 0xd607c80348003 0x16620480d51209 0x7844a789610cb5 0x4434784bf09a2) (w 0x11a40a9803480c7 0x4fc33e406380c6 0x402c801100c6 0x2bc0d94001800a))) (q (q (w 0x254132892d0516 0x1a8a002c0f90402 0x4601480018002 0x16609080af018d) (w 0xd0428d876508b1 0x23ac00482ff06a6 0x129c2c7853b04b2 0xe743f185ff0ad2)) (q (w 0x53427a84090a9a 0xab407581b880c7 0x6e2035c14d1222 0xb04143822d01ce) (w 0x3e402c407381ea 0x1cc035845880b3 0x164c287851104b2 0x1ae0a684f50b1e)))) (q (q (q (w 0x18416281bb0371 0x9640a680f9055a 0x14dc1cd847d11b2 0x13d4031806b0a6a) (w 0x277c2a6839d0d9a 0x10240e781ef0002 0x215a030c01101ba 0x3a031c1ef0416)) (q (w 0x15c426b84a900ce 0x18c2c98595003a 0x29436684f5029a 0x42a680610146) (w 0x18606e80110812 0x5a2031c17b0d99 0x129c03e803f0412 0x47c3f584f506a6))) (q (q (w 0x18c3e284bb0d9a 0x74251403f93be 0x1f14366803f09ea 0xe7425d89df00c6) (w 0x4406e84090002 0x134408d401d80c2 0x1c843be8465096a 0x102400e80010022)) (q (w 0x1884344400181ba 0x19dc00086a50d3e 0x170454381cc8023 0x2a439681bd0386) (w 0x4643318051012a 0xae434f86a9020a 0x199434f81050a1a 0x4633b80110d42))))) (q (q (q (q (w 0x265c16682810d11 0x4400086a5078a 0x1e241c786cc8023 0x235a00ec54d035a) (w 0x22c4226831507a6 0x7405583af00a6 0x1aa420b823313a6 0x3ec332854d071a)) (q (w 0x4434f80010d4a 0x4352401d8d46 0x265c2ac82ec807f 0x74008803f078a) (w 0x760fc80288023 0x17fc250879d02f9 0x16b429a85750aee 0xfe14f84f11212))) (q (q (w 0x2702030c0a510cd 0x18e24d886b0a0a 0x221202fc0bd00bd 0x2f4407406789e6) (w 0x1ce18083bc80d7 0xf3203ac54913a5 0x1f61dd83bd06d6 0xe02045c2370f49)) (q (w 0xcbc28940a98ede 0x130c2af40c18662 0xecc42282fe81a7 0x128c252822909e6) (w 0x2134425887881ab 0x18dc35940dd9082 0x1d44072896681cf 0x115c07380030d7e)))) (q (q (q (w 0x143c3f240e78806 0x15c420185430b1e 0x39e201845501ce 0xc075c0010d35) (w 0x3944b3869c81df 0x100c22b80e701de 0x3943a8869c81cb 0x1a32072c0e701de)) (q (w 0x276a073c68b0002 0x155c4ed40ef81ea 0x46e34e80010806 0x14132815b0069) (w 0x1adc08d810b0d16 0x25407780c914ae 0x100c34e80010cf2 0xa9c47740058aae))) (q (q (w 0x199c01ac23103de 0x164c3be827f00a6 0x15c4201857d01b2 0x3be00081090cae) (w 0xd435b80590ccd 0x9fc12c80ef14ae 0x3642c980010efa 0x276c2b884030afa)) (q (w 0x1cec07385570002 0x1a742b88403000a 0x141df869a800b 0xb4064400581ca) (w 0x6bc5078240806b 0xab411682270286 0x3be024822c80b3 0x17602e81db0e19))))))) (q (q (q (q (q (q (w 0x1941a481970459 0xef4021830100ba 0x33c14e80bd01e2 0x11643a88371061a) (w 0x10e08584230806 0xc6202ec4250e0d 0x109c4ed406584b2 0x12067c40306f2)) (q (w 0x1afc0678005884e 0x42c4148043046e 0x1acc48280108087 0xc0858829046e) (w 0x15c4201873b0052 0x19ba067c1530086 0xa54333411b852a 0x46c11b870f078a))) (q (q (w 0x10c001810b019e 0x160218003000a 0x6ec0a08a1d0f1d 0x1ac414e825905aa) (w 0xa410382050226 0x12cc0fc8119012a 0x2282021c0010cce 0x1a0a067c295045e)) (q (w 0x46e33c82df0002 0x10c35982371051 0xa408d80110d5e 0x4615a8443019e) (w 0x13443754043852a 0x241402189e110ba 0xa5c16940438086 0x2354117827b025a)))) (q (q (q (w 0xb2c31e81d08237 0x22042c588530266 0x14b414a800504fa 0x102408d85390a6a) (w 0x1a6c20487210a6e 0x42c14a80110086 0x9e4fa80268023 0x192420484510d56)) (q (w 0x8bc0aa80cf14d2 0x12cc0af40438022 0x1abc33c80530232 0x33e32b86670d66) (w 0x33c4f488eb1241 0x292c114827d0272 0x2c0218825016e 0x12cc265411b83ee))) (q (q (w 0x102415f811d8d7e 0x19ec35586690d76 0x226402180110236 0x8a409c80ce8237) (w 0x150c2a686ab016e 0x10c00881f70236 0x12cc31440cf9132 0x199c08c865700a6)) (q (w 0x1c9435580bd0d5e 0x44299854d0e46 0x214414b411b9132 0x8a41158539058e) (w 0x2f40af81391052 0x14c08c86b30966 0x199c3578679104a 0x10c00886ab0cae))))) (q (q (q (q (w 0x21fa08dc11b1132 0xdac1df81b7014e 0x19a408e86ba823f 0xafc08f811d8cf6) (w 0x44067811b0812 0xefc16640cf8086 0x1a6c11b8409023a 0x10e0088043019e)) (q (w 0x2562067c2371049 0x6dc26e842913ea 0x1434e836b077e 0x173c00880430d36) (w 0x10e1a185188023 0x4408dc0030d39 0x33e2a180ce823b 0x197c00880970e95))) (q (q (w 0x116208fc11d019e 0x14121810d085a 0x17a090c11d023e 0x43409089e1053a) (w 0x173c337811d023e 0x9a02fc11d019e 0x441bc822f0c92 0x19da013c11d0b9e)) (q (w 0x199435080971412 0x173c0088429004e 0x102c18783e3023a 0x24433b4027800a) (w 0xca401380df012e 0x1a842e7805f0022 0x1992013c5cf0cca 0x3d4048c0c9107a)))) (q (q (q (w 0x16444040df821a 0x2f407680d70df2 0x14216810b053a 0x9c0aa811d019e) (w 0x9c0aa8676800b 0x3142e8816080b3 0x78c41e40c58376 0x80c12c82d5018a)) (q (w 0x45c1c0852906c6 0xf8c332829d0b7a 0xc2e78005012e 0x2312002c0590022) (w 0x37c002405985ba 0xde4013809700b2 0x16008805f0b9e 0xc0a008c42301c9))) (q (q (w 0xbdc25040278766 0x70c470405989fa 0x248c46785ec80bf 0x33e21588a6818b) (w 0x30c064802d08d9 0x86c1db40d791e6 0xa0a06fc5370ac6 0x5445140cd819a)) (q (w 0x3241c28381005a 0xc424b40e58186 0xc62fa80c7005e 0x2322076c01f0d19) (w 0x283416b810d83ea 0x2541388206823b 0x4860858a7a823f 0x1ab2099c0951331)))))) (q (q (q (q (q (w 0x10c209fc0030002 0x10ac3bb414189a2 0x56e00c8a1c82ab 0xe020afc56f10b9) (w 0x14c4388417b86c6 0x14dc27b8072832f 0xc020cdc5af0b62 0x1f441c041a18672)) (q (w 0x6ae2008456834f 0x17020d8c0bd12f9 0x2502047c08f0136 0x11442c409b8846) (w 0x6de0f7822f0fbe 0x23a20dcc08d0b71 0x19a0e6c461149e 0x8dc411406785ee))) (q (q (w 0x7563c88a4a839f 0x75e2038401061d 0x251a0edc40f1485 0x61c16241e9880e) (w 0x3e4161418d831a 0x112c197835083f7 0x210c46441fd889e 0x3f613680fc83ff)) (q (w 0xe0c1c082db091d 0x81621b81d08403 0x82e1f885d3089d 0x29a107c1b502f9) (w 0x66410740a78012 0x83e124851d0a36 0xb4210dc7450439 0x2f4045410d821a)))) (q (q (q (w 0x4f61fc813c8117 0x74e0e988810cd9 0xc02121c4d314e9 0x1e02122c8f112ba) (w 0xe0418980198032 0x10ec3bb424b86fe 0x12d4033427389ee 0x7dc05b822880cf)) (q (w 0x9f60f18a4c84ef 0x239a053c00d014d 0x7dc180830d068a 0x182c3d2814903ea) (w 0xb0a0fbc9e7053a 0x8d40fb41838306 0x26440da877683ef 0x1534140c56f0b5e))) (q (q (w 0xf5c018877a8507 0x2640dc429588c2 0x30619680c08373 0x64612481910325) (w 0x295200ac01505c1 0xdd42bc4193812a 0x85411085c48543 0x6d411642ab83de)) (q (w 0x12920dac14d1092 0xdcc0068465121a 0x92410f8214855b 0xd54242424983de) (w 0x119404286dd0412 0xdbc29b800b0aa6 0x128a005c08306e6 0x1fc0058249055a))))) (q (q (q (q (w 0xbfa005c55308ca 0x128c1168343016e 0x1504128800d094a 0x154c23281ef0016) (w 0x1b74106835880ff 0x1fc15580a300f6 0x1504129824d04a2 0x154c0f784650016)) (q (w 0x534487817c8017 0x1fe005855308ca 0x8a40be820d12f5 0x154c0f7807b036a) (w 0x1ee232807f0016 0x4b424081990431 0x1ec2b680838aa6 0x7bc232800b00fe))) (q (q (w 0x4c41ac88668017 0xddc438407b8aa6 0x1354186821902fa 0x4c424082ff06b2) (w 0x11fa03fc5530012 0x13443f18593064e 0x129402381b50efa 0x26942a981ef029e)) (q (w 0x216005800f08ca 0x8bc0ce807b001d 0x2c0f78465053a 0x6764d6869e8333) (w 0x1064135820b0e4d 0xa2414585870826 0x41444483f1117e 0x674355868d0d72)))) (q (q (q (w 0x67635481990aca 0x212428082ff0949 0xd6410c877d029a 0x119404280090262) (w 0x1b22042c55303de 0x1ad436086971262 0x6640ce80850db6 0x53c03f800e810b)) (q (w 0x119425184a11092 0x13c403fc00b03de 0x4b41ac80828333 0x20e2a981ef08ca) (w 0xbac23f850708a9 0xddc1ed83d90616 0xf2404282510a82 0x21140238233045a))) (q (q (w 0x7bc232814f094a 0x1fc273800b0aa6 0x6640be800b001e 0xf6422a419d8106) (w 0x141c2a0830f07b6 0x2141e4824d09e6 0xd6411982e70432 0x4c403d84850902)) (q (w 0x11940be8199033a 0x1fc273855303de 0x2904252407b8106 0x1ec0a68501036a) (w 0x1ee03f81ef08ca 0xc3a03fc553121d 0x15041b681d10f36 0xbfc023822d04a2)))))))) (q (q (q (q (q (q (q (w 0x5f42a981ef093e 0x1ec23285ff00fe 0x4c4007407f89e6 0x3a0ccc14f010b) (w 0x53c0cc819d870e 0x2c03f84a50333 0x67203fc07b08ca 0x128a0cec00f0262)) (q (w 0x1ec00584650332 0x2c0ce407b80fe 0xbf451a407f88ca 0x3c17387348333) (w 0x6740428484833b 0x534041817d0f66 0x154c0f784a50942 0x1ec0cc807f0016))) (q (q (w 0x1ecc3ee408588ca 0x4c424282e7061e 0x154c0f78083001e 0x11940cc807f0016) (w 0x12d403d808505ee 0x4b413f82188017 0xc35f407b8aa6 0x71c07e407f8d66)) (q (w 0x67c18b87268107 0x233c16282c10b12 0x2543fd40859246 0x29d44ea814081fb) (w 0xc743b9413189a2 0x15943b385850196 0xcdc2b28587079e 0x2672065c8890dbe)))) (q (q (q (w 0x150c1cc4141846a 0x9e0238026829b 0x1cc20ccc23d106d 0x10b4035419d8aaa) (w 0x1762ba805c80d7 0x65204dc3710135 0x151433841958a96 0x8260c8820e836b)) (q (w 0xa52018c4ad0061 0x225c0d2420f895a 0x69613382db06fa 0xe02029c05301f9) (w 0xd8200cc37f0032 0xfac2f28a2111da 0x121a124c35f060a 0x131c514424d8aea))) (q (q (w 0xaa44d8425184b2 0x2884237824884a7 0x1dfa124c01f07d6 0x128a00cc01911ca) (w 0xa5629a87af0352 0x13c412685a50f41 0x87c2d742ab8956 0x15d4212816902de)) (q (w 0xd5c175830f0046 0x25a4093851d06a6 0x231401081d909aa 0x29f2011c4ab0556) (w 0x7c01181278866 0x2c33b402386f2 0x18cc1ff801882d3 0x1a9c52e82490aca))))) (q (q (q (q (w 0x7c354835f0006 0x5dc43240198046 0x1b0c19586c48047 0x926261895e843f) (w 0xaae2b383cf0b0d 0xab635d80030d5d 0x1ca159c18108ed 0x1de2039c00d016e)) (q (w 0x208435342bf845e 0x435842c78006 0x10a444a42cb8006 0x6ae21381aa859b) (w 0x86a06ac14901a9 0x10e42d7421b89e2 0x7bc11442cf8aea 0x2060ef808085a7))) (q (q (w 0x77e1de849f0b65 0x145a042c085089d 0xd1451842d789a6 0x153c0e981fe85b3) (w 0x22a20e9c1e104f6 0x1bfc33b41ff8e42 0x1094217830e85b7 0xffc04b81a685bb)) (q (w 0xb7e1f986b4834f 0xb8633b800b0d21 0x1992172c7410ced 0xe7412488230066) (w 0xbb611e869f078e 0x1a9a178c8630ced 0x150c34d82f38f06 0xa7408e42f78a8e)))) (q (q (q (w 0x273c4148833050a 0x4760fc8237109a 0x4720c7c509031d 0x1eaa08ec2f105ee) (w 0x273c299810b0116 0x1952142c23f0986 0x42c083869f0206 0x40e08e82850cca)) (q (w 0x12741f1824903fd 0x1a9a124c23d04f6 0x105c07a82491486 0xf1a124c3c50d3e) (w 0xe7403a82490216 0x18b407481ca8493 0x142c15282d104f2 0x8f412486a912be))) (q (q (w 0x47608e81030cee 0x1cac0cc874305d9 0x8f42a485570d3a 0x40e0818677023a) (w 0x35a08ec31b0c7d 0xfe43b640d78f8e 0x21520ccc6f504e2 0x23fa0e5c3071406)) (q (w 0x28a408c85b5063a 0x47c52989fd0226 0x44e33b809504e2 0x29f211ec22f0ced) (w 0x43434242498856 0xa1604e85bc821b 0x19dc37a81eb0225 0x8aa089c11f022e)))))) (q (q (q (q (q (w 0x19da01ec03d0076 0x20f407e41178c1e 0x94413e40fd8caa 0x232c27380fd0dc6) (w 0x19dc20784330d52 0x42c332886308b2 0x143538121053a 0xc3a07ec40706ae)) (q (w 0x199208fc05d126e 0x47c35481210226 0x1a7400286a7053a 0x3f408588630cee) (w 0x1417940fd80d6 0x22b433b41138d36 0x6434e8113023f 0x7da089c0fd0d36))) (q (q (w 0x1f5c4404121817a 0x48404881070dc6 0x268404a80c90096 0x246456867706d6) (w 0xf3404e8a2f076d 0x22b433b80910d36 0x105c1a5869d017a 0x3ec225844f081e)) (q (w 0x1a6a048c69f053a 0x131c38a854d050a 0x1a8433b811908be 0x434332885d045e) (w 0x1c5c38e856f0d46 0xa7404886a9134e 0x16542fe86a08123 0x199403286650e42)))) (q (q (q (w 0x19411a813680cb 0x30c06480ab005a 0x7fa032c29d01f6 0x156117805504f6) (w 0x15433b809500c9 0x15634f809107c6 0x154032c1990d4d 0x246089869f0206)) (q (w 0x217c30780e90fbd 0x105c34e40e9845e 0x3a435488ad1486 0x15435380910cee) (w 0x15608981030d3e 0x1af2048c1190509 0x4fc35c40e98596 0x35e1f980d6820f))) (q (q (w 0x52029c0530cb1 0x5622f864b0636 0x18c42a281310369 0x48612d8598821b) (w 0x17042578a8705f5 0xe24043880a826f 0x2cc175830f0722 0x147401582550642)) (q (w 0x176c0c784f30902 0x12dc232821d0016 0xa84187402b8a8a 0xc3c3d983c6810f) (w 0x5f4043800f05d2 0x151401584d509a6 0x87427985ff0886 0x452015c4b708ca))))) (q (q (q (q (w 0xac0a78835008e 0x2c33b810504ce 0x1aa42b288f68057 0xec40158913098e) (w 0xae005867708ca 0x135424081110ed5 0xac0f381f502fa 0x151425b84650bfe)) (q (w 0x95c353800b0cee 0xac4f9810c8057 0x27cc0ca87f08057 0x1ecc18740878016) (w 0x1fcc0be84d303ea 0x1ed41f286ce8167 0x1e1405984d5025e 0x2c2a28257078e))) (q (q (w 0x1a5c2b284b70bfe 0x11941d88699010e 0x26b434640b3839e 0x13cc22180b2821b) (w 0xfc423284b7043a 0x73c34580870d2e 0x139c1e0810c8167 0x18c434b84b7043a)) (q (w 0x95c23283b10d32 0x73c01585db0166 0x2ce1e180108057 0x284a086c52311ed) (w 0x188c04341158686 0x1194268814d036a 0xf1434f4087896e 0x1a6c3c18676827f)))) (q (q (q (w 0x4fc04386a70016 0x176c01585450732 0xae08682028017 0x1b0a019c0330ced) (w 0x1a3a043c00b0326 0x352043c0870206 0x273c423852f0a66 0x21c33580d58472)) (q (w 0x21e25c87b10972 0x284c184835309c9 0x205c34d410d822a 0x126c33b85650e06) (w 0xa434e41158972 0x24744a28233027f 0x12e408a86a70a86 0x43406d86a8822b))) (q (q (w 0x2514110869d0052 0x2400588330732 0xa625c849b022a 0xa429783b10d51) (w 0xa60438917022a 0x1c0c34d82c70d39 0x2512086c0870972 0x21c014810d032e)) (q (w 0x12e406a40298972 0x1adc4d686aa810f 0x2744d7868c81ab 0x110c3d5410d8f2e) (w 0x43208ac4b90052 0x1a9c08a80d5046e 0x150c2a3849b0cee 0x14bc10e84e70762))))))) (q (q (q (q (q (q (w 0x1a2206ac4b90052 0xfc4354808b0ed2 0x126c33b80290d36 0xec42a385330972) (w 0x150c35380d50a5e 0x1a843d1869a8117 0x2c1e086890cca 0x21c25c849b0cee)) (q (w 0x22c41982370732 0x21e09f86a68017 0x21a06ac2b10435 0x2e25c849b0016) (w 0xf0434487970d35 0x8dc1cc80290d3a 0x19dc005808b1066 0x352043c4b90936))) (q (q (w 0x21a045c0290972 0x1aa4014800b027a 0x1e5c019400b8116 0x21e136868c8053) (w 0x1a22045c0fb01ad 0x111433b40d58206 0x43613084e881af 0x6ac0f4845b061d)) (q (w 0x4fe0e88394822b 0x53609682790425 0x1d4a0a7c89f0ced 0x254c2d6418f86ae) (w 0x99c402419389f2 0xc3421a8244832b 0x6ae0f98676832f 0x22420dac3e70895)))) (q (q (q (w 0xac416741cf8a5a 0x3e404a807083a3 0x23dc0c08a8283cf 0x606131818d058a) (w 0x19da092c1250ced 0x85c33b418d8426 0x7ce10a867683d3 0x19da0fac2790ced)) (q (w 0x84433b41f78432 0x28e051867683ff 0x19da052c0a50ced 0x153c33b4203841a) (w 0x8462aa8676841b 0x19da109c5530ced 0x4a433b42158476 0x85e11886768253))) (q (q (w 0x19da0f7c1ef0ced 0x4b433b412b8256 0x8660fc8240825b 0x19da10dc27f0ced) (w 0x122433b421d8f82 0x8be3c486768443 0x19da118c7db0ced 0x6b433b42338efa)) (q (w 0x36606c8676835b 0x19da11bc8d50ced 0xa4433b423b8c06 0x91631286768483) (w 0x19da128c7e10ced 0x263433b4255919a 0x96e4bc867684af 0x19da130c9df0ced))))) (q (q (q (q (w 0x21f433b42638ec6 0x9ee0fc89fe84f3 0x19da13ec86d0ced 0xa6c33b427f94e2) (w 0xa6e20f86768523 0x19da150c6510ced 0x18c33b40dd81ba 0x1d603a867680c7)) (q (w 0x19da07bc1f901ed 0x6dc33b419d833a 0x1ee03d8676836f 0x19da053c1f9014d) (w 0xafc33b406180c2 0xafe169867683f3 0x19da0e9c1d30ced 0x2c358414d829a))) (q (q (w 0x118c10342cb8d66 0x1e0c17840a18142 0x1aac00286a70216 0x125207ec0fd000b) (w 0x154409f42d38a4a 0x40209fc3bf06d6 0x17b415c85bb0126 0x12bc13a82891492)) (q (w 0xbae07f896504d2 0xaca176c3150c55 0x10d42d54187830e 0xc35342b38aea) (w 0xbce0b480328007 0x170c3208271099d 0x58c3c785cb005e 0xc6c1038a1b03d6)))) (q (q (q (w 0x4644fb852708f2 0xbe334855d0966 0x58a0f5c1e10cfd 0x6943e94163809a) (w 0x6561f8819504ce 0x1b020d2c15f0d75 0xbde0af82718332 0xbdc138c88104e1)) (q (w 0x3240ac802e85ef 0xbdc35d886f012a 0x12c413882d501ea 0x139c27886bd04f2) (w 0x9e2017c669053e 0xbca07ac29f0332 0x1ff436080f50332 0xbe334829f005e))) (q (q (w 0x24240f1805304f1 0x19a435c829f005e 0x24cc0ed86b8805f 0x1b0414f80fd005e) (w 0xbc0bb84f9131e 0x502017c68d01fa 0xa4413884f91106 0xa7c35c802f03d6)) (q (w 0x1afa017c68d01fa 0xbe346802f0206 0x3ba029c10b01b9 0xaa42d64047808e) (w 0xae133802a81bb 0xa12031c3df00c5 0xc02077c09d0b9a 0x26e1e188390136)))))) (q (q (q (q (q (w 0x80207ac1830581 0x3f604f875d0a52 0x26e005830d0135 0x2a2085c4eb1111) (w 0x392054c09f04ca 0xe12072c3850626 0x102c3a341418b02 0x4de14c813682b3)) (q (w 0x52e05f814b0931 0x1f2a0c1c29b0cc9 0xfe416f419987e2 0x78e4f9866483b7) (w 0x199203cc3e300f1 0x784332416f82de 0x4ae095866483c3 0x7a0f5c3f30d35))) (q (q (w 0x130c33242018962 0x5ae0b5866484e3 0x193a13cc3370bbd 0xb416081e7033e) (w 0x99406480c3058a 0xf7c417402d812a 0x73c2cb41e78422 0x6d615581b4850b)) (q (w 0x19942a383c101a5 0xa4625e87b081a7 0x53214cc43d1285 0x150c140414d8426) (w 0xa6e151891e8503 0x7e2098c54b0261 0xdcc03941f983de 0xc6230803080e7)))) (q (q (q (w 0x19920ecc1d90cc9 0x13043324125824a 0xb5625f86648547 0x199216fc4bb0cc9) (w 0x8fc33242398472 0x8d611a8664847f 0x199210ac2150cc9 0x85c33241298252)) (q (w 0x50e0a18664842f 0x19920a4c1490cc9 0x59c3324147828e 0x5960b2866482cf) (w 0x5420b6c16d0cc9 0x54c09a415182a6 0x7960a981e4826b 0x86202bc15300ad))) (q (q (w 0x25c045415382a6 0x11cc0a08a2c8117 0x72a077c09d01de 0x17dc06281c907ea) (w 0x2340dc85bb0b86 0x99c0da81b30132 0x2364c2819f020a 0x113c19782ab0109)) (q (w 0x2161fc844b04da 0xb204cc21103ed 0x3e404a826500d2 0x23c0bd85c0805b) (w 0x31610a82d080d3 0x1aaa0a0c3c30599 0x44c34441b3885a 0xa1c29e83348227))))) (q (q (q (q (w 0x62c055822b0452 0x242c48c418b8292 0xe5c0538300836b 0x29c3a741b98612) (w 0x12f42a3836b0012 0xdac0da40098fca 0x72e095825a836b 0x5b60a482df02d9)) (q (w 0xea20fbc4b30f1d 0x247210ac3ab0666 0x6440b3421984e2 0xa2c085425b844a) (w 0x10e19c80428217 0x542145c3470779 0x77412981d5008a 0xb4414d81e11192))) (q (q (w 0x50c0fc41d5853e 0x41a0fac1f505b6 0x64a0fcc6c901ae 0x268c2c782330646) (w 0x64e106856f09ae 0x28ac4e1815b14a9 0x99436286c3043e 0x3f420286ac82b7)) (q (w 0x29f40bf815b1202 0x10d4159886109ce 0x1b0a0adc56f020e 0x27c51b811901fa) (w 0x56c18788db0d5a 0x1a3c0fc810704e6 0x13e4159409f8d92 0x9cc0c98233061e)))) (q (q (q (w 0x41e11a81d481fb 0x201a03ec30100f9 0x25649780950156 0x1462021c0430515) (w 0x46628185f303ca 0xb5426a81d90a39 0xb54095848282b7 0x23d43d0829483ab)) (q (w 0xb9c0e741e589e2 0xc3a097c4e1025e 0x78447a881f06a6 0x73e278824d05be) (w 0x7e61ab84db0a31 0x3c05f804713c9 0x136c28e84c5025e 0x1cc29b85390492))) (q (q (w 0xc3c1ab842b1076 0x17602e829f126e 0x3141208125052d 0x872039c1e103ea) (w 0x4a40f440c5824a 0xd0c023807c825f 0xedc3fa83bb0a7e 0xafa03ec43f0562)) (q (w 0x2fe10b8147017e 0x83410b821b0189 0x87e00f869c818b 0x1aaa076c0ed0d15) (w 0x23e41da421f843e 0x16bc2d885371296 0x65c0c9830e8483 0x26ac03e419384e6))))))))) (q (q (q (q (q (q (q (q (w 0x87c2ab80bd087e 0x1f600f8557079a 0x222a10fc21704a9 0x56c104805b081e) (w 0x57c139830f0646 0x65c01084ab1202 0x65435380030d3a 0xdea02dc0210956)) (q (w 0x61418f819f048e 0x38c16082c501c2 0x72c12c80890332 0xdc10b80f90306) (w 0xde35383f10042 0x155c1e6805b0326 0x38408d803681c3 0x155c1e6807d00b6))) (q (q (w 0xde34f86890d36 0x16e2cd83d50d4d 0x27842ca40e1806e 0x1d42071c27309b2) (w 0x13e4187817d049e 0x554139815901c6 0x3bc08e40cf819e 0x27451680a10056)) (q (w 0x99c01b824902fe 0xdc00c869d01c2 0x24dc167830e8143 0x1a74050821e81c3) (w 0x18ba01bc0370032 0x2f4511819b028e 0x1a6a050c42b0562 0x90201bc689006e)))) (q (q (q (w 0x155c1e682a5087e 0x1c5c06740e3806e 0x28605080e2819f 0xbc04e87e90d3d) (w 0x38e0508037056a 0x8d408382590129 0xdc07186ad053a 0x1400c869a812b)) (q (w 0x160508037012a 0x7c010821300e5 0x1405082b5005e 0x6fa002c69b006e) (w 0x69435340378b36 0x1ce12c82670006 0x26ca04ac26d034d 0xb22050c3f10fa2))) (q (q (w 0x6440b240e381fe 0x4c448040ef8446 0x52437481b0820f 0x46e00282df09e2) (w 0x1e5c08ec0030d39 0x1a32098c11b0d3e 0x46c098868f0af6 0x79402c858c8263)) (q (w 0x93421588610a6a 0xb740ec81f880b3 0x128c29a85ab01ba 0x37616f84f10292) (w 0x2182098c0050262 0x160c2248563081e 0xd2c26386a707e2 0x1a7c47a85150e02))))) (q (q (q (q (w 0x140f084f105be 0x1409881cf0262 0x85c0a48a788263 0x14098815583de) (w 0x181c05786608263 0xb040c08287011a 0x41435a87a904ce 0x128c00e86af05de)) (q (w 0x5243458a0b01b6 0xb7c27886ad007e 0x4c408d86ab000a 0x140aa800501ba) (w 0xabc3798a06800b 0x6bc0a8401d82ee 0x1c2429f81de811b 0x36e46080bd0a72))) (q (q (w 0xe0a020c0410119 0x22d4353408d85c6 0x68c0fb807301bb 0x4144dd807102ea) (w 0x166c34f8121013a 0x1a9a038c005050e 0xcc4dd825902be 0x1b22039c0050006)) (q (w 0x1c403986b901ae 0xdc01740718006 0x22f435340378006 0xc038802f037e) (w 0x1ce3c180718b36 0x1c206bc4b11119 0xfc344411b9026 0x45c3fc82f0807f)))) (q (q (q (w 0x15401f86928243 0x48a01fc4ab0962 0x58428f818900a2 0x1a4c234813902ba) (w 0x5cc179803304fe 0x142cd8121017a 0x175c039803f073a 0x142cd828f0c0a)) (q (w 0x1c41f8811b050e 0x154170869280e3 0x7c25884b30af6 0x46c0028071005e) (w 0x9bc3e940718d3e 0x5c1c2407387e2 0xfec1bd40178b96 0x1c208dc5870b0a))) (q (q (w 0x1f3c2c3413180b6 0xf7441e4155858a 0x1904266858307c6 0x58400981230bba) (w 0x97c0ba81a302ba 0x142cd815504ce 0xd5c18885630262 0x10ac2d78575061e)) (q (w 0x4e0388287126e 0x5d40d189c31119 0xd5c2be815504be 0x139c278830f0026) (w 0x16bc2d885630aea 0x1c449b859b0856 0x552009c131050e 0x288c1ab8563010e)))))) (q (q (q (q (q (w 0x64143843301c2 0x4c400982b500e2 0x1a5c0ee805c8027 0x44a02ec0050aae) (w 0x216a009c0710026 0x1a74255800500b2 0x21e215888a80b3 0x164009817f024d)) (q (w 0x7ec009c0710032 0x482038c68900b3 0x1c434f83f10f06 0xa7c34b407181ba) (w 0xde14e803681c3 0x1ae2038c2b100e1 0x4c038802f1422 0xdc06e4013803e))) (q (q (w 0x17201bc01f005e 0x229c04385b109e2 0x33c344405d8856 0x1c4070805c80e3) (w 0x4ea038c78300bb 0x25c00b817b0a4a 0x1a4c1ff88e311a2 0x139c043817f00ba)) (q (w 0xbc21585b109e2 0x4c02c8005003e 0xbc2158071022e 0xac4009801f00b2) (w 0x5e08386a68027 0x1202ec0050c9a 0x4c02c803f807e 0xaec10581fc8027)))) (q (q (q (w 0x16fc313863b00e6 0x1661f888cf0be2 0xa2038ca510065 0x216c03e4029803e) (w 0x3f40af4073800a 0x71c0de805880fb 0x1ca043c3f106d2 0x1c40024017802e)) (q (w 0xad404f8017003e 0xa200bc005006e 0x6f40e1805908d2 0x90c1874029838e) (w 0xb5a01bc52d0aea 0x10d4224830f0696 0x13544bb4059881e 0x15d43d78037061e))) (q (q (w 0x19c02c84ff08f6 0x1cc27883f1096a 0xbc15880130376 0x1400980170052) (w 0x1e0c00b4029803e 0x7c00280290066 0x17403940178d3e 0x12cc0434029802e)) (q (w 0xa40028013002e 0x1634f8017007e 0x12009c23b0d4d 0x14089809500b6) (w 0x2ec17c40058d36 0x9cc2648282802f 0x1141de402991b6 0x3fc042402f944a))))) (q (q (q (q (w 0x3cc00680d0806f 0x3616c80270602 0x1434f802900c9 0x844131822e804f) (w 0x3c052812e8053 0x85c05f8029016e 0x14013821103de 0x542013c00500d6)) (q (w 0x1c2429c8049003a 0xdac05e89a11182 0x14013855702a6 0x7415880da803b) (w 0x762ab802702a6 0x18b40bc800d1341 0x11d412087070aea 0x7414f85b109ee))) (q (q (w 0x4c006c00506d6 0xdc08b86888027 0x3634f800d0026 0x10fc006806b0009) (w 0x4e02a8688801b 0x1f9200ec43f0501 0x29c0da402784e2 0xa8c2ad402981ee)) (q (w 0x8e42b0403f8a8a 0x12615387bc808b 0x66c29b802f0c5d 0xac405e89390b5e) (w 0x10f4102402f8016 0x2294494802880b3 0xa6005836b0782 0x16e35283e303d6)))) (q (q (q (w 0x1152017c43f005d 0x26c18783570366 0x1ab41e1839d0282 0x2040fc40298052) (w 0x4642b9817d0a06 0xd5c0ac858f04f6 0x2c0a0830f09ae 0x1a9c059801d0a86)) (q (w 0xffc34f82b507c6 0xf0c1388044803b 0xf8c014869f003a 0xc3a00ec6a500b6) (w 0x460c78011059a 0x158200ec01d01a9 0x1a92014c271047e 0x10a409f401d803a))) (q (q (w 0x10411640458846 0x10616c89a10a7e 0xefc20480450021 0x2f402080f08023) (w 0x16e06a86a4808b 0x1aa402ec7690d4d 0x24640dc88c280cf 0xdac1e080bd127a)) (q (w 0x1a6a038c5450016 0x1a9a038c0710152 0x34c0f1869b0f2e 0x9c1e1869e80e7) (w 0x6d2013c06700e6 0xf040058009017a 0x16c00e805d0d4a 0x24434d40098d52))))))) (q (q (q (q (q (q (w 0x1a9401380710d42 0xbc02d8009003a 0x13c2e040098d4a 0x9e004869c803b) (w 0x1a9413882390f55 0xf1434d40098012 0x1a2a014c6a50052 0x9c400480290e06)) (q (w 0x207400140098d4a 0x260048029804e 0x8e42ad85470d35 0x1a82027c6a504e2) (w 0x1d54015820708e6 0x13c0018267013a 0x8e401f8009004e 0xf1408a40098d4a))) (q (q (w 0x2bc07c81368057 0x16c0048133015a 0x20540014027804e 0x9e01386a8807f) (w 0x24e418788db00c9 0x1a6c01382b103a2 0x42441e8662804f 0x1a9402d80090056)) (q (w 0xa434d80270d3e 0x9e07486d28013 0x30a014c42d0089 0xa9c03b402b806a) (w 0xb40098008806b 0xac056801c8013 0x1a8200ec0c30192 0x1a72008c69b0022)))) (q (q (q (w 0x34354402d81d6 0x1435b404f8d3a 0x1054060844c80b7 0x196089869e80bb) (w 0x262033c06b0d39 0x1c600485970726 0x2410b80b50359 0x14f417480710466)) (q (w 0xb5430e81d50a6a 0x24095821309a2 0x1bc06140718d4e 0x22407c81430582) (w 0x72c07382590466 0x1c411b82170306 0x2435383790256 0x94036810e80df))) (q (q (w 0x68402b81510352 0x26840228041008e 0x2f41b582e900b2 0x240f78035054e) (w 0x5440d48042804b 0x113c21e80170696 0x942fd83e303e2 0xdac109807b006a)) (q (w 0x2405e84d103de 0xe4402c8940802f 0x28c052800f06d6 0xe3c14c40258012) (w 0x28c052800f03e2 0x80c13e40418012 0x1041428597025a 0x3c0a58233004a))))) (q (q (q (q (w 0x2f400b80a3014a 0x1344009805501f2 0x440f7869f0426 0x1bc0b4837908d2) (w 0xb2008c0090d4e 0x1a9400886a706f2 0x5e00482908023 0x2402940118022)) (q (w 0x6ac05181e8804b 0x64401e40418012 0x51c10b816702d6 0x10400782d50012) (w 0x7bc10b80610426 0xf6004812b0306 0x1a2401b80670d3d 0x42022c01100aa))) (q (q (w 0x75c1ee4047806e 0x19540e086a9126e 0x25340418275050e 0xae42be888f0d3e) (w 0xf407c8011008e 0xa4435280450026 0x9b405040118012 0x106407240138dae)) (q (w 0x116004818c807b 0x7ca023c00903d1 0x2411e40538012 0x16600481fe80af) (w 0x1cba030c0090149 0x2410640678012 0x1be004821080db 0x7ba038c0090425)))) (q (q (q (w 0x2409140738012 0x206004815680f7 0x872042c0090435 0x2411040878012) (w 0x266004822e8123 0x8c204dc00905b5 0x24119409d8012 0x28600481ac813f)) (q (w 0xb92051c009023d 0x2406c40a58012 0x2a60048244814f 0x942019c0090065) (w 0x240a740af8012 0x2d600482568167 0x9f205dc00904c1 0x243dd40c18012))) (q (q (w 0x34600482a0819f 0x1d2031c00900c5 0x240ce40758012 0x36600481b681a7) (w 0xafa06dc00902d1 0x2413140dd8012 0x39600481d281c3 0xf7a073c0090299)) (q (w 0x2409540e98012 0x3c6004812881d7 0x85a079c00903cd 0x2409240f78012) (w 0x3fe004818281fb 0x312083c0090395 0x2405f40c58012 0x43e00481f4817f)))))) (q (q (q (q (q (w 0x9e2004c00900f9 0x1b7c444825f04d6 0x2054359407d8196 0x4404a805a8197) (w 0x45e11a8024822b 0x4661ae87d50dc9 0x1aca08fc2d311c5 0x50c12d405b80b6)) (q (w 0x5ba090c2d5013e 0x6ec064804b05aa 0x3fc12c80eb058a 0x3e407b81070112) (w 0x26c0a18166820f 0x4434582d503c2 0x41c07f80f701d6 0x43c09086968137))) (q (q (w 0x3fc07b80eb00e6 0x9640d340eb820e 0x26e075809b01fe 0x232075c0110d35) (w 0x1a42e083ef06c6 0x33a07fc613011e 0x17b407f85d9009a 0x26c23481c30bd6)) (q (w 0x3fc52440cf81d6 0x5840ae804d0312 0x1dc09c80cf058a 0x1cc23482870512) (w 0x3e40758421095e 0x92a03bc09b0962 0xf8c227844b0832 0x46406f82590b2e)))) (q (q (q (w 0x22cc03884690582 0x1dc26880eb01f2 0x1a9c05e8011079a 0x1de06d86a30d3e) (w 0x14449583f31471 0x1a92026c09b009a 0x14354405180ee 0x1b6203bc0510022)) (q (w 0x14403b86d70012 0x14dc22983b88013 0x1c8442e802913c2 0xb141618259050e) (w 0x14dc1a9804280a3 0x1344390885d13c2 0xa408486548087 0x71c0218085054e))) (q (q (w 0x2f404d80db0376 0x3e435380bd00a2 0x2600480db0136 0x1a41b183fb0119) (w 0xa6234808f0b82 0x27340b182b700f9 0x1ec30885f10052 0x46c21085ed0bb2)) (q (w 0x5c402f856508d2 0x26c07c80eb095e 0x15f4234811b01ae 0x36c02f84af0aca) (w 0x26c07c80eb02e2 0x263528009022a 0x2840a8801110f5 0x1c405e809901ba))))) (q (q (q (q (w 0x24074809b01b6 0x1b5410086d88013 0x4402d809b01b6 0x26004869c8053) (w 0x105c15e80e305d9 0x14612c82ea8087 0x2600482c701d5 0x54202fc4171011)) (q (w 0x12c407640238046 0x1aaa034c6930d2a 0x24008868b0146 0x25c02680c880e3) (w 0x24347807101f6 0x1340048112809b 0x28c35f404d80aa 0x134004869500e3))) (q (q (w 0x36c0088068809b 0x1341ce80090136 0x1b1a03bc05500d3 0x15c02680250f1a) (w 0x4403b86b300d2 0x1b842078868804b 0x1acc01280290526 0x1a402b80e700ee)) (q (w 0x240398011009a 0x2cc0074009802e 0x262008c06f01a6 0xcc07b80bf01c2) (w 0x2400bc0bd00de 0x31401b86b4804b 0xcc07b80a10092 0x9600480bd004a)))) (q (q (q (w 0x1bc03080f1008d 0x51c04f80108053 0x314153822b0286 0x1b02023c0f700e6) (w 0xa448b8047006e 0x94355803301ee 0x9634f800900e6 0x1a2c34780170d19)) (q (w 0x113a00bc009004a 0x76c044844b007a 0x3f4062825900b2 0x89c14382a70582) (w 0xde401980f7017a 0x2407c801700e6 0x43408f40258d3e 0x113c34b80b1034e))) (q (q (w 0x1a4c00d817f018a 0x89c09c880d054e 0x1fb420980bd01ba 0xcc07b80fb07e6) (w 0x5c01286910d1e 0x4a00dc00900e6 0x2f411382a7018a 0x1b1c01980f7012e)) (q (w 0x5c039801b0d2a 0x22c35c40138012 0x2400b80130d76 0x18407880588027) (w 0x4a00bc0d3001e 0x4e009807100aa 0x9c411c80670ab5 0x2401980130037)))))))) (q (q (q (q (q (q (w 0x71446b40138d3e 0xc5422680e30086 0x96082805d039a 0x2e201ec0010d4d) (w 0x92021c0f7028e 0x1a9c156868b095a 0xc20b839d007a 0x62c01340258012)) (q (w 0x105c1ce80f7004a 0xe74023807e804b 0x1cc01489170026 0x4c1ce807f01ee) (w 0x9600980250dae 0x9401ec13d0025 0x8e410c86a6804b 0x17c3444025804a))) (q (q (w 0x1aba012c0250026 0x1a2a024c0091262 0x15fc009404d8f1a 0x1a54000869680b3) (w 0x6012801300b2 0xc000857f0d15 0x601e8013004a 0x1cc033805100a5)) (q (w 0x964048400381d2 0x2ec14381350582 0x184070838f015e 0x24082800300ea) (w 0x401280130d4e 0xe009813d0d12 0x961ce811d0d35 0xb2c22583e70f25)))) (q (q (q (w 0x124373828d132a 0x155c0098417020a 0x400980250aca 0x4c001804d0006) (w 0x20407280a88003 0xf400080570d4e 0x85417a40018d3e 0xae4056836713b2)) (q (w 0x4e00486a08007 0x9dc060814913a1 0x2cc0078373016e 0x1cc07b80bf018a) (w 0x27a012c00900da 0x31401280350286 0x1a6a012c6a700e6 0x1e449a403580d6))) (q (q (w 0x30c0158655000e 0x10b421080971126 0x4012803501f2 0x25401a8000800f) (w 0x44c0004007800e 0x1e34e8007004b 0xb0c02581bb02d9 0x8a405580f9018e)) (q (w 0x3dc0a48225050e 0xf0c03a402b80e6 0x1c00086a5006b 0x44400a40078d3a) (w 0xe404386130192 0x12b407c825903da 0x24c00e81c8802b 0x61c2f485f10bee))))) (q (q (q (q (w 0x1c16082c50512 0x6400a801d8026 0x73401884610002 0x4c00384ad01f2) (w 0xe74053802b004e 0x5600380010032 0x42c018826d0039 0xac351801308c2)) (q (w 0x8200ac01501f2 0x9400480150056 0x245c023401581ee 0x1a9c03f80730052) (w 0x33405a4019873a 0x5c070800f013a 0x10a00ec02900de 0x9b448b801d1336))) (q (q (w 0x15f403980f90052 0x5407b8019056a 0x3dc00c80cb000e 0x1a5200cc007002a) (w 0x400a8019022e 0xe4080820e802b 0x3d4161827504ba 0x6607c82b90582)) (q (w 0x9a413a81451491 0x3e425782b90032 0x1702009c0070026 0x7040f6861b0006) (w 0x12bc15c801304ea 0x9400a800701f2 0xfc34d40038d4a 0xc00080e91062)))) (q (q (q (w 0x600180d5000e 0x2bc11280230021 0xe07480730016 0x202a003c10f002d) (w 0x2e070800f014a 0x2a008c0010d51 0x3bc043400b80de 0x89401d82a901fa)) (q (w 0xa400581470452 0x2e07b807300de 0x114007803b01dd 0x3dc039806f0082) (w 0x89411482a901fa 0x3dc03980290292 0x2c06c8006801f 0x16c07b800f08ce))) (q (q (w 0x1e00080090022 0xde4002c0050d49 0x1e00d80070022 0x1a9c02a80370d11) (w 0x1a7c008800d005a 0x18c15880028017 0x4400586a50206 0xf7432a4003800e)) (q (w 0xac449b808303ae 0x34435286a700ca 0x44001844301e6 0xca001c69b000e) (w 0xde4001400b873a 0x12cc00f804e801b 0x1c00180010da2 0x1400086d90012)))))) (q (w 0x2c0034005801a 0xd436540078012 0xbc0028001000e 0xc163869d000a) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h28 h36 h44 h58 h59 h64 h76 h78 h79 h91 h100 h120 h123 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753084 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2356,Z3559⟩,⟨(R u65 Z443 65),(R Z1547 u78 78),Z2589,Z4043⟩,⟨(R u12 Z794 12),(R (R Z1814 u97 97) u100 100),Z2851,(R u12 Z794 12)⟩,⟨(R u21 Z1077 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3178,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z64 65),(R u91 Z1375 91),(R Z2408 u15 15),Z3663⟩,⟨Z479,(R u79 Z1587 79),(R Z2641 u123 123),(R (R Z4106 u36 36) u100 100)⟩,⟨(R Z906 u17 17),(R u101 Z1932 101),(R u57 Z2924 57),(R Z906 u17 17)⟩,⟨(R u21 Z1133 21),Z2183,Z3231,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1446 u76 76),(R u79 Z2428 79),Z3817⟩,⟨(R u12 Z566 12),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2688,Z4131⟩,⟨(R (R Z962 u17 17) u27 27),(R u101 Z1995 101),(R (R u121 Z2945 121) u123 123),(R (R Z962 u17 17) u27 27)⟩,⟨Z1190,Z2252,Z3325,Z1190⟩⟩,⟨⟨(R u79 Z343 79),(R u14 Z1510 14),(R u57 Z2490 57),Z3917⟩,⟨(R (R u14 Z694 14) u142 142),(R (R Z1734 u33 33) u36 36),Z2798,(R (R u14 Z694 14) u142 142)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u57 Z2070 57),(R (R Z3103 u123 123) u128 128),(R (R Z1014 u28 28) u148 148)⟩,⟨(R u120 Z1226 120),Z2325,Z3500,(R u120 Z1226 120)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1325,Z2367,Z3612⟩,⟨Z459,Z1557,Z2593,(R (R Z4067 u36 36) u100 100)⟩,⟨(R u79 Z812 79),(R u101 Z1889 101),(R u120 Z2889 120),(R u79 Z812 79)⟩,⟨(R u21 Z1081 21),Z2145,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z70 65),(R (R u91 Z1391 91) u123 123),Z2413,Z3670⟩,⟨(R (R Z507 u76 76) u78 78),(R u91 Z1592 91),(R Z2646 u123 123),(R (R Z4113 u36 36) u100 100)⟩,⟨Z923,(R u101 Z1937 101),(R u57 Z2928 57),Z923⟩,⟨(R u85 Z1156 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1475 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3824⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1640,Z2770,Z4139⟩,⟨(R u91 Z971 91),(R u101 Z2000 101),(R u121 Z2976 121),(R u91 Z971 91)⟩,⟨(R Z1205 u56 56),(R (R Z2273 u76 76) u100 100),Z3352,(R Z1205 u56 56)⟩⟩,⟨⟨Z372,(R u14 Z1514 14),Z2541,Z4024⟩,⟨(R u79 Z757 79),Z1758,Z2823,(R u79 Z757 79)⟩,⟨Z1038,(R Z2086 u33 33),(R u57 Z3112 57),Z1038⟩,⟨(R u57 Z1242 57),(R u14 Z2333 14),Z3517,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1335,Z2383,Z3635⟩,⟨Z469,(R (R Z1578 u15 15) u27 27),Z2613,Z4071⟩,⟨Z883,Z1905,(R u120 Z2898 120),Z883⟩,⟨(R u85 Z1104 85),Z2158,(R Z3206 u128 128),(R u85 Z1104 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u91 Z1422 91),(R u79 Z2417 79),Z3697⟩,⟨(R (R Z538 u15 15) u27 27),(R u91 (R u79 Z1598 79) 91),Z2656,Z4117⟩,⟨Z929,(R u37 Z1961 37),(R u121 Z2933 121),Z929⟩,⟨(R u85 Z1168 85),Z2201,(R (R Z3262 u123 123) u128 128),(R u85 Z1168 85)⟩⟩,⟨⟨(R u12 Z155 12),(R u85 Z1488 85),Z2465,Z3868⟩,⟨(R (R Z669 u69 69) u78 78),(R Z1654 u128 128),(R u120 Z2790 120),Z4147⟩,⟨(R Z985 u81 81),(R (R Z2034 u36 36) u56 56),(R u121 Z2980 121),(R Z985 u81 81)⟩,⟨Z1216,(R u37 Z2281 37),Z3427,Z1216⟩⟩,⟨⟨Z404,(R u14 Z1519 14),Z2557,Z4032⟩,⟨(R u79 Z775 79),Z1782,(R u120 Z2837 120),(R u79 Z775 79)⟩,⟨(R u21 Z1046 21),(R u121 Z2102 121),(R u121 Z3137 121),(R u21 Z1046 21)⟩,⟨(R u121 Z1268 121),Z2341,Z3524,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1339,Z2390,Z3645⟩,⟨(R u12 Z473 12),Z1583,(R (R Z2619 u59 59) u179 179),Z4078⟩,⟨Z898,(R u37 Z1910 37),(R (R u120 Z2909 120) u128 128),Z898⟩,⟨(R u85 Z1111 85),Z2167,(R Z3210 u128 128),(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u91 Z1429 91),(R u79 Z2424 79),Z3773⟩,⟨(R u91 (R u79 Z555 79) 91),Z1609,(R u120 Z2678 120),Z4124⟩,⟨Z936,(R u101 Z1985 101),(R u121 Z2941 121),Z936⟩,⟨Z1180,(R Z2220 u123 123),Z3319,Z1180⟩⟩,⟨⟨(R Z270 u5 5),Z1500,(R Z2485 u128 128),Z3908⟩,⟨(R u14 Z690 14),(R Z1658 u128 128),(R u120 Z2794 120),Z4166⟩,⟨Z995,Z2052,(R (R Z3099 u123 123) u128 128),Z995⟩,⟨(R u120 Z1221 120),(R u101 Z2307 101),Z3491,(R u120 Z1221 120)⟩⟩,⟨⟨(R u1 Z421 1),Z1537,(R (R Z2565 u58 58) u178 178),Z4039⟩,⟨(R u14 (R u12 Z789 12) 14),Z1809,(R u120 Z2841 120),(R u14 (R u12 Z789 12) 14)⟩,⟨(R u85 Z1062 85),Z2117,(R u121 Z3150 121),(R u85 Z1062 85)⟩,⟨Z1288,(R u14 Z2345 14),Z3547,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2358,Z3560⟩,⟨(R u65 Z447 65),(R Z1550 u78 78),Z2590,Z4047⟩,⟨(R u12 Z795 12),(R (R Z1815 u97 97) u100 100),(R Z2858 u117 117),(R u12 Z795 12)⟩,⟨(R u21 Z1078 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z65 65),(R u91 Z1384 91),Z2409,Z3665⟩,⟨Z495,Z1588,(R Z2642 u123 123),(R (R Z4107 u36 36) u100 100)⟩,⟨(R Z908 u17 17),(R u101 Z1933 101),(R u57 Z2925 57),(R Z908 u17 17)⟩,⟨(R u21 Z1140 21),Z2185,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1449 21),Z2435,Z3818⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2691 120),Z4133⟩,⟨(R u91 Z967 91),(R u101 Z1996 101),(R u121 Z2973 121),(R u91 Z967 91)⟩,⟨Z1193,Z2255,Z3327,Z1193⟩⟩,⟨⟨(R u79 Z346 79),Z1511,(R (R (R Z2511 u17 17) u33 33) u53 53),Z4019⟩,⟨(R (R u14 Z697 14) u142 142),(R (R Z1735 u33 33) u36 36),Z2799,(R (R u14 Z697 14) u142 142)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u57 Z2074 57),Z3105,(R (R Z1015 u28 28) u148 148)⟩,⟨(R u120 Z1228 120),Z2329,Z3501,(R u120 Z1228 120)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1326,Z2369,Z3613⟩,⟨(R u14 (R u12 Z460 12) 14),Z1562,Z2594,Z4068⟩,⟨(R u79 Z813 79),(R u101 Z1891 101),(R u120 Z2892 120),(R u79 Z813 79)⟩,⟨(R u21 Z1082 21),Z2150,Z3193,(R u21 Z1082 21)⟩⟩,⟨⟨(R u65 Z71 65),(R (R u91 Z1392 91) u123 123),Z2414,Z3690⟩,⟨Z512,(R u79 Z1595 79),Z2647,Z4114⟩,⟨Z924,(R u101 Z1938 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z924⟩,⟨(R u85 Z1157 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3258 u123 123) u128 128),(R u85 Z1157 85)⟩⟩,⟨⟨Z141,(R u85 Z1481 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3825⟩,⟨(R (R Z644 u5 5) u15 15),Z1643,Z2771,Z4140⟩,⟨(R u91 Z979 91),Z2011,(R u121 Z2977 121),(R u91 Z979 91)⟩,⟨(R Z1206 u56 56),(R (R Z2274 u76 76) u100 100),Z3359,(R Z1206 u56 56)⟩⟩,⟨⟨(R Z375 u136 136),Z1515,Z2547,Z4025⟩,⟨(R u79 Z768 79),(R (R Z1760 u97 97) u100 100),Z2824,(R u79 Z768 79)⟩,⟨Z1039,(R u121 Z2093 121),(R u57 Z3117 57),Z1039⟩,⟨(R u57 Z1245 57),Z2335,Z3519,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1336,Z2385,Z3639⟩,⟨(R u14 (R u12 Z470 12) 14),(R (R Z1579 u15 15) u27 27),(R (R Z2615 u59 59) u179 179),Z4072⟩,⟨Z894,(R u37 Z1906 37),(R (R u120 Z2906 120) u128 128),Z894⟩,⟨(R u85 Z1106 85),Z2161,(R Z3207 u128 128),(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z99 1),(R u91 Z1424 91),(R u79 Z2418 79),Z3752⟩,⟨(R u91 (R u79 Z550 79) 91),(R u79 Z1599 79),Z2662,Z4121⟩,⟨(R Z930 u81 81),(R u37 Z1969 37),(R u121 Z2934 121),(R Z930 u81 81)⟩,⟨(R u85 Z1169 85),Z2205,(R Z3263 u123 123),(R u85 Z1169 85)⟩⟩,⟨⟨(R u12 Z158 12),(R u85 Z1490 85),Z2474,Z3903⟩,⟨(R u14 Z681 14),(R Z1655 u128 128),(R u120 Z2791 120),Z4152⟩,⟨Z989,(R u120 Z2045 120),(R u121 Z2981 121),Z989⟩,⟨(R u120 Z1217 120),(R u37 Z2284 37),Z3430,(R u120 Z1217 120)⟩⟩,⟨⟨Z406,Z1527,Z2560,Z4033⟩,⟨(R u79 Z776 79),Z1785,(R u120 Z2838 120),(R u79 Z776 79)⟩,⟨(R u21 Z1050 21),(R u121 Z2106 121),(R u121 Z3138 121),(R u21 Z1050 21)⟩,⟨(R u121 Z1271 121),(R u14 Z2342 14),Z3525,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1340,Z2394,Z3649⟩,⟨(R u12 Z474 12),(R u91 Z1584 91),Z2630,(R (R Z4103 u36 36) u100 100)⟩,⟨Z899,(R u37 Z1911 37),(R (R u120 Z2910 120) u128 128),Z899⟩,⟨Z1129,Z2168,Z3211,Z1129⟩⟩,⟨⟨(R u65 Z116 65),Z1431,Z2425,Z3810⟩,⟨(R u79 Z556 79),Z1620,(R u120 Z2680 120),Z4125⟩,⟨Z943,(R u101 Z1986 101),(R u121 Z2942 121),Z943⟩,⟨Z1182,(R Z2221 u123 123),Z3321,Z1182⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1501,(R Z2486 u128 128),Z3910⟩,⟨(R u14 Z691 14),Z1712,(R u120 Z2795 120),Z4167⟩,⟨Z1001,(R u120 Z2057 120),(R (R Z3100 u123 123) u128 128),Z1001⟩,⟨Z1222,(R u101 Z2313 101),Z3495,Z1222⟩⟩,⟨⟨(R u65 Z434 65),Z1539,(R (R Z2567 u58 58) u178 178),Z4040⟩,⟨(R u14 (R u12 Z790 12) 14),Z1810,(R u120 Z2842 120),(R u14 (R u12 Z790 12) 14)⟩,⟨(R u85 Z1066 85),Z2124,(R Z3155 u117 117),(R u85 Z1066 85)⟩,⟨Z1293,Z2346,Z3551,Z1293⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2361,Z3608⟩,⟨(R u65 Z450 65),(R Z1551 u78 78),Z2591,Z4048⟩,⟨(R u12 Z796 12),(R u37 Z1875 37),(R u120 Z2886 120),(R u12 Z796 12)⟩,⟨(R u21 Z1079 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u21 Z1079 21)⟩⟩,⟨⟨(R u65 Z68 65),(R (R u91 Z1389 91) u123 123),Z2411,Z3666⟩,⟨Z505,(R u79 Z1589 79),(R Z2644 u123 123),(R (R Z4111 u36 36) u100 100)⟩,⟨Z920,(R u101 Z1934 101),(R u57 Z2926 57),Z920⟩,⟨(R u21 Z1142 21),Z2188,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1458 21),Z2437,Z3820⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2697 u100 100),Z4134⟩,⟨Z969,(R u101 Z1997 101),(R u121 Z2974 121),Z969⟩,⟨Z1196,Z2261,Z3328,Z1196⟩⟩,⟨⟨(R Z349 u69 69),(R u14 Z1512 14),(R u121 Z2516 121),(R (R Z4022 u36 36) u100 100)⟩,⟨(R u79 Z751 79),Z1755,(R Z2804 u117 117),(R u79 Z751 79)⟩,⟨Z1036,(R u57 Z2076 57),(R u57 Z3106 57),Z1036⟩,⟨Z1229,Z2330,Z3503,Z1229⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1328,Z2372,Z3632⟩,⟨(R u12 Z462 12),(R (R Z1574 u15 15) u27 27),Z2600,Z4069⟩,⟨Z823,(R u101 Z1895 101),(R u120 Z2895 120),Z823⟩,⟨(R u21 Z1085 21),Z2154,Z3204,(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z90 1),(R (R u91 Z1393 91) u123 123),(R u79 Z2415 79),Z3691⟩,⟨(R u12 Z516 12),(R u91 (R u79 Z1596 79) 91),Z2649,Z4115⟩,⟨Z927,(R u37 Z1959 37),(R u121 Z2931 121),Z927⟩,⟨(R u85 Z1166 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3259 u123 123) u128 128),(R u85 Z1166 85)⟩⟩,⟨⟨(R u12 Z149 12),(R u85 Z1482 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3854⟩,⟨(R u79 Z656 79),Z1644,(R (R Z2776 u53 53) u56 56),Z4141⟩,⟨(R u91 Z980 91),Z2020,(R u121 Z2978 121),(R u91 Z980 91)⟩,⟨Z1213,(R (R Z2275 u76 76) u100 100),Z3373,Z1213⟩⟩,⟨⟨Z402,(R u14 Z1516 14),Z2548,Z4027⟩,⟨(R u79 Z773 79),(R (R Z1761 u97 97) u100 100),(R (R Z2829 u53 53) u56 56),(R u79 Z773 79)⟩,⟨Z1040,(R u121 Z2096 121),(R u57 Z3118 57),Z1040⟩,⟨(R (R Z1256 u17 17) u27 27),(R u14 Z2336 14),Z3521,(R (R Z1256 u17 17) u27 27)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1337,Z2387,Z3641⟩,⟨(R u14 (R u12 Z471 12) 14),(R u91 Z1580 91),(R (R Z2616 u59 59) u179 179),Z4076⟩,⟨Z896,(R u37 Z1907 37),(R (R u120 Z2907 120) u128 128),Z896⟩,⟨(R u85 Z1107 85),Z2164,(R Z3208 u128 128),(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u91 Z1425 91),Z2420,Z3755⟩,⟨(R u79 Z551 79),Z1606,(R u120 Z2674 120),Z4122⟩,⟨(R Z932 u81 81),(R u37 Z1970 37),(R u121 Z2939 121),(R Z932 u81 81)⟩,⟨(R u85 Z1170 85),(R Z2217 u123 123),Z3317,(R u85 Z1170 85)⟩⟩,⟨⟨(R Z164 u36 36),(R u85 Z1493 85),(R Z2482 u128 128),(R (R Z3906 u36 36) u100 100)⟩,⟨(R u14 Z687 14),(R Z1656 u128 128),(R u120 Z2792 120),Z4153⟩,⟨Z990,Z2046,(R u121 Z2982 121),Z990⟩,⟨(R u120 Z1218 120),(R u37 Z2287 37),Z3445,(R u120 Z1218 120)⟩⟩,⟨⟨(R u1 Z408 1),Z1530,(R (R Z2562 u58 58) u178 178),Z4035⟩,⟨Z777,(R (R Z1788 u33 33) u36 36),(R u120 Z2839 120),Z777⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 Z2109 121),(R u121 Z3143 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2343,Z3545,(R u121 (R u91 Z1274 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u91 Z1369 91),Z2399,Z3651⟩,⟨(R u12 Z475 12),(R u91 (R u79 Z1585 79) 91),Z2636,(R (R Z4104 u36 36) u100 100)⟩,⟨Z901,(R u37 Z1913 37),(R (R u120 Z2911 120) u128 128),Z901⟩,⟨(R u21 Z1130 21),Z2170,Z3226,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1433,(R u79 Z2426 79),Z3811⟩,⟨(R u91 (R u79 Z557 79) 91),(R (R Z1627 u28 28) u160 160),(R u120 Z2684 120),Z4126⟩,⟨Z946,(R u101 Z1987 101),(R u121 Z2943 121),Z946⟩,⟨Z1187,(R Z2222 u123 123),Z3322,Z1187⟩⟩,⟨⟨(R u79 Z334 79),(R u14 Z1503 14),(R Z2487 u128 128),Z3911⟩,⟨(R (R u14 Z692 14) u142 142),Z1729,Z2796,(R (R u14 Z692 14) u142 142)⟩,⟨(R (R Z1011 u28 28) u148 148),Z2064,(R (R Z3101 u123 123) u128 128),(R (R Z1011 u28 28) u148 148)⟩,⟨(R u120 Z1223 120),(R u101 Z2320 101),Z3496,(R u120 Z1223 120)⟩⟩,⟨⟨(R u65 Z437 65),Z1541,Z2583,Z4041⟩,⟨(R u14 Z791 14),Z1811,Z2849,(R u14 Z791 14)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2135,Z3158,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1296,(R u14 Z2347 14),Z3555,Z1296⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2366,Z3610⟩,⟨Z455,Z1553,Z2592,Z4049⟩,⟨(R u79 Z811 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u120 Z2888 120),(R u79 Z811 79)⟩,⟨(R u21 Z1080 21),Z2144,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z69 65),(R (R u91 Z1390 91) u123 123),(R u79 Z2412 79),Z3668⟩,⟨(R (R Z506 u76 76) u78 78),(R u91 (R u79 Z1591 79) 91),(R Z2645 u123 123),(R (R Z4112 u36 36) u100 100)⟩,⟨Z922,(R u101 Z1936 101),(R u57 Z2927 57),Z922⟩,⟨(R u21 Z1144 21),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1461 21),Z2439,Z3823⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1635,Z2753,Z4138⟩,⟨(R u91 Z970 91),(R u101 Z1998 101),(R u121 Z2975 121),(R u91 Z970 91)⟩,⟨Z1199,(R (R Z2271 u76 76) u100 100),Z3351,Z1199⟩⟩,⟨⟨Z365,Z1513,(R (R (R Z2537 u81 81) u97 97) u117 117),Z4023⟩,⟨(R u79 Z755 79),Z1757,Z2806,(R u79 Z755 79)⟩,⟨Z1037,(R u57 Z2080 57),(R u57 Z3111 57),Z1037⟩,⟨Z1235,Z2332,Z3506,Z1235⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1331,Z2382,Z3633⟩,⟨(R u12 Z463 12),(R (R Z1576 u15 15) u27 27),Z2606,Z4070⟩,⟨(R (R Z829 u76 76) u78 78),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u120 Z2897 120),(R (R Z829 u76 76) u78 78)⟩,⟨(R u85 Z1103 85),Z2156,(R Z3205 u128 128),(R u85 Z1103 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u91 Z1421 91),Z2416,Z3694⟩,⟨(R u12 Z521 12),(R u91 Z1597 91),Z2651,Z4116⟩,⟨Z928,(R u37 Z1960 37),(R u121 Z2932 121),Z928⟩,⟨(R u85 Z1167 85),Z2198,(R (R Z3260 u123 123) u128 128),(R u85 Z1167 85)⟩⟩,⟨⟨(R u12 Z152 12),(R u85 Z1487 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3866⟩,⟨(R u79 Z660 79),Z1646,(R (R Z2777 u53 53) u56 56),Z4145⟩,⟨(R u91 Z982 91),Z2026,(R u121 Z2979 121),(R u91 Z982 91)⟩,⟨(R u120 Z1215 120),(R u37 Z2278 37),Z3375,(R u120 Z1215 120)⟩⟩,⟨⟨Z403,(R u14 Z1517 14),Z2553,Z4031⟩,⟨(R u79 Z774 79),Z1765,(R (R Z2830 u53 53) u56 56),(R u79 Z774 79)⟩,⟨Z1041,(R u121 Z2100 121),(R u121 Z3132 121),Z1041⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2340,Z3522,(R u121 (R u91 Z1265 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1338,Z2388,Z3644⟩,⟨(R u14 (R u12 Z472 12) 14),(R u79 Z1582 79),(R (R Z2618 u59 59) u179 179),Z4077⟩,⟨Z897,(R u37 Z1908 37),(R u120 Z2908 120),Z897⟩,⟨(R u85 Z1109 85),Z2166,Z3209,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u91 Z1427 91),(R u79 Z2421 79),Z3756⟩,⟨(R u91 Z554 91),Z1608,Z2675,Z4123⟩,⟨(R Z934 u81 81),(R u37 Z1972 37),(R u121 Z2940 121),(R Z934 u81 81)⟩,⟨(R u85 Z1171 85),(R Z2219 u123 123),Z3318,(R u85 Z1171 85)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1496,(R Z2484 u128 128),Z3907⟩,⟨(R u14 Z689 14),(R Z1657 u128 128),(R u120 Z2793 120),Z4165⟩,⟨Z992,(R u120 Z2051 120),Z3052,Z992⟩,⟨Z1219,(R u37 Z2291 37),Z3489,Z1219⟩⟩,⟨⟨(R u1 Z415 1),Z1533,(R (R Z2563 u58 58) u178 178),(R (R Z4038 u36 36) u100 100)⟩,⟨(R u14 (R u12 Z788 12) 14),Z1808,(R u120 Z2840 120),(R u14 (R u12 Z788 12) 14)⟩,⟨(R u85 Z1060 85),(R Z2112 u97 97),(R u121 Z3144 121),(R u85 Z1060 85)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u14 Z2344 14),Z3546,(R u121 (R u91 Z1277 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u91 Z1372 91),(R Z2406 u15 15),Z3661⟩,⟨(R u14 Z478 14),(R u91 Z1586 91),Z2639,(R (R Z4105 u36 36) u100 100)⟩,⟨Z903,(R u37 Z1915 37),(R u57 Z2923 57),Z903⟩,⟨(R u21 Z1131 21),Z2181,Z3227,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1438,(R u79 Z2427 79),Z3816⟩,⟨(R u91 Z558 91),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 Z2686 120),Z4130⟩,⟨(R (R Z957 u17 17) u27 27),(R u101 Z1988 101),(R u121 Z2944 121),(R (R Z957 u17 17) u27 27)⟩,⟨Z1188,Z2250,Z3323,Z1188⟩⟩,⟨⟨(R u79 Z335 79),Z1504,Z2488,Z3915⟩,⟨(R (R u14 Z693 14) u142 142),Z1732,Z2797,(R (R u14 Z693 14) u142 142)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u57 Z2067 57),(R Z3102 u123 123),(R (R Z1013 u28 28) u148 148)⟩,⟨(R u120 Z1224 120),(R u101 Z2322 101),Z3498,(R u120 Z1224 120)⟩⟩,⟨⟨(R u65 Z441 65),Z1544,Z2588,Z4042⟩,⟨(R u14 Z793 14),(R (R Z1813 u97 97) u100 100),Z2850,(R u14 Z793 14)⟩,⟨Z1076,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3166,Z1076⟩,⟨Z1305,(R u14 Z2348 14),Z3557,Z1305⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
