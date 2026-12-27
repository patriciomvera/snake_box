import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s2692196 : Store4 := (node (node (node (node (node (lf 57349) (lf 7315365933) (lf 1008928926708973774) (lf 3539287)) (node (lf 84122371432581) (lf 4094124083) (lf 62129856897103) (lf 83572547584016)) (node (lf 1677910035) (lf 12175328519692063703106) (lf 141304224751841) (lf 11274838056)) (node (lf 15100813457) (lf 6107619411) (lf 3162411) (lf 131956428636256))) (node (node (lf 1089541) (lf 16040452239) (lf 1153045214564843680) (lf 3539297)) (node (lf 1216014783430647814) (lf 21475229728) (lf 1657386792661942320) (lf 10604445720)) (node (lf 1253401) (lf 5167947789) (lf 3350935) (lf 123157382692916)) (node (lf 55528894275589) (lf 1540278906820018198) (lf 3424567) (lf 16644923512))) (node (node (lf 13221666949) (lf 132503030849705) (lf 61029808136231) (lf 3211631)) (node (lf 7674638256168252833928) (lf 15369609413) (lf 1666398938913718322) (lf 1335454)) (node (lf 14698143899) (lf 14027448519) (lf 3326229) (lf 15436636262)) (node (lf 1035923583015338118) (lf 53332555767885) (lf 3227973) (lf 1035923583015338118))) (node (node (lf 13356032135) (lf 1387141674136125460) (lf 1958123) (lf 3408249)) (node (lf 46732801122309) (lf 14027382981) (lf 3080313) (lf 1335363)) (node (lf 8191210140627843104918) (lf 123709085573265) (lf 3277089) (lf 15772319828)) (node (lf 828759099802157192) (lf 1826911) (lf 3211601) (lf 828759099802157192)))) (node (node (node (lf 548883) (lf 15906218149) (lf 53332690051105) (lf 3342685)) (node (lf 11342520453) (lf 12819325083) (lf 7449927759) (lf 98965710602256)) (node (lf 5838675991) (lf 1695939) (lf 141304157634784) (lf 123156577386536)) (node (lf 811043) (lf 1744981) (lf 3309867) (lf 15772450916))) (node (node (lf 1409392645) (lf 62125695688745) (lf 1876069) (lf 3391845)) (node (lf 96217938911367) (lf 581699) (lf 141303419117745) (lf 10201096216)) (node (lf 1261025489527685128) (lf 14027432133) (lf 3547567) (lf 15772057652)) (node (lf 8412490009117514285188) (lf 122060220711062) (lf 3178813) (lf 16913399920))) (node (node (lf 1543577607) (lf 797232803100295312) (lf 131407143297191) (lf 3342703)) (node (lf 82814444134824463330082835) (lf 8412670172895966150788) (lf 2039989) (lf 1597598)) (node (lf 10805797013) (lf 1712209) (lf 3293463) (lf 1925315)) (node (lf 26940786647049) (lf 1567305453124878412) (lf 3211591) (lf 26940786647049))) (node (node (lf 22541666164743) (lf 3422871575) (lf 59930162339885) (lf 3506553)) (node (lf 117108257235091) (lf 114362498449544) (lf 1007675) (lf 15033720928)) (node (lf 53328528744465) (lf 14027432081) (lf 3309861) (lf 123159664394326)) (node (lf 1417379) (lf 6510338135) (lf 3227987) (lf 1417379)))) (node (node (node (lf 1335429) (lf 3288719399) (lf 1585320401323032608) (lf 3318163)) (node (lf 11342651529) (lf 1423171021246464044) (lf 132507192058063) (lf 117657408552976)) (node (lf 87421443301523) (lf 1925339) (lf 3187075) (lf 15771959336)) (node (lf 29140078370853) (lf 1531270608053633044) (lf 3309873) (lf 15435915366))) (node (node (lf 4630814725) (lf 26941055115281) (lf 1603340847750594596) (lf 3408231)) (node (lf 82209907356971112272592904) (lf 1630403) (lf 9445818464107209818288) (lf 123155503644696)) (node (lf 720660063086346376) (lf 8707854109071898083468) (lf 3227913) (lf 14227767363)) (node (lf 2751782919) (lf 1794139) (lf 3408193) (lf 2751782919))) (node (node (lf 4764917767) (lf 3959857203) (lf 15503769766) (lf 3457393)) (node (lf 84672462880915) (lf 12027664488512300269574) (lf 1876181) (lf 15436333158)) (node (lf 990879889287708812) (lf 53331750395921) (lf 3424537) (lf 16644595832)) (node (lf 1333091880732491784) (lf 123709890928845) (lf 3162443) (lf 1333091880732491784))) (node (node (lf 9739988966106397196292) (lf 20804059158) (lf 139104396091621) (lf 3416479)) (node (lf 12147957909) (lf 647245) (lf 16980484285) (lf 1335403)) (node (lf 10805829785) (lf 16175079633) (lf 3227943) (lf 15772336214)) (node (lf 1925295) (lf 12913153249393756520526) (lf 3473749) (lf 1925295)))) (node (node (node (lf 1597575) (lf 11142328842871013425166) (lf 1153045214564942032) (lf 3440993)) (node (lf 13758505101) (lf 12819316910) (lf 1974385) (lf 15771762704)) (node (lf 118207768879239) (lf 6241787981) (lf 3260675) (lf 12080144436)) (node (lf 55528088969221) (lf 1761367) (lf 3506485) (lf 16913317990))) (node (node (lf 13221568645) (lf 7583703081) (lf 129757741613220) (lf 3178861)) (node (lf 6493974569610265067656) (lf 55531042021381) (lf 1007667) (lf 15771828248)) (node (lf 828750302635262088) (lf 7449747535) (lf 3522833) (lf 15033172035)) (node (lf 6912532487) (lf 14967070875) (lf 3522881) (lf 6912532487))) (node (node (lf 13355786375) (lf 1482805) (lf 909419) (lf 3391859)) (node (lf 46732801122323) (lf 15503909063) (lf 3080313) (lf 2064542)) (node (lf 990895282853150860) (lf 15101206735) (lf 3162395) (lf 123159530176596)) (node (lf 828759099802173604) (lf 15101305037) (lf 3293515) (lf 828759099802173604))) (node (node (lf 9731907719) (lf 101716906541208) (lf 139104127590605) (lf 3441023)) (node (lf 14295408773) (lf 745551) (lf 25636585566) (lf 16644333688)) (node (lf 123705863954585) (lf 8855446076609906966672) (lf 3408169) (lf 125359358771296)) (node (lf 4094042157) (lf 123710025162911) (lf 3408215) (lf 4094042157))))) (node (node (node (node (lf 155653) (lf 11879686309) (lf 1008928926708908190) (lf 3178845)) (node (lf 9731907717) (lf 8254890043) (lf 62129856897071) (lf 10604380176)) (node (lf 47830433718291) (lf 1695949) (lf 141304224686305) (lf 13087604776)) (node (lf 303139) (lf 5839151123) (lf 3195179) (lf 136354475212896))) (node (node (lf 1409359877) (lf 1450033) (lf 1153045214430625952) (lf 3228003)) (node (lf 87420906365063) (lf 175925887369248) (lf 1657386792527724592) (lf 10939990040)) (node (lf 18143619768341) (lf 7315628109) (lf 3416479) (lf 125356405981236)) (node (lf 88255274378863047984037892) (lf 1540282755446259734) (lf 3473719) (lf 2064491))) (node (node (lf 13221798021) (lf 132503030849681) (lf 1612349146651181126) (lf 3244399)) (node (lf 1204243) (lf 13758931077) (lf 2072825) (lf 11275583528)) (node (lf 14698111123) (lf 16040730831) (lf 3211543) (lf 876611)) (node (lf 1384489) (lf 1567305453124927572) (lf 3260741) (lf 1384489))) (node (node (lf 7305658333200028598407) (lf 1387137825643986964) (lf 1941613) (lf 3424633)) (node (lf 10182836929063844724740) (lf 14027382921) (lf 3080313) (lf 1597603)) (node (lf 8191210140627843072142) (lf 132505178595473) (lf 3178789) (lf 131955623329876)) (node (lf 385069) (lf 53332690034775) (lf 3293521) (lf 385069)))) (node (node (node (lf 9518817198302440767492) (lf 12684992653) (lf 1585320401457348688) (lf 3211615)) (node (lf 92919001391241) (lf 1548349) (lf 7449927727) (lf 9664225296)) (node (lf 5838659603) (lf 1794255) (lf 141304157569248) (lf 125355600674856)) (node (lf 1351843) (lf 51132995510293) (lf 3326251) (lf 131956697071716))) (node (node (lf 2483134469) (lf 3288719377) (lf 55531981545509) (lf 3457381)) (node (lf 927837190414786694) (lf 680003) (lf 1153054011731837136) (lf 13087473688)) (node (lf 1261025489527668744) (lf 14832738501) (lf 3383707) (lf 131953475846196)) (node (lf 8412526040113556504708) (lf 14899929238) (lf 3326269) (lf 16913465464))) (node (node (lf 2617319431) (lf 1080961229026328744) (lf 15973802182) (lf 3375473)) (node (lf 10134659219) (lf 1630279) (lf 2072805) (lf 14228373588)) (node (lf 12684894363) (lf 62128917192783) (lf 3326231) (lf 16107044931)) (node (lf 1333091880732508196) (lf 139103322218715) (lf 3227975) (lf 1333091880732508196))) (node (node (lf 13745036271621) (lf 20804157478) (lf 13429734148749317144620) (lf 3539321)) (node (lf 12147925139) (lf 13289160840) (lf 8255135803) (lf 15301640227)) (node (lf 6509830169) (lf 132506252353741) (lf 3326245) (lf 125358687682646)) (node (lf 1532077) (lf 6510338127) (lf 3342675) (lf 1532077)))) (node (node (node (lf 1597573) (lf 7449485359) (lf 141302345490641) (lf 3342687)) (node (lf 6198790635083801870468) (lf 16980091067) (lf 132507192058031) (lf 123154966773776)) (node (lf 118207768879251) (lf 1053962173398220994) (lf 3195139) (lf 131952670539816)) (node (lf 55528357437477) (lf 12544200348022960848916) (lf 3375413) (lf 15772467302))) (node (node (lf 9463472261) (lf 3288702993) (lf 1603336999258325028) (lf 3424615)) (node (lf 82209907429028706310520840) (lf 1613893) (lf 1153054011597390000) (lf 125354526933016)) (node (lf 828750302635278484) (lf 1695823) (lf 3293449) (lf 14228676692)) (node (lf 6912548903) (lf 6376104027) (lf 3440961) (lf 6912548903))) (node (node (lf 4765048839) (lf 3557187603) (lf 130857387475110) (lf 3482023)) (node (lf 1220629) (lf 12027736546106338197510) (lf 1876149) (lf 1925278)) (node (lf 990895282853200020) (lf 62128917192721) (lf 3473689) (lf 2064451)) (node (lf 97318121824421) (lf 139103322218709) (lf 3195211) (lf 97318121824421))) (node (node (lf 9740061023700435124228) (lf 101716973658265) (lf 132507057823949) (lf 3359103)) (node (lf 14295441557) (lf 630851) (lf 1153060608667254972) (lf 1925283)) (node (lf 10805829777) (lf 15101206673) (lf 3309863) (lf 131955757547606)) (node (lf 1925307) (lf 123710025195735) (lf 3490133) (lf 1925307)))) (node (node (node (lf 1335443) (lf 11879702695) (lf 1013431976714698912) (lf 3473761)) (node (lf 13758472325) (lf 4094042145) (lf 62129856946225) (lf 131951059927056)) (node (lf 118208171532435) (lf 7315529805) (lf 3293443) (lf 13087703092)) (node (lf 29140078338053) (lf 52232641372183) (lf 3522869) (lf 16107044971))) (node (node (lf 11074117765) (lf 7583703057) (lf 1892455) (lf 3195245)) (node (lf 7674566190327676371080) (lf 11953868503918561476612) (lf 811091) (lf 131951596797976)) (node (lf 155037179789339) (lf 6375989319) (lf 3391763) (lf 15033983072)) (node (lf 88859811084653856798556166) (lf 122060556427418) (lf 3547567) (lf 88859811084653856798556166))) (node (node (lf 13355835527) (lf 33538661834789) (lf 876643) (lf 3539315)) (node (lf 29138736029701) (lf 14430036103) (lf 3080313) (lf 11275624488)) (node (lf 87421577519247) (lf 16174948559) (lf 3195163) (lf 125358553464916)) (node (lf 792726454291169416) (lf 16980386013) (lf 3342667) (lf 792726454291169416))) (node (node (lf 92919001325703) (lf 136351858458792) (lf 8855504637150434525356) (lf 3473791)) (node (lf 14295670933) (lf 876623) (lf 25636487262) (lf 2064419)) (node (lf 123705863954577) (lf 5839167571) (lf 3424553) (lf 126458870415456)) (node (lf 7315267629) (lf 123710025097375) (lf 3424599) (lf 7315267629))))) (node (node (node (node (lf 548869) (lf 11879686285) (lf 1843297) (lf 3277149)) (node (lf 92919001325701) (lf 12819341499) (lf 7584211023) (lf 10939924496)) (node (lf 1677910023) (lf 1679555) (lf 141303956250849) (lf 116559507521576)) (node (lf 319523) (lf 6107586579) (lf 3244331) (lf 16913268832))) (node (node (lf 2483101701) (lf 3288719401) (lf 6913040483) (lf 3309923)) (node (lf 96217938927759) (lf 1597507) (lf 141303419363537) (lf 92369177608216)) (node (lf 1261025489527685140) (lf 6241755149) (lf 3449251) (lf 126455917625396)) (node (lf 88255274414894044026257412) (lf 12617996332616565440534) (lf 3506487) (lf 2064619))) (node (node (lf 7231862348606289805445) (lf 97318390276241) (lf 1612349146651181094) (lf 3285391)) (node (lf 1543675923) (lf 14295801989) (lf 2040037) (lf 12080889908)) (node (lf 120407194820755) (lf 13893165199) (lf 3227927) (lf 1925187)) (node (lf 26940786663461) (lf 1567305453124927564) (lf 3293509) (lf 26940786663461))) (node (node (lf 1122313) (lf 1387141674136010772) (lf 62129722662989) (lf 3449251)) (node (lf 10182981044251920580612) (lf 13960265924) (lf 17181909176) (lf 14228414548)) (node (lf 1318945) (lf 15101206733) (lf 3195173) (lf 136353669906516)) (node (lf 876591) (lf 6510338139) (lf 3342673) (lf 876591)))) (node (node (node (lf 1106053) (lf 15906218125) (lf 1585320401457348640) (lf 3244383)) (node (lf 10268844169) (lf 4094124085) (lf 7449731119) (lf 13087408144)) (node (lf 5838659591) (lf 1925327) (lf 141303889133792) (lf 126455112319016)) (node (lf 1368227) (lf 1531274456545771588) (lf 3457327) (lf 136354743648356))) (node (node (lf 2483200005) (lf 7583703087) (lf 59930162274341) (lf 3539301)) (node (lf 927837191354310790) (lf 811075) (lf 1153054011731837104) (lf 116558433779736)) (node (lf 84122774184073) (lf 15906480325) (lf 3178761) (lf 136351522422836)) (node (lf 1368103) (lf 14430027926) (lf 3350935) (lf 1368103))) (node (node (lf 4764803079) (lf 1080961229026328720) (lf 15973802150) (lf 3408241)) (node (lf 10403094675) (lf 56630687948871) (lf 2072789) (lf 14362591318)) (node (lf 14832328853) (lf 53331750412305) (lf 3375385) (lf 16107724912)) (node (lf 1333088032240467976) (lf 15101305051) (lf 3293511) (lf 1333088032240467976))) (node (node (lf 22541666164741) (lf 20804157462) (lf 13429734148749316948012) (lf 3187075)) (node (lf 14295408787) (lf 13960265864) (lf 17249050845) (lf 15302156388)) (node (lf 6509830161) (lf 123709085556881) (lf 3162407) (lf 126458199326806)) (node (lf 1925293) (lf 6376087639) (lf 3375445) (lf 1925293)))) (node (node (node (lf 1204359) (lf 3154436111) (lf 141302345474257) (lf 3375457)) (node (lf 9731940485) (lf 16980091061) (lf 1080995317913600174) (lf 126453501706256)) (node (lf 87421443301511) (lf 1679437) (lf 3227907) (lf 136350717116456)) (node (lf 29139809902597) (lf 1531274456545656852) (lf 3391797) (lf 131956831289446))) (node (node (lf 10000343173) (lf 7583703085) (lf 13134568224772871192612) (lf 3457383)) (node (lf 114910844559501) (lf 55531042086981) (lf 1007715) (lf 126454038577176)) (node (lf 828746454143238280) (lf 5436465223) (lf 3326217) (lf 14362001475)) (node (lf 6912598055) (lf 8255152219) (lf 3473729) (lf 6912598055))) (node (node (lf 10134560903) (lf 483379) (lf 1925227) (lf 3539313)) (node (lf 29138736029715) (lf 14430101703) (lf 1745077) (lf 16107421808)) (node (lf 990895282853200012) (lf 12396716465226540220432) (lf 3490073) (lf 2064579)) (node (lf 101716705222823) (lf 15101305045) (lf 3244363) (lf 101716705222823))) (node (node (lf 9740061028098481635332) (lf 136901614280857) (lf 139104396091597) (lf 3383707)) (node (lf 117108257235077) (lf 745549) (lf 210014909087838) (lf 16107462768)) (node (lf 15100813471) (lf 16174948497) (lf 3326247) (lf 136353804124246)) (node (lf 1053944579064430754) (lf 123710025195679) (lf 3539285) (lf 1053944579064430754)))) (node (node (node (lf 1597587) (lf 16040452263) (lf 1153045214564941984) (lf 3490145)) (node (lf 13758734477) (lf 21475328048) (lf 1657386792662171728) (lf 136349106503696)) (node (lf 118208171532423) (lf 6241755205) (lf 3318163) (lf 116560312827956)) (node (lf 55528894341157) (lf 1540282755446358086) (lf 3359031) (lf 16108052592))) (node (node (lf 13221601413) (lf 91882494582086001678942224) (lf 61029808365639) (lf 3309933)) (node (lf 7674638256168252850316) (lf 11953940561512599404548) (lf 811059) (lf 136349643374616)) (node (lf 10671579283) (lf 7449731143) (lf 3522835) (lf 15301640259)) (node (lf 127004935774343) (lf 1810525) (lf 3178821) (lf 127004935774343))) (node (node (lf 11208417415) (lf 33538661720085) (lf 1007723) (lf 3252619)) (node (lf 46730922074117) (lf 15503777927) (lf 3080313) (lf 12080930868)) (node (lf 105014032031887) (lf 14027448465) (lf 3178785) (lf 126458065109076)) (node (lf 828755251310133384) (lf 16980353237) (lf 3440973) (lf 828755251310133384))) (node (node (lf 10268778631) (lf 136351858458776) (lf 1957999) (lf 3506559)) (node (lf 7822230218758660702340) (lf 745539) (lf 210014909087838) (lf 2064547)) (node (lf 10805780625) (lf 6107603027) (lf 3457321) (lf 15033262176)) (node (lf 4094009381) (lf 122610245099679) (lf 3473751) (lf 4094009381))))) (node (node (node (node (lf 548871) (lf 11611185293) (lf 53332690051153) (lf 3293533)) (node (lf 10268778629) (lf 12685107355) (lf 7584210991) (lf 92368640737296)) (node (lf 47830433718279) (lf 1794253) (lf 141304157634800) (lf 117659019165736)) (node (lf 417827) (lf 102157552558725185994768402) (lf 3260715) (lf 126459138850916))) (node (node (lf 4630585349) (lf 26941189333009) (lf 106993846205060452603936802) (lf 3375461)) (node (lf 113810124972175) (lf 565315) (lf 141303419363505) (lf 98966247473176)) (node (lf 1261021641035644936) (lf 100344827939109294114897932) (lf 3514795) (lf 12080472116)) (node (lf 6641602578041397330052) (lf 14899929286) (lf 3522871) (lf 136355548954736))) (node (node (lf 1105927) (lf 132503030800529) (lf 1612345298024710182) (lf 3309935)) (node (lf 3422740499) (lf 15369543813) (lf 2040021) (lf 1294403)) (node (lf 981886983952621714) (lf 8781650092566125265038) (lf 3277079) (lf 1597547)) (node (lf 22542605918217) (lf 1567303803656110156) (lf 3342661) (lf 22542605918217))) (node (node (lf 13745036271623) (lf 846777897163456660) (lf 62129722662957) (lf 3473785)) (node (lf 10268876947) (lf 114362498449544) (lf 1007707) (lf 14362632278)) (node (lf 2214797329) (lf 16174948557) (lf 3227941) (lf 16913170516)) (node (lf 10994736881380318609442) (lf 53332690001999) (lf 3162451) (lf 10994736881380318609442)))) (node (node (node (lf 1204357) (lf 1433647) (lf 1585320401457250336) (lf 3293535)) (node (lf 11342585993) (lf 4094074925) (lf 110620845065368920025317422) (lf 116557896908816)) (node (lf 10256777027746147745798) (lf 1794243) (lf 3162371) (lf 11275165736)) (node (lf 1351717) (lf 1531274456545771540) (lf 3178801) (lf 16913301604))) (node (node (lf 4630683653) (lf 3288703017) (lf 1603340847750594628) (lf 3359079)) (node (lf 44533509398537) (lf 1614019) (lf 1085498367919390896) (lf 117657945423896)) (node (lf 6789122479188201341064) (lf 13758931085) (lf 3211529) (lf 16912908340)) (node (lf 3154452519) (lf 122060220711062) (lf 3375425) (lf 3154452519))) (node (node (lf 2617434119) (lf 434227) (lf 130857387475110) (lf 3441009)) (node (lf 10403111059) (lf 56630687883271) (lf 2072757) (lf 15033679968)) (node (lf 846764701211852940) (lf 62128917192781) (lf 3408153) (lf 16643981379)) (node (lf 1333091880732508168) (lf 16980353243) (lf 3342663) (lf 1333091880732508168))) (node (node (lf 22541666230281) (lf 170427658059798) (lf 13429720636300764741676) (lf 3219847)) (node (lf 10268876933) (lf 13960249480) (lf 17249050813) (lf 15436374118)) (node (lf 1297089471455625232) (lf 132505178579089) (lf 3211559) (lf 14362173526)) (node (lf 1433763) (lf 6376054863) (lf 3391829) (lf 1433763)))) (node (node (node (lf 1335431) (lf 7449468967) (lf 141302345375905) (lf 3408225)) (node (lf 11611021453) (lf 16980091053) (lf 1076488969238724782) (lf 9664552976)) (node (lf 118208171548823) (lf 5436448837) (lf 3252619) (lf 16912810024)) (node (lf 55528894308389) (lf 120960574849172) (lf 3473717) (lf 136354877866086))) (node (node (lf 11074084997) (lf 3288670225) (lf 1603340847750348836) (lf 3539303)) (node (lf 114910844690577) (lf 46734412128261) (lf 1007699) (lf 10201423896)) (node (lf 828750302635278472) (lf 6376005711) (lf 3244303) (lf 14362894422)) (node (lf 56628003266567) (lf 6376087635) (lf 3506497) (lf 56628003266567))) (node (node (lf 11208302727) (lf 417811) (lf 893035) (lf 3359091)) (node (lf 46730922074131) (lf 15503843527) (lf 2039929) (lf 16644292728)) (node (lf 990895282450497676) (lf 12396716473473078771728) (lf 3522841) (lf 117661971955796)) (node (lf 101716168335497) (lf 139103322218701) (lf 3260747) (lf 101716168335497))) (node (node (lf 84122371432583) (lf 136901614182553) (lf 132507057627309) (lf 3408255)) (node (lf 12147925125) (lf 647235) (lf 25636585582) (lf 16643981347)) (node (lf 88521357598865) (lf 132506252353681) (lf 3375401) (lf 16913186902)) (node (lf 3288703013) (lf 123710025162959) (lf 3359063) (lf 3288703013)))) (node (node (node (lf 873787397950718084) (lf 12819226767) (lf 9445746397716005126304) (lf 3514795)) (node (lf 918828891648401540) (lf 21475328032) (lf 1657386792662171696) (lf 16912613392)) (node (lf 711652314142883974) (lf 7315497029) (lf 3326211) (lf 117659824472116)) (node (lf 55528357404677) (lf 1540282755446358038) (lf 3408183) (lf 16643981419))) (node (node (lf 11074183301) (lf 97318524493969) (lf 61029808365607) (lf 3342701)) (node (lf 7674638256168252850312) (lf 14295867589) (lf 679987) (lf 16912678936)) (node (lf 12550660251) (lf 7449862223) (lf 3178773) (lf 15302418532)) (node (lf 783718705347707014) (lf 53332555817045) (lf 3195205) (lf 783718705347707014))) (node (node (lf 13355901063) (lf 1387141674136125476) (lf 1941739) (lf 3375481)) (node (lf 46732801155093) (lf 127008023044231) (lf 3080313) (lf 548899)) (node (lf 8191075032088930599054) (lf 132506252353743) (lf 3244321) (lf 14227955796)) (node (lf 828759099802173576) (lf 16980353229) (lf 3178833) (lf 828759099802173576))) (node (node (lf 11342520455) (lf 136351858360472) (lf 7584211047) (lf 3539327)) (node (lf 1237015) (lf 876635) (lf 141304224751857) (lf 98967321215016)) (node (lf 15100813465) (lf 5704933395) (lf 3522857) (lf 15772418144)) (node (lf 7315234853) (lf 122609976598687) (lf 3490135) (lf 7315234853))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eb616683e70739 0x13e23d7c37b073d 0x19c431447b1896e 0x1ed606f82608f67) (w 0x19d42fb47b7849e 0x1eee33a859c8f73 0x93c092826d0a9a 0x9aa3dfc0df0f7b)) (q (w 0x16140d181e7035e 0x145428885170ac6 0x4923e0c00b0a1e 0x11fc27b47c38212) (w 0x56414381468f8b 0x1ee42a6414782a2 0x13e425c826c850f 0x149c33c85a50f8f))) (q (q (w 0x1f262fd85ff0a4a 0x9b23e5c4bf073d 0x19d433947cd849e 0x44408a801e8f9f) (w 0xfdc16a83a88fa3 0x13f625a84fc8fa7 0x1d8c3b384710eb5 0x1f5e26787aa8fab)) (q (w 0x109422147d98992 0x19cc33a865e8fb7 0x137a3efc4dd0fbb 0x18643f0c5250cc6) (w 0x1f8e33a85ec8c33 0x13f422147e58bee 0x1f9e33885b089fb 0x18523f4c66f0ba5)))) (q (q (q (w 0x1fb633987eb8cea 0x195c26047ef881e 0x19cc27c46578a56 0x194c2fe47f18a56) (w 0x1eec2c947f38c6a 0x1fde33885ee8feb 0x11423f5c7eb0bed 0x187c30e47f985b2)) (q (w 0x103c3fdc5b70c3b 0x1f9e3f385948ffb 0x98a3ffc2d90759 0x20062f985270b32) (w 0x13d2401c3f90755 0x198426f4805896e 0x20262f788078a46 0x20361bd880b8722))) (q (q (w 0x16ba407c2db0751 0x1f842d948118cea 0x156a409c2a10fc3 0x16bc150455b8cde) (w 0x16ba40ac6730a56 0xa8413588178f76 0x98c40385949033 0x8541354807849e)) (q (w 0x206e15f8396842b 0x9aa40ec17102bd 0xdc4211481f8b3a 0x208e12782629043) (w 0x209626484c30e5d 0x1522413c4b909ed 0x13343b2451d8a3a 0x13343ea45498986))))) (q (q (q (q (w 0x133438e47d589e6 0x18442ec4829899e 0x20ae0f383010b12 0x133c416c4c30e59) (w 0x20c616d801e905f 0x162e0f385210b15 0x20ce2ca86710cc1 0x10ca41ac7b10739)) (q (w 0x5c43614837897a 0x1c1c139871e9073 0x20f60b881309077 0x13ea2a2c65d0a89) (w 0x5c436b483f88fe 0xbac19482ec9083 0x152e290854a8653 0x7a421c6710b29))) (q (q (w 0x13ca3a8c6f90ea2 0x211e1ef884588ea 0x21262f9861f0b31 0x93c425c8010721) (w 0x18ac32985f0909b 0x19ca2f8c4330722 0x205427d48119022 0x17ce30f85f2902b)) (q (w 0x1b3a418c2b11061 0x13ca427c17f02e2 0x1994331485188c6 0x198242ac5b310a7) (w 0xfe41d448578fee 0x18be33a862e90b3 0x13e242dc4e709f1 0xf5c20c485d8972)))) (q (q (q (w 0x218625f839090bf 0x77a2c4c58903cd 0x50c1dd4863837a 0x219623e84fa8287) (w 0x7a433c7b1073d 0x44c364c6c10d92 0x1b32434c1170232 0x21a437387370fa2)) (q (w 0x1b943e886ca90d3 0x205c14f47d18e66 0x21b62d8829e90d7 0x165613085950a46) (w 0x234098486f849e 0x207e295881e90e3 0x4e2435c86b04d5 0xfa41ce487381de))) (q (q (w 0x17de29585f710eb 0x123c18087e90c81 0x19e42ff883490ef 0x16842d285250a4e) (w 0x17ea292c3e904d6 0xe7433c85278cca 0x149425c84bf09f2 0x19942d0452587d2)) (q (w 0x13e413585a18cf2 0x20d632e85148bf7 0x15ea43cc00b0b0a 0x20d42ea457b8cca) (w 0x73241ac3010016 0x93c12f487b8062 0x21fe32e85d490fb 0xeea440c16d0821)))))) (q (q (q (q (q (w 0x9aa441c141079e 0x93c1354885897a 0xa4c14b81f4910f 0xa5e0cb84328527) (w 0x58c0af82890531 0xa26290851e82c7 0x18a41c684bb085d 0x102a28fc5230bde)) (q (w 0x187c2ff45218c3a 0x72a2f7c5a50a47 0x65c21b4629832e 0x222e1bd839c9113) (w 0x2236295859d110d 0x9ba447c2390541 0x14a42ab48918bde 0x224e0b582a08aaf))) (q (q (w 0x145628b85150015 0x98c28bc4bf071d 0x223e0b5888e912b 0x15fa44bc3e90d99) (w 0x14a42d3457f8a52 0x226606f88228b4f 0x79a294c5290b35 0x16140f3459b90f2)) (q (w 0x17562ea83008b0b 0x18a2328c6530ca1 0x5cc06046298472 0x226e06f826290f3) (w 0x19cc44ec85d04d5 0xa82295c52b0b3a 0x1fdc2a7489f8b66 0x1444287800a9143)))) (q (q (q (w 0x20940cb878e8a1f 0x194c2be4511898a 0xe822a9c5530afb 0xdec08487c3050e) (w 0x22961bd88749147 0x492453c8910741 0x1542454c38f1142 0x4942d985518cca)) (q (w 0x22b61a482ee9157 0x54a457c0db0255 0x19b42ac48b1827a 0xe8c3f5840e8ab3) (w 0x1fee3fd84108fd7 0x15da459c1710db1 0x1676314859d0cea 0x221a33ac14102a5))) (q (q (w 0x22942ff861f0b4a 0x22d613b84e48bff 0xb2c0d685ff0eed 0x130c2638767104a) (w 0x45c36c45ff85b2 0xc043f4860a916f 0x9dc04881388fd3 0x22ee11b82a29173)) (q (w 0x106a45ec3f90835 0x12f421848bf8682 0x199433c48c184c6 0x23161f983a69187) (w 0x1f963d787e5071d 0x20aa2dfc66f0b7d 0x111a463c4890916 0x199432748c98976))))) (q (q (q (q (w 0x232e23f84428c9f 0x108a466c4b50885 0x18ca467c3d706ca 0x1f8c33948c39186) (w 0x18d632986348ce7 0x10723f1c3d90845 0x21ca468c3f3079a 0x194c31548d3810e)) (q (w 0x232646483a08c57 0xe7c46ac7b90cbd 0xe3a46bc37b09b2 0xdec42bc4d910ae) (w 0x236e02c845091b3 0x2a46ec8d509b1 0x28c05f42898512 0x2386212844491bf))) (q (q (w 0x198a471c65f09b1 0x16ec2dc464f8c9e 0x198e21284468b73 0x18ca1a3c0a7068d) (w 0xf8420e46338cca 0x1f961bd87e48ccb 0xaf4180887f0b81 0xec10381a890ff)) (q (w 0x118424b403b8316 0xb2615782c88353 0x7020dfc18d037d 0x118424a41c1831a) (w 0x11ee22f847a892b 0x6aa0d3c18b034d 0x130c28841ab8316 0x11be22b846e892f)))) (q (q (q (w 0x11aa236c45708d9 0x6140dd446b88ae 0xe1e15583868377 0xb4215ec2a70579) (w 0xaa416942d18552 0xaee15382ba85a7 0x109a247c459091d 0x60c0d1442788b6)) (q (w 0x6960c181a48347 0x231a288c07f10c5 0x60c3e0486388b2 0x146e28d800a8f83) (w 0x2a289c5130015 0x14ec064400b8a32 0x32629e80c88a33 0x79a29dc58103cd))) (q (q (w 0x161c0f3453d8b06 0x8662c6821883cf 0xc022c0c5d10601 0x175c18045838ba6) (w 0x16362ec83008b0f 0xc9a180c5db0601 0x17a41c343278bba 0x174e2f583868ba3)) (q (w 0x109a1c3c5e7070d 0x189421345d78c46 0x176632c84c0884f 0x1462260c65b0981) (w 0x19c42ec45198ce2 0x86632982188bb3 0x14e22aac61f0aa9 0x16ec06445398b76))))))) (q (q (q (q (q (q (w 0x15b6336856c8193 0x160229dc66d0a75 0x19b41c345818cda 0x15963378564870f) (w 0x144a2ddc66f0c75 0x19bc29e45138cde 0x160e33785828a7b 0x159a298c65d0a61)) (q (w 0x19742b845678cba 0x170632e85c08ae3 0x17422e5c65d0b95 0x19742eb45d18cba) (w 0x170e32285c28baf 0x79a005c6450015 0x19142c341e78c8a 0x14ce30885328b0f))) (q (q (w 0x17322e2c6110b89 0x18442f145cd8c22 0x177630886068bb7 0x146a2f1c6110c1d) (w 0x18442c6451b8c22 0x15ae2d6856a8b1b 0x14d22bac5ad0ae9 0x16b42a045358b5a)) (q (w 0x16ae2d685aa8a83 0x7a2d6c749003d 0xabc00f43098612 0x179e3a3801e855f) (w 0x7a152c2a5003d 0xc1400f42b18562 0xc3e187801e860b 0x7a2f4c703003d)))) (q (q (q (w 0x1ccc00f45eb8e7e 0x183e3aa801e8c0f 0x7a308c74d003d 0x1d0400f461f8e6e) (w 0x1896355801e8c47 0x7a31dc73b003d 0x1a3400f46458e36 0x7600e8312803f)) (q (w 0xc4a329c6e30625 0x6418940138026 0xc4e37986528033 0x179a2d6c6f30b59) (w 0x1b8415245e78de2 0x109e0c48426854b 0x17a22ebc1890bad 0x1bb42f545e98db6))) (q (q (w 0x181e37286068bd7 0x1842307c6fd0c1d 0x1b9c30f46118dea 0x188e37786228c3f) (w 0x18ea312c6a30c49 0x1b74322463b8dd2 0x7e342801e8c8b 0xa8a329c1971181)) (q (w 0x20dc12f46598fc2 0x9442cd465b832e 0x1ecc32d459b84a6 0x743a8465b9086) (w 0x19763d080130032 0x14440ee82030355 0x20cc1304203837a 0x19b6127851189b6))))) (q (q (q (q (w 0x19be26e8855053d 0x19c6395847f0e49 0x1062342c23b1025 0x1f243d7435f86be) (w 0x136432784a28d1b 0x2641b480c08c9f 0x1b8e2de82ba8d57 0x562381c5b90541)) (q (w 0xdf441a471b8076 0x2184130473386fe 0x223a39bc8430fee 0x138e271866b0b72) (w 0x114a39dc1010a29 0xf9442d473f85b2 0xd2c1a783008e83 0x1d26232849c8e8f))) (q (q (w 0xa423a6c1b311c1 0x127a3aac53b0b52 0x220a3f0c45708b2 0x46c068483387fa) (w 0x11ba068c0eb027a 0xa22237c58d0c7a 0x4a406e80d7020a 0x35c09248378256)) (q (w 0x1a414448558202 0x20de42a883700da 0xf943a087ed0819 0x95c13647ed877e) (w 0xe32441c10110ab 0xf94206488f877e 0x1ec41c748c1877e 0x185c30a87f70f9e)))) (q (q (q (w 0x12fc13648c7881a 0x10c40cc82ba91cb 0x180c1e348e7885e 0x3fc3e348e98b02) (w 0x23ae1d383ad07c2 0x23b61ff83fd0cb9 0x1e5c465c4251195 0x9aa477c2cb05b2)) (q (w 0xf0441548f18972 0x13e4205848509d2 0x9ba479c74109f6 0x20c06048f58362) (w 0x1e446f48f7812a 0x4c1ae80c091bf 0x104247cc0950106 0x10c437548fb869e))) (q (q (w 0x1cea0c1c1830312 0x4744074189820a 0x1cee3e787c68dd7 0x1f1e31086150b4e) (w 0x138433585b91125 0x23f612a85d8901f 0x99a47fc3ff0751 0x4743a8427f84fe)) (q (w 0x138c3d5411d8236 0x84c27b44e3899e 0xaac153838c9203 0x614027850e9207) (w 0x35c2168129039a 0xe3c1c6806f01ba 0x16042ed837d06aa 0xcdc23686390c7a)))))) (q (q (q (q (q (w 0x240c208840d0636 0x155c0fd816b08ae 0x19843fb866b0afe 0x241627086690c3a) (w 0x241e22e845909ed 0x19ac2ab88370bc9 0x20dc11b8354906f 0x1ecc0c187f71206)) (q (w 0x1984482851f056a 0x5ac208840d066e 0x1384334861d09c6 0x160431c846c8a3f) (w 0x24160fd883788ae 0x23c610888f11201 0x12d4212848f09e9 0xd542c085de9213))) (q (q (w 0x160c15688e68bbf 0x242e1aa85e10b7e 0x11b2486c2d9074d 0x954135490f83f6) (w 0x18e4219853b038a 0x11b436f82a7055a 0x19ac2d38457106e 0x171a488c6610f66)) (q (w 0xa9c01782bb0512 0xab40cc88348577 0xaec217843708b6 0x1ecc08289110306) (w 0x4a41f280c50cc2 0x8c411383510256 0x116c473418380de 0x16fc2dd890f1216)))) (q (q (q (w 0x9aa113c3550bc2 0x10bc21b84bd038a 0x169c11383170636 0x138433087b30cd6) (w 0x19ac2ab83e50306 0x147c271833709c2 0x18740b5840d0822 0x10c20c1c4e10cd2)) (q (w 0x123c27b422788b6 0x147e25e84468463 0x111a2ddc21104e1 0x84447045bf80a2) (w 0x37409545c78426 0x18ac33345e180da 0x109426f8431106b 0xe5415a87329217))) (q (q (w 0x110a489c903071e 0x16fa19fc33b067e 0x155c33545bf809e 0x245e212842e922b) (w 0xd5617c82f506a9 0x246618e8323086d 0x145430280d7078d 0x10ba1e3c5d50b0e)) (q (w 0x2412473c8e70716 0x190411849058646 0x242c25a845b0b06 0x19843d989190862) (w 0x8c6270865f0f9e 0x242e22e845909e9 0x9fc48dc28b053d 0x63c0e4812b01a6))))) (q (q (q (q (w 0x155c2dc81c30242 0x2476270816b0cd6 0x13e248fc7411209 0x1ecc48f8431096a) (w 0x138432f87cf0cc2 0x248619c84fa923f 0x138432f87cf123e 0x239a48ec40f123a)) (q (w 0x13a427b848f084a 0x175441586410b82 0x13543b345c18b06 0x4ac2e083c111cf) (w 0xfac48282310392 0x1ecc33585570766 0x138432f87cf0cc2 0x1e8c117822502d6))) (q (q (w 0x13a427c42318df6 0x133c118891c8b83 0x19a430e818309c6 0x10ba0c1c16b09c2) (w 0xab417982fd1222 0x8bc0c182f7054e 0x138433087b3044a 0xc8c217418389c6)) (q (w 0xbde48a84e08463 0x16fa271c2d90895 0xce427a4905884a 0x89a488c3eb081e) (w 0x10c157422788ae 0x60c267878e8087 0x247601681cc8307 0x239a0c1c1831025)))) (q (q (q (w 0xbdc09248e7899e 0x4ac2a981d085ef 0x60e0b581828aa7 0x10a38dc71b04fd) (w 0x1c0c33540438316 0x247e1f083a88e07 0xfac27c49238596 0x249e27484f6924b)) (q (w 0x24a626f86350ccd 0x123a495c01d0561 0x8bc2c4492d8c92 0x6430f492f844a) (w 0x24c63b8801d0026 0x1f5a499c5c11055 0x1eec39d41838306 0x1f5e15085af0e77))) (q (q (w 0x10943a6833d088d 0xb6417649358366 0xd6c1b3865c926f 0x24ee19b840c9273) (w 0x163249ec5a70c6d 0x175249fc3eb07ca 0x223a4a0c3eb07ca 0x207c2bb488f86fa)) (q (w 0x22763e7889c903f 0x24aa4a1c67f09f5 0x9b2495c2d505b6 0xbba4a2c5af0f76) (w 0x25261b489478586 0xbb24a5c2d90751 0xb24175494d86ba 0x8740df494f8652)))))))) (q (q (q (q (q (q (q (w 0x227a10ec4510896 0x1f1c20745518aa2 0x20c4a447c781fe 0xbb401c82e48107) (w 0x227e16482e48073 0xb4202ac05505cd 0x25261f589410b96 0x2f20c1c4c90305)) (q (w 0xa8205ec243014a 0x240c39842438b8e 0x254e1db85d892a3 0xb4219fc33f081d) (w 0x24ec208495580a6 0x255e0da826a9277 0x146c0c481b904dd 0x110a4acc5890b0a))) (q (q (w 0xce619f8339066a 0x240a151c2330545 0x3741ca433f9012 0x1864206495b8572) (w 0x257630e86688c33 0xfec4afc3590841 0x57c10f80aa92c3 0xc2c1fa80ab82c2)) (q (w 0xc2e328849c82bf 0x200a24ec6510941 0x15c46d4963822e 0x18543dc839e80af) (w 0x45409b48db881a 0x259e1f086ea92cb 0x16f628785bd0579 0xcf424384e91055)))) (q (q (q (w 0x1f3c1ce84fb09f2 0x17fc22649698f72 0x1fcc221496b8896 0x118c18547f38746) (w 0x25b61b884b28617 0x10824b7c4250861 0xedc1c7497186e2 0x4241d043b78766)) (q (w 0x13624bac8dd12e7 0x20241c64977906a 0xaac06f880a9013 0x1eec32f4979854e) (w 0x9b44bec4dd12f7 0x9824c0c24f12ff 0x5043634983849e 0x261e08b86c6930b))) (q (q (w 0x1f22439c08510e5 0x5fc20e47c987d2 0x262e42482609313 0x263626e85f70cbd) (w 0x263e15382ab1015 0xe5a4c8c3710831 0x1cf207cc0f9058a 0x20d42174993885e)) (q (w 0xddc20f483589b6 0xb5c22549958a06 0xaac154898c932f 0x43c2a28584931b) (w 0x1d0c36f8981051a 0x1d522a2c009000e 0x23c42a287430dbe 0x7e432f87cf0b4e))))) (q (q (q (q (w 0x19ac2dc829f1026 0x23f22a2c12109ba 0x23f615682ab0506 0x19ac2dc829f0a8a) (w 0x4c22a2c4dd0cc2 0xa94040c0ef0102 0x5940b6868b027a 0x1ce43638545022e)) (q (w 0x266639c898d0e6a 0x51a45fc3f7117d 0x1d1415280130136 0x202e069880a828f) (w 0x1f4c20d83650025 0x106a4cdc11707f2 0x51a4cec3f706b2 0x1d14152899b01de))) (q (q (w 0xfe43634147933a 0x741b2841b1337 0x5fc3a2899d028e 0x26760bc86c6828f) (w 0x267e15582a90741 0x34c07a880d0e61 0x3fc15380870262 0x51c39a899d133e)) (q (w 0xa920a3c9851332 0x23743638147027a 0x7400982a4828f 0xcfe1de833e91bb) (w 0x51c19f83d50e61 0x21c09841479332 0xab41538296867f 0x26660488134930b)))) (q (q (q (w 0x3fc4c383a10e69 0x227a4cec2ab0552 0xdc423a889f8072 0xdc420d496d92da) (w 0x1c624d0c3f902ea 0x268e3988979099e 0x51c4d2c4cd0d52 0x7e43aa41478ea6)) (q (w 0x23f614f88f111fa 0x16e42d387cf1026 0x137433586610cbe 0x5ac3a186df12f2) (w 0x26a60b886c6934f 0x3bc0ac80330261 0x51c261874e9357 0x26b6294862c828f))) (q (q (w 0xa7a438c17710e1 0x8dc15049af928a 0x26ce16c83289363 0xe920a3c1470ea5) (w 0x26d615582a90212 0xeaa4cdc99b0e69 0x4da4dbc3a700be 0x91c0ed49b980fa)) (q (w 0x26f626187529377 0x1d4a02ec05d0759 0x17422849bf8a02 0x270e0ba841c9383) (w 0x1d3a292c1b30a49 0x25fa4e2c9bd131a 0x269c3a7497f8972 0x14224d3c6a9137a)))))) (q (q (q (q (q (w 0x1cc44de8405099a 0x34c09849a7934e 0x137433087f70722 0x1dc2668731138f) (w 0x15140b2816d0d16 0x1d3c15382ab0a12 0x151639a8119080a 0x271e15382ab138d)) (q (w 0x51c4e28545134d 0x13343a94545937a 0x4cc03d827a934f 0x51c14a814b138e) (w 0x19843fb839101a6 0xa9c4de874f09ba 0x132c4c949c58556 0x13cc23182ad054e))) (q (q (w 0x1ecc0a38119138a 0x19843fb8903077a 0x1d4c4de874f09ba 0x15162a289a70e62) (w 0x1d3c2a2898d0e69 0x13344d14545937a 0x151435489038ea6 0xe722a2c9bd0e9e)) (q (w 0x137432f87b90cca 0x5fc1ed82ab0552 0x26f43a785450e72 0x264e11d829c8ccb) (w 0x6ec12e88f10539 0x1cf44c288cb0866 0x150407188870996 0xf1430186090ada)))) (q (q (q (w 0x1ecc31787cf12a2 0x197c2dc85a70fee 0x20343a5866b0cc2 0xaa4332850309ba) (w 0xa9c0048007000a 0x1ce417e82f3055a 0x1d3c1c481210a8a 0x1f40984005937a)) (q (w 0x3cc3638115000f 0x51c0bf80050e62 0x1aa2002c5450e72 0xaac154800512ea) (w 0xa82002c9bd0e9e 0x263a186df11fa 0xbce4de89a50e9d 0x4641d68059138d))) (q (q (w 0xbcc0bf84cd0e62 0x1d3c0a380050e6a 0x162a28739137a 0x1d4a02cc3f90dd5) (w 0x23544cf4005800a 0xd9420d414789ba 0xbf60ba86c685e7 0xdc421185030ea5)) (q (w 0x15160bf84228a83 0x1b1a2b6c01911b9 0x1d142b6466587f6 0x1b7e1fa86c68adb) (w 0xeea3a1c3fb0835 0x263c39848d587e6 0x4c246ec0d309aa 0xa540a948fd933a))))) (q (q (q (q (w 0x23743a982fd07b6 0xaac40548dd800a 0xe42405c731054e 0x5fc2a0498b9316) (w 0x19843fb8951077a 0x1c644bc84dd0d52 0x23f22a0c8dd0e62 0x15b2019c09f0066)) (q (w 0xe7439a83f307ee 0xcc1b9841b07c2 0x1a2a019c2ab0552 0xa2c01980991326) (w 0x5fc0a881530416 0x1fdc3dc8951077a 0x198432f86a90b72 0x1426e89790cd6))) (q (q (w 0x237440587310e32 0x1d4c26685410e96 0x150604882ec8067 0x15161ec89bf0a89) (w 0x1a2e1de83d112a1 0x1fdc34582fd0845 0x151435489b50bf2 0x15164df83e11336)) (q (w 0x1a2e1ec81750835 0xcc3a785450d8e 0x1b1e08487cc8a8b 0x199636f86650ad9) (w 0x151433282fd0841 0xce019874f137e 0xeea17ec2d90439 0xd642b64545879a)))) (q (q (q (w 0x1b7c00285448adb 0xcc1b280330ada 0x15b62d389428067 0x199616c89c10439) (w 0x13ea36fc0f10265 0x26406047ef8fde 0x1f3c004436f86de 0x198432f85b90b4e)) (q (w 0x1d3a004c4dd0cd6 0x1ce2405c9bd1206 0x1d3c019c033131a 0xf743a948dd937a) (w 0x240e4c3813091fb 0xef447e88090e61 0x26f43a782a70556 0x6fe0df844c9013))) (q (q (w 0x240c40589a90d51 0x1cc41c880d30122 0x1ecc4c28701099a 0xaac26d86610fee) (w 0x1d4c40586a9054e 0x26f43a788dd0e6a 0x54c0b2800891bb 0x1aa4002829501e2)) (q (w 0x1c643a988091016 0x1cf44de874f11ba 0xbba002c7530996 0x5fc099400986e2) (w 0x1cf604881368d53 0x181a404c7cb04dd 0x1d8400c8013003a 0x39c07786069017))))))) (q (q (q (q (q (q (w 0xd1e1ae834691bb 0x23f606c80e10511 0x4c00c801d0c49 0xf2c46a49038d72) (w 0xd641b2801891ab 0x1f2e3e5826c9287 0x982142c28503e9 0x45441e459b8b36)) (q (w 0x43447a81a2907b 0x16242c2851b0ace 0x9bc02983a08acf 0x19ac32f85a70f72) (w 0xcd41694951821a 0x26161f4886692f3 0x245626e89150255 0xe7a4c3c4630861))) (q (q (w 0x25f41354805900a 0x6160c38185131b 0x61e26f897b04dd 0x1bda448c891073d) (w 0x168427b4185830a 0x263e0bf88208def 0x4ba428c28b10a1 0xf0447d49938122)) (q (w 0x2236446857691f7 0x17624cdc0910261 0xc64251499d89ce 0xd24207499f8646) (w 0x2126424838e9347 0x6160c284c30df5 0x221a37dc1130ffd 0xdac259497d92fa)))) (q (q (q (w 0xab421349a588ea 0xab615685d6884f 0x11ba101c00d0405 0x140c4b6446f88ae) (w 0x80e03f82028baf 0x25b61758041129d 0x269e38a808f0d39 0xcbe195832f02a9)) (q (w 0x26a61df83c10601 0x25dc14bc425052d 0x137c39b866092ef 0x26f62d38886936b) (w 0x207c0e549bf8366 0x146a2e3c1b30b8e 0x9bc01785bf018a 0x1ecc3dd82630866))) (q (q (w 0x93c2bc85771086 0x6cc0cb8425000a 0x126c4874579830a 0x18b42198431063e) (w 0x18e42bc81cb137e 0x10940d985890a76 0x11640cb824f0b8e 0x13022bcc1850e9a)) (q (w 0x20da1c2c4eb070a 0xdf437145c7863e 0x13ac1c284c10a1e 0x126c0fd85790b8e) (w 0x18b42198431063e 0x1d3449a8005137e 0x111c0e6804d0396 0x7ee0c284250366))))) (q (q (q (q (w 0x16f21c2c1a104c5 0x13fc272449b830a 0x1eec3dc88088983 0x98c4d684328af3) (w 0x49414387ae8b7b 0xa06140826a850f 0x84c2e3c8850889 0x202608481268dc7)) (q (w 0x207e26c895d0821 0x9ba442c465085d 0x38a487c10b04ae 0x38e0c2850f0a7e) (w 0x69249ac2731325 0x15e432f41a583ee 0x11b22bcc10909b6 0x12ec219842f03fe))) (q (q (w 0x42c08680e292bb 0x85c25049938212 0x1ecc32949ad8422 0xa8e0b382a29383) (w 0x251612789450539 0x54c10f820b0509 0x82e0b0881d02a2 0x9b4135804f021d)) (q (w 0xa1608d83aa843f 0x119c41549c587f2 0x6142198431063e 0x231616c88c4938f) (w 0x272627383ed09e9 0xb4a4bfc97f09ed 0xadc1c849cb8b9e 0x1ed612887b4939b)))) (q (q (q (w 0x273e20783190819 0x23ca431c18510c5 0x61428748f3830a 0x2e0c2800a8a1f) (w 0x1cca289c1850a25 0x6141444733830a 0x14560c285148513 0x162228dc1850a35)) (q (w 0x6142c54589830a 0x16160c285848b17 0x14f229dc1850a75 0x6140f3453d830a) (w 0x244e0c2891283cf 0x20aa499c1851265 0x614497482b830a 0x1d560c28754925f))) (q (q (w 0xaea1e3c185078d 0x6140c442bb830a 0x25660c289588313 0x166a4b4c18512d1) (w 0x61447e459b830a 0x6160c2856691fb 0x159e07380ef0ea1 0x274628d85730375)) (q (w 0x20aa4e9c51b0b11 0x1652119c5df0466 0x143c29649d581be 0xe140cb89d780e6) (w 0x146c2b449d984c6 0x72401289db8346 0x72606f889b13b2 0x13ea4ecc3ef09f5)))))) (q (q (q (q (q (w 0x42414349dd87d2 0x4c00c863a93bf 0xc024f0c77f003a 0x14419a89e38512) (w 0x102c01782b5018a 0xe3c1c6839d0f5e 0x19f43fb85270c3a 0xfa41bd86770cf2)) (q (w 0x122c37b888693cb 0x65c13146f7836a 0x77c01b81d893cf 0x98401689da83bf) (w 0x97421b49db84be 0x6f416f845093d3 0x27b606280e293d7 0xf8e1f383e30ba9))) (q (q (w 0xe5a109c213091d 0x225207ac2c501ea 0x19ac33085290fee 0x4bc0698822912b) (w 0x9b444380ff038e 0xb4a4f7c065049e 0x26024f8c5d50b96 0x39c09949f381fe)) (q (w 0x4dc065813893eb 0x27e60d9888693ef 0x15e24fdc10d13c5 0x45c36945798366) (w 0x27fe16588ca93fb 0x15de2bb87bb13f1 0x28060cb81b30396 0x272a501c2cb089d)))) (q (q (q (w 0x13343d249cb8512 0x9bc25f8972940b 0x197c2d387b904df 0xb2c08484dd0cd6) (w 0x1dc4226844b035a 0xe7a503c46109c6 0x140c3d24a098216 0x117c1bbc3770956)) (q (w 0x7b4124824b08c2 0x16c0b14a0b83e2 0x1184225405b80be 0x7c40b9805a941b) (w 0x1f5c08486b880b7 0x283e111816502ee 0x10602080cd0561 0xfa40b581090fad))) (q (q (w 0xfa43e483a28faf 0x58402088708747 0x23417783a301fe 0xdd450787d70d72) (w 0xfa420086d300b6 0xc4418686f30732 0x92c505877f0446 0x283416581ed0492)) (q (w 0x16e0f881f30532 0x16c3b882df037d 0x16e50681f108c2 0x4c407780e70561) (w 0x88c14e41bf82fa 0x197c2d3889c861b 0xe8e26e83118cd6 0x112c06680f70561))))) (q (q (q (q (w 0x3fc13386d302c2 0xa84138828b02ca 0x7540e98299053a 0x1bcc23081ad037a) (w 0x16c11181f303e2 0x16e33585a70b72 0x169c08488e512e5 0x74e32f87b90cd6)) (q (w 0x16e230805b0899 0x118444381ad0899 0x16c33587290b4e 0x130c3d2405b89ba) (w 0x16c0f9c7a103ab 0xf841d181f280b7 0x1184226805b035a 0x99e26587a480b7))) (q (q (w 0xd2425484a30f39 0x6dc47043a38446 0x20ac39988370906 0x6de1be874508aa) (w 0x1dfc28187c50f39 0xc8c27981b7124a 0xe441ca84b7077a 0x10cc217825d0342)) (q (w 0x19843d987f708be 0x137432f87cf0c5e 0xa2c02d8793084a 0x1d843d2828d051e) (w 0x23c17741b7940a 0x13cc281824d06e6 0x117c0f881ed07b6 0x271c1df88948803)))) (q (q (q (w 0x564240848301a6 0x2dc05a84a1085a 0x23c17783490746 0x7c40f6879d049a) (w 0x1ecc111874508aa 0x137433386510cc2 0xacc02d8793084a 0xb2c4318442816b)) (q (w 0x1a64172816d1182 0x13cc05a82470952 0x197c317874508be 0x109426e86690c3a) (w 0xad4159805b0f26 0x1a641a48880816b 0x117c23082470956 0x23c4ff82ea816f))) (q (q (w 0x13b405b879d049a 0x7c40f680b5077a 0x19a430e865f0c5e 0xacc02d879309ba) (w 0x6dc15984010efe 0xa3450287a50ec2 0x99c3c4828b051e 0x19ac2dc8223053a)) (q (w 0x134c3c440b589ba 0x6de1cd8270816f 0x133c3d2424d8cc6 0x2d41d1c72904cf) (w 0x7f41008430816b 0xa34147858a83fb 0xa72200c9a90403 0x2d40f9442d8fce))))))))) (q (q (q (q (q (q (q (q (w 0x7ce04682ec816b 0x1e2450084c90e51 0x1c4402d87930446 0x2502217c0b5098a) (w 0x147c13544818a2a 0x18bc33585a70366 0xddc3bf44a98cbe 0x92c124845f08c2)) (q (w 0xdde05a81f103da 0x16c3c984a90e21 0x224c35c405b816a 0x16e402d82cb03e6) (w 0x88c1ba84db0cd6 0x7c40f6824b0492 0xddc21787a1016a 0xb3c08688c880b7))) (q (q (w 0x6cc1268578816b 0x197c317866b0b4e 0xc442d381b683db 0x6de0d9866b0952) (w 0x18402e41f189c2 0x1862c5864880bb 0x20aa124c08b0d31 0xeaa125c46708ca)) (q (w 0x65c12f424d822e 0x10be0c4858486ef 0x22f228fc1010249 0xae4219457987aa) (w 0xfbc18041998332 0x12c61b884b08cc7 0x1ca41e38905016d 0x1d1422a80df01ba)))) (q (q (q (w 0x4ac26687610782 0x19ac2ab87a50252 0x138c3c9865f0c5e 0x147c28a40b788c2) (w 0x1d1422a8941078e 0x1e2228fc3eb0766 0xc8c3b084d1122e 0x19c28f83c1063a)) (q (w 0x138c3c980b700d6 0xecc1f583e90ee2 0xdd440f840f0d32 0x117c23084af0692) (w 0x1ecc335855700b6 0x1384334861d0cc2 0x1dfc0b581d50f42 0x12b43ce87a50a06))) (q (q (w 0x16c22f84610f3a 0x37c4da40b78d72 0xcdc24284a08a3f 0x1bce1b9841a866f) (w 0x1d1a3ebc4cf0e51 0x41c14447e78b16 0xd2c415481f8206 0x225614787d69103)) (q (w 0x1f3c41f8a070f25 0x2dc35c84e10cbe 0x1f5a44ec1d50f42 0x18141e247d781be) (w 0x232618e85878b0e 0xa6c28f48e58676 0xc64191831d0946 0x147e26c86670ca2))))) (q (q (q (q (w 0x249c11a822d0b11 0x17742c08485066e 0x115428f83c50c06 0x197c3e780b70e8a) (w 0x1fdc1db86670ca2 0x1f5c44e84d90cc2 0x133c39481d50f42 0x1f0228fc7a50d72)) (q (w 0x225414684851226 0x144427b804f0062 0x1ca4135826d1136 0xe5426784bf096e) (w 0x1154441851f071e 0x169c3eb80b70e8a 0x19843fb866b0a52 0x1e9426c865f0f9e))) (q (q (w 0x14460ea87a10d72 0x133c394824f0391 0xa7c1508685112a 0x14a42dc80b70e8a) (w 0x49409581050202 0x136433585570fae 0x144435c81d50f42 0x13343b045118f4a)) (q (w 0x14463d285110a3f 0x1efc095804f0391 0x1ca406f824f110e 0x220c11a84cf0d0a) (w 0x16e43a2816b0542 0x19ac29485570b4e 0x1e8405b86b909c2 0x2de28887a503aa)))) (q (q (q (w 0x424026804b04dd 0x1e9405b851e8393 0x9be1b9841e816f 0x14460dd853d0add) (w 0x5d4369451f890e 0x1f5e46687c48d73 0x27f405b489d88fe 0x12c628184b0919b)) (q (w 0x1e9402d845f08c2 0x27f627487c4936b 0xf6c458c0e71161 0x4c24ffc0b70516) (w 0xa74069823b0492 0x3fc2dc80b70cda 0x136c33585a704da 0x92612781d50f42))) (q (q (w 0x180c2ec84e70789 0x2034287842b063a 0x34c1c2880711b2 0x132c03d883d0f12) (w 0xdec1ed89ab0b5a 0xa2c50289ff0ec2 0x198405b87450492 0x1e7435c87a50a52)) (q (w 0x43407f86d3136a 0x19ac2d3826d0216 0x93c0ea87a109b6 0x20363bf82670e52) (w 0xa340ca81970f81 0x27bc14e81d1112a 0x2034388827b0472 0x93c136810d0216)))))) (q (q (q (q (q (w 0x11544da879d0d72 0x169c2dc80b70e8a 0x136c33585290afe 0x1e843bf82670e52) (w 0x1e72406c7a503aa 0x147c27d44b18962 0xb2c1f088cb0a3f 0x132c47583ab0f12)) (q (w 0x70c1248895051a 0x197c3e7862f08aa 0x93c136804f01fe 0x136c33585a7110e) (w 0x99c39481d50f42 0x1cfc3c942498d72 0x1184124871113f2 0x19ac2d38887035a))) (q (q (w 0x1ca40ea87a109b6 0x20343b884b104ce 0x16c22f84610f4a 0x6b413842498efe) (w 0x103c0b686988963 0x1a66124834906ea 0x1d844b4834f11e5 0xa742438a05051e)) (q (w 0x11543d884fb0e82 0x1f3c12483e90e8a 0x187433585b90472 0x197c13387290cd2) (w 0x1c440ea87a109c2 0x118434c84ae8d73 0x19a430e805b08be 0xfa40ea87a109c2)))) (q (q (q (w 0x117e35c879d0492 0x97a230c4b50889 0x14f4289828f0336 0x85c22081bb0ade) (w 0x4343d884fb10ea 0x93c39d88870216 0x17043dc874508aa 0x70c12483e90f9e)) (q (w 0x19ac29485a708be 0x7543d084e10cbe 0x2d20cdc2670e52 0x71412f40b58372) (w 0x169c294829d110e 0x2c2a341c58b72 0x3cc438400b843e 0x99e0d8851a8493))) (q (q (w 0x1c443ff89f90f25 0x19ac2d3819b0ee2 0x7543d083a309c2 0x66e0cd8771119a) (w 0x201c0d6818f03b5 0x7543d0805b110e 0x39c2d680b700f6 0x169c05b80d301de)) (q (w 0x7543d084e10cd6 0x4c40b886d280b7 0xe8c02d80b70122 0x1e841d189f30336) (w 0x5b44d8405b83aa 0x66e0708514816f 0x64e2c681930b11 0x7560348107024d))))) (q (q (q (q (w 0x1a121d1c053039d 0x1444f6445582ce 0x1ee41bd88d7073a 0x117e00284df0cbe) (w 0x8c615a82310719 0x207c1db86090789 0x197c3dc83a1073a 0xe3c1c8831d054e)) (q (w 0x151e33087f706f6 0x1ca2d6c9790739 0xe8a29ac3010a6a 0x207c14483a100d2) (w 0x1a1610989268747 0x1a142c2469987de 0x8e434c46858c86 0xf6c38d4699925e))) (q (q (w 0x5d436146b9852a 0x48426b86b90da7 0x1c4615a838c8d73 0x1d34487845913c5) (w 0x89c2c1471b8366 0xb4c48785c9038e 0xae40e4871b1396 0xe4440483b7063a)) (q (w 0x19ac2ab85a7071e 0x18bc33087b30fee 0xdec4b9833b000a 0x197c3dc81090f5e) (w 0xcec4e541c789be 0x9c2113c0d701ba 0x71c0f682270362 0x140f6c66b0b4e)))) (q (q (q (w 0x4243d7837b12e6 0x89e26f865f0f72 0xae40b381c90a69 0x1f0c40483b7063a) (w 0xcec002838f0722 0x4243d7837b12e6 0x1c2435c87168393 0xb3c118851507c6)) (q (w 0x143d98429084a 0x4243d7837b12e6 0x72406b80dd01a6 0x1fdc32f87b90e1e) (w 0x19ac2d385570cc2 0x272a35cc22709be 0xdec4b9833b000a 0x35c06e81090f5e))) (q (q (w 0x197c3dc870f0392 0x169c2ab86610fee 0x1ae411384df0cd6 0x89e02982708393) (w 0x1ee408489730392 0x137c335865f0b4e 0xcec2c041c986f6 0xedc1e285470c06)) (q (w 0xdec1c78391063a 0x26a22a3c6610fee 0xf9c17b8603903e 0x1fdc1bd838f0812) (w 0x73235cc4df0cc2 0x1a41d0872980a6 0x7b44b94069820e 0x1ee408487af06f6))))))) (q (q (q (q (q (q (w 0x126a0f6c4df0cbe 0x42446b473b8206 0x1d16153849a8e7f 0xdcc174474d8206) (w 0x102443f877d0d2e 0xcec032806d00de 0xe8409382f70596 0xacc153831d0212)) (q (w 0xdec1c78391076e 0x1fdc33585570392 0x137c32f87b90cc2 0x69403442f78e7e) (w 0x1a62b583a30512 0x6dc13881b11395 0xcec0a3866b0b4e 0x137c32f87b90742))) (q (q (w 0x42439f814786f6 0xbde17b80dd01ae 0x6960e681a5039d 0x126a0e7c31d0935) (w 0x9c43f43a3804e 0x15ae1d081270676 0x1ae420480270255 0xe441c7866b0aae)) (q (w 0x137c33087f706f6 0xedc084856a8d73 0x1c3c38081c90e7e 0x197c3dc866b0aae) (w 0xdec1c78391063a 0xbdc26f86610fee 0x1ebc1db856a8393 0xdec1c78391063a)))) (q (q (q (w 0x9c23b8c1090ec3 0xcec4e5897f0882 0x1ebc3e78701044e 0x169c1bd87b90742) (w 0x72406b80dd0cd6 0xbdc26f865f0212 0x1c9c3a6856a8393 0x89e15381d50f72)) (q (w 0x117422d82530cad 0xbde09387610746 0xbdc15381d50e75 0xedc0ea87b9044e) (w 0xe3c1c8831d054e 0x19ac2ab81c706f6 0x137c32f86610fee 0x198a0e3c73f0392))) (q (q (w 0x1c640f641d587da 0x6c416941ed81be 0x19ac2d381b704e2 0x25cc19d81090b9e) (w 0xdec26f865f0f72 0x37c38c81ed00d2 0x19ac2bf865f0f72 0x1cfc1bd80d709be)) (q (w 0x2022034c1c70392 0x155c03480dd00da 0x242a034c4df0cd6 0x992036c65f0f9e) (w 0x151a0e3c28f033a 0xdec06f83910572 0x1c0426f86610fee 0x1a40e486ff0e1e))))) (q (q (q (q (w 0x19ac2ab87710e7e 0x1c3c380865f0f72 0x1fdc03486ff01be 0x7b60e484df0cc2) (w 0x37c0f686b90e7d 0x1a437f87010e1e 0xed43f841c98392 0x27620f6c4df0cbe)) (q (w 0xa241808227867a 0x1443e780050216 0xae41bd87b9073a 0x151e281882085ef) (w 0x137c32f831d05ed 0xe441c781ed11ae 0xdec26f86610fee 0x31c38d89ca83db))) (q (q (w 0xbec17f845b0cae 0x1415c81ed08ba 0xc74317866b0b4e 0x19843fb838f0722) (w 0x197c3dc839d00a2 0x31e46b837b09be 0x113a0f6c4710965 0x173421342f790ca)) (q (w 0xbe41da82d30cae 0x6cc43d849a85f7 0x89c4f842ff8746 0xc40e6826905f6) (w 0xbfc1d187cf0936 0x15fc18e80510216 0x197c3dc839d0cd6 0x1446b837b09be)))) (q (q (q (w 0x19843fb838f0722 0x31e063837b09be 0x1b6063806d09bd 0x2472063c2830cad) (w 0xb40e842278046 0x18410942fb8046 0x117c17d8239045e 0x13ec188833d042e)) (q (w 0xe74335857f036e 0x1704485837b0f72 0x72426f865f0f9e 0x116c32b406180da) (w 0xa3c14e406d88ba 0x146c2c2892f05ff 0x139c18043a38a2a 0xed627d84f9067a))) (q (q (w 0x42c41181970935 0xe74028866b0a52 0xc7446b865f0f72 0x1fdc1bd838f0722) (w 0x109e00284df0cc2 0x109c22dc1951045 0x109e26f866b0a52 0x170444381af0745)) (q (w 0x19ac2d385b9000a 0xdec3dc839d00a2 0x197c3e7890b11ae 0x18406c80e109be) (w 0x13ea030c061084e 0x6443e043a3890e 0x103a213c197049e 0x170c15e4335866a)))))) (q (q (q (q (q (w 0x117e18e83c50c0a 0x126e2c284eb0cad 0x13ae0e581af0b09 0x73e1c781cf0721) (w 0x13aa22dc0e108b5 0x97c147828d125e 0xf6c4c744eb849e 0x170e02687288ad7)) (q (w 0xe8402780490399 0x8dc0b745c38b86 0x97612e829d053e 0x161a302c31f0945) (w 0x198e19b83b3133e 0x18163a386050601 0x195a35cc31f08dd 0xfa422f425b84b6))) (q (q (w 0x1fdc1c78391076e 0x19ac294845b0cc2 0x13aa38dc37b09be 0x1b42bf85b904ba) (w 0x157428a851b0cbe 0x254438d80d90a1e 0x116c002837b049e 0x18426f866b0a52)) (q (w 0x97603083e90392 0xece48c83b30789 0xecc1c682b503a9 0x65c1bd824f00da) (w 0x75600288fd0c12 0xf9c1f189a90e21 0x36447e851503aa 0x254412e81971046)))) (q (q (q (w 0xdec127845b00da 0x14a432f8061000a 0x19843d987f70cd6 0x6bc44341d589be) (w 0xece1f4806084bb 0xf1639085030e55 0x69415e85c50ad1 0xcec1d08049009e)) (q (w 0x6000887f0002 0x21520d2c00510fd 0x1a640e842bd8216 0x191c1448031004e) (w 0xfbc000858d0602 0x169c0db82bd120e 0x1f3c3dc866b0afe 0xe4418e83b70cbe))) (q (q (w 0x19843fb837b071e 0x38a000c00509be 0xede002823905f6 0x19ac2d382bd028d) (w 0x8bc29e414789be 0x123c071864105f6 0x6c40d78459076e 0x9b4138897f04aa)) (q (w 0x5bc14f40e3800a 0x13a40f387550ac2 0x1b434282ad0cae 0x894117823704d2) (w 0x8c01682fb039a 0x38c08683b71326 0xdec1f782bd036e 0x15fc2d385b9000a))))) (q (q (q (q (w 0x137c32f87cf0cd6 0x72403081d50002 0x1b602d81f48003 0x4a0f3c05b0525) (w 0x16c00c401380b6 0x7602d801c8033 0x24aa0fac05b11f1 0x16c4a1426980b6)) (q (w 0x16e02d820a8527 0x31a105c5cd05a5 0x70c1d940c784aa 0xb4e088860e855b) (w 0x21d9c0130c89 0x60e1806107d2 0x4c1dbc01d0c1d 0xf8e1b283590526))) (q (q (w 0x4c00e80190c45 0xad44fd814688b7 0xfb400080050572 0x169c15e806107de) (w 0x51e0e184df0cd6 0x161c4c9802d1231 0x51c1c6839101c6 0xfb41f781b7057a)) (q (w 0x1fdc3d987cf055a 0x198432f85a70afe 0x1841bd84df0cd6 0x70c034800503aa) (w 0x1f3c48340018002 0x4030c4df0cbe 0x40e486a48003 0x38e06f885680d3)))) (q (q (q (w 0x23f40a3c24f12a1 0x7400c83b2836f 0x4c00e85e88393 0x6de1bd81b683ab) (w 0xeda156c04d0741 0xa721d9c0130032 0xede12f89db03ee 0x13ae146828f0b11)) (q (w 0x157635880df0e41 0x10822b0c4250865 0x37c395456986e6 0xb5c17445c58d76) (w 0xdec4ba45cd86ba 0x79c11f80b88c13 0x2540a8815902b6 0x29605280b882a3))) (q (q (w 0x54c04b813f00d9 0x79a05cc1e702b2 0x2640608159047e 0x4f402d415b86d2) (w 0x191e09e864480b7 0x1a16147819d04bd 0x1a664ed828d0b11 0x752059c0b302dd)) (q (w 0xae44f1416f8032 0x1c46116881283ab 0x16a38dc18f130d 0x85c0dd405b8222) (w 0xe3411a86628e53 0x14f432482b7091e 0x15bc2ba85830a26 0x85c12a80530376)))))))) (q (q (q (q (q (q (q (w 0x25fc13682710882 0x1fdc15bc37b0742 0x197c3e787b90cc2 0xfa438086670ca2) (w 0x169c15e83ef07da 0x1cee00084d90cd6 0x16e0bc83db00b5 0x1c09880870bd2)) (q (w 0x1a438b81790db6 0x1b0c1f4870907c2 0x1cec07f80f10002 0x82c2b9406980d2) (w 0xcf422082170376 0x1f3c00084fb0622 0x1ee41bd839d00a2 0x14646b84d90cbe))) (q (q (w 0x374144406980d2 0x415b420b81ae 0x1f3c3dc86610fee 0xfa433386510cbe) (w 0xaf400283ef07da 0xade26c866b0b4e 0xadc08484cf0d7d 0x1cfe24384f68e77)) (q (w 0xfa407f884f1269 0x3c439d82b700d2 0x109411840698e76 0x142118c7b30fee) (w 0x81c0d5406980d2 0xe420d5c8f70182 0x266c06988d91192 0x3fc08486a702f2)))) (q (q (q (w 0xfb41f782b70e42 0x1bfc02886c507d2 0x19843fb80690e32 0x1a6000837b09b2) (w 0x2322103c9010539 0xfa415383ef07da 0x1cee243849e856f 0x204a3a6c39b04d9)) (q (w 0x2ce47882150166 0x1a661db828f0d31 0x1d405981bb0462 0xc942af852d0ade) (w 0x143c289851b0632 0xe4407085870a2a 0x1fdc29c85b9000a 0x221c32f87cf0cc2))) (q (q (w 0x136433585290b4e 0xfbc1f682b7049e 0x169c3a683a10216 0x412781470cd6) (w 0x1a426c865f0f72 0x213c4cd42b786f6 0x13ea18cc40501a6 0xed2192c8870e52)) (q (w 0xc7413180310512 0x1d3430482b68743 0x19ac2d3824f07d2 0xe4215bc06909b2) (w 0xe86002824f0742 0x1a6215bc2b700a1 0xc5c002824f0166 0xc0403a82b50642))))) (q (q (q (q (w 0x41f483ed07de 0x1f3c29c85290b72 0x38c33585a70cbe 0x157c28d81b7071a) (w 0x384287852d0a2a 0xe3c06c8005028e 0x19843fb837b056e 0x184028806909b2)) (q (w 0x44408a87508003 0x186249844c80a3 0x1f0a034c3cd0cb9 0x1d61bd83911142) (w 0x161a059c0010fb1 0x5140af40e3856a 0xfa43e487ae828b 0x1d820afc109028f))) (q (q (w 0x16943fb85550a46 0xb744b641b78b3e 0xc0405a8288856f 0x1ec30740b58f5a) (w 0x16e432a4321810a 0x32609d80c8889b 0x9b224fc1f7093d 0x157e3e7852d904e)) (q (w 0x2382149c2930835 0xb343f54587927a 0x277a1f3c3e70696 0x6d4222460982d6) (w 0xf6400e44838906 0x2cc3974655879a 0x1a64000882c8d33 0x269c4dd40b38166)))) (q (q (q (w 0x1e5a34cc1c30d3a 0xa6c3314729889e 0x11f450187968537 0x1d3628289708cc7) (w 0x13f23b8c3db1385 0x17f429186350cfa 0xb341f78489073a 0x1a61ec8068873b)) (q (w 0x11ce23982c10871 0x1dfe1e583d70391 0x166a3c4c1a11099 0x9940e381a1040e) (w 0x16c433b85f50a52 0x1eaa103c3910e6e 0x8b439d47938002 0x1e863fa86c68f3b))) (q (q (w 0x4dc35480e70641 0x45416946a982fe 0x5fc43986a90db2 0x1aa623e844e85a7) (w 0xe442f8825b0bd9 0xfbc16687f284b7 0x1edc14d838e859b 0x168c42187f70ca2)) (q (w 0x1b1c3df868d0b3e 0xa6e35f80df0212 0x1014059837b05a6 0x1e4c28287a90ea6) (w 0x17c413b829a8be3 0x2cc1bd87530f52 0xa6e3c98505080a 0x1d822f8c3650cb9)))))) (q (q (q (q (q (w 0x16643dc85550be6 0xa4c3a847618b26 0x5e4077814d0282 0xa6c28440cd819a) (w 0x1b640b8873c829b 0xa6c3c2814701fe 0x7020a6c14d04ee 0x7060f081dd0436)) (q (w 0x1e140a6815f0d7d 0x1214415414d8536 0xa4e215839083c3 0xb4a14dc5ad0815) (w 0xb4e3c986bf04ee 0x59c1f085690d3d 0x4243df868d02ca 0xb4e0a680b305a6))) (q (q (w 0x1e4c0a688b50d7d 0x536169878502be 0x1aa20afc8c3107d 0x15bc19242d38596) (w 0x10ae1e088628817 0x120c2c4819d138d 0x176431a858d09d2 0x17f41e083bf0f66)) (q (w 0x1ebc3f282cd0bf2 0x109412783e906f6 0x139c05a419d88fe 0x17642938633070a) (w 0x19dc33c85290462 0xfa41bd883f0cfe 0x6740858425049e 0x6761a984a0816b)))) (q (q (q (w 0x98c0e780310721 0x1ca20e7c8430fee 0x6b4165847d0882 0x1a72166c8a509f6) (w 0x120e111823b11ee 0xda40a883cf03e9 0x88c11d84830d3a 0x8ec15041518df2)) (q (w 0x15642b141f582da 0xa340d183bf0276 0xc0858519051e 0x73c1308263071e) (w 0xdec12788430fee 0x19ec32889ac8277 0x15bc443832513a2 0x19d400944838a26))) (q (q (w 0x25141ac83650516 0x1441ed81510836 0x244069831901fe 0x38c1c7405182f2) (w 0x2aa071c7f70722 0x5e437c80cd037e 0x75615a81d482a3 0xadc4b682d702a1)) (q (w 0xe6c4cd88cb0f2e 0x167c318826d01fe 0xdec1c4842901c6 0x5e4048824f0e9e) (w 0xfb41f783e10f06 0xe3c018845e82a3 0x210c3fb82630722 0x93c1bd826d0b3e))))) (q (q (q (q (w 0xd94102809e8a13 0x3bc379841b02aa 0x63c0ed83db019a 0x93c4c5884d0516) (w 0x1ae2066c1790122 0x8ec14e84a3051e 0xbbc1a483730d3a 0x221c0d680cd0566)) (q (w 0x73c2d8859f0c9a 0x3fc086810b1336 0xfb402881510a12 0x5341bd83e107de) (w 0x244059824f0e9e 0x43c186d702f2 0x144c41f840a80a3 0x17b40d085a70f9e))) (q (q (w 0x3361c8884d0bea 0x1d3c0e188ad0905 0xc044ce867682a3 0x816212839d107e) (w 0x25b429182cb1115 0xa2410281510b4a 0x33415982b50572 0x70c1bd83890852)) (q (w 0x2cc12780010e9e 0x336346810b021a 0x20fc27d81ad0cc5 0x17e433b88871116) (w 0x266c06681cf0b3e 0x3fc086810b0632 0x1b5c0bc80510d1a 0xdec3c185030f4e)))) (q (q (q (w 0x2cc127874f029a 0x14600086bd0122 0x142066c2b90f11 0x11042fb415187d2) (w 0xe3427d83250bda 0xa7218cc37b13ca 0x16e43d9846d13d2 0x19fc33b81e30422)) (q (w 0x26a41ce832513a2 0xdec44383190782 0x15bc47e863f0386 0x3840a3810d0a26) (w 0xed2205c0b301b2 0x19fc1c688a50782 0x16942d387f70a46 0x223a236c37b0b3e))) (q (q (w 0x11b420587410ce6 0x2cc0a3810d11fa 0xc942f788748817 0xc044f2839d076a) (w 0x142605981c306f6 0x1a7434c82470355 0x24e42fd816d035a 0x14241d884e70fda)) (q (w 0x15bc20582b50716 0x51c08688fd0a26 0x2443a782590f4e 0x14412786d702e2) (w 0x3640a880010d7a 0x6ae21480b301c2 0x10a60b687fd03e9 0xa6c21281b50935))))))) (q (q (q (q (q (q (w 0x1ee430b826b0d0a 0x17b43fb85a70a52 0x10a214dc24f0bea 0x1264286442986a6) (w 0x6ae02884050356 0x229427d84410649 0x1e32192c7b90f9e 0x5340d5849b8996)) (q (w 0x15bc19241ab8002 0x6842d38513110e 0xe4442685f50bda 0x51c085810d06f6) (w 0x63c0b686988a33 0x12341088263102a 0x6b419289d10b26 0x15bc12781c3110e))) (q (q (w 0x2292192c74f0a26 0x1fdc291867f0742 0x167c2d285a71086 0xc04284839d064a) (w 0x15bc14482b506f6 0x2cc28c82b90a26 0x43a7810d0386 0xe3a192c1470216)) (q (w 0x173c19283bf0536 0x146415c82890a2a 0x1d3c05981c306f6 0x51c085810d0002) (w 0x19dc1668886864b 0xc9409d859f0bf2 0x1443a78147021a 0x54400081c30166)))) (q (q (q (w 0x144202850d0356 0x156c064851280a3 0x14a41c280730a5e 0xe444c585f5051a) (w 0xad415c85348193 0x49409381670192 0x32606f80e30a9e 0x12f425c825b040d)) (q (w 0x1e7209dc25303aa 0x1454180858508ca 0xa3429483850512 0xe444c585f5051e) (w 0x324326810303aa 0x70c1bd813b01c6 0x49a064c0b301be 0x41c2a785f9055a))) (q (q (w 0xdec06480e30277 0x2cc02880df0e9e 0xfb41f785030f4e 0x326000814d0f06) (w 0x1cc0d185650a5d 0x4940938167004a 0xe3c001845e81c7 0x153c3fb81cf0722)) (q (w 0x98444d828f01c6 0x38e06f876106f6 0x49e1c888c9071d 0x1d3c0e1824f01c5) (w 0x3241f680b300a2 0x1fdc09340c98002 0x14408480c881c7 0x324071813a8193))))) (q (q (q (q (w 0x1d3c1bd83ef07da 0x2cc028800101be 0xe3c15c86028193 0x322071c37b0722) (w 0x12144ec40c987d2 0x19f41c8885b1192 0x1f942fc85230fee 0x2cc06f837b0f5e)) (q (w 0x1e0c28187a70212 0x144000874f029a 0x37c06486090192 0xbb2028c0b300a2) (w 0x19416580c98692 0x185c09588a5081e 0x17b43fb85570f72 0xf6c4c441278bea))) (q (q (w 0xf8435e8051029a 0x229a09dc0010f06 0x4ea0a8c1b9059e 0x233c3c1413b87d2) (w 0x25841fa865c8357 0x1af40bc81ab0ee2 0x53436b81ab8f06 0x1f320e7c00100a2)) (q (w 0x1ebc30081d58b4e 0x94e09d868c840f 0x5b433e83550a41 0xe2c28487ed0e82) (w 0x23f42f2840b056a 0x364070851b0ae6 0x8c433b425b8166 0x8161bd883f040a)))) (q (q (q (w 0xe2c3a3846d0905 0x38406c81c3077e 0x56a156c0b311fa 0xec432e415b87be) (w 0xacc15a85cd0a12 0x221a166c0010e9e 0xe34236829b0632 0x1e5c156815b059a)) (q (w 0x10a434e808b040a 0x14542e7857304b6 0x93c08688fd0a36 0x34c06c80e11082) (w 0x1d3c0a681c306f6 0x56e00080b30df2 0x12144ec85a10905 0x70c1df89a90e8e))) (q (q (w 0x1422102c2890166 0x2d4102838f0536 0x15cc2e483250f4e 0x146c28a85130512) (w 0x43408582b50572 0x2cc0e1837b0a32 0x94c0ad80010e9e 0x435e813b039e)) (q (w 0x2d6000814d0936 0x228c45483b111c9 0xd640b3865d00ea 0x9bc20f869d06ca) (w 0x4243a7837b07c2 0x81a03ac78302ea 0xf6c03a413b8212 0x4ec36b80df0f06)))))) (q (q (q (q (w 0x1d40b587be80eb 0x144000814d0212 0x13f2028c0b3016a 0x4f40aa407590c6) (w 0x2d64f283b48167 0x4ee0a684c300a1 0xae40adc62f03f5 0x15dc13185bd0b26)) (q (w 0x73e1278197084a 0x542102c195084d 0x20041c74151821a 0x189c2bf815a840f) (w 0x10940cb84310c5a 0x65c44c415b849e 0x1b1c2cf81b71086 0x194a0dbc0df0212))) (q (q (w 0xe12129c26510a2 0x224212dc0e11092 0x20aa137c10d0362 0xbe405a429b890e) (w 0x38447e89cb05e2 0xab603e8750816b 0x15f431a819903f5 0x10942cf85a30f66)) (q (w 0x7b20ccc24f032e 0x1fc15b41ed86e2 0xb361da8874856f 0x1a140d785c10b11) (w 0x169c294867d110e 0x2d443a86010a46 0x65c12d851b040e 0xdec12783e904de)))) (w 0x5ac1470216 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8120885333),(2,67),(3,720660063086346375),(4,132506252247176),(5,767548818697252895871090081796),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(25,8120885315),(28,13960265861),(29,125355601207437),(32,7342691439533838475398),(33,108312969494662),(40,1116985623434682453),(42,936857587298787463),(43,15503270023),(44,123709487833223),(45,626465670146839781278152294547),(46,14429773959),(48,132506654728358),(52,1117016417478754424),(54,102266259734690),(58,63477898156411901399474085985908113452),(64,720660063086321797),(65,13758505093),(82,53199193144132843315757192),(85,549707643026093256057979797638),(89,8117414157133750100108),(90,17614340000022915567723925919267987497),(91,175928370339857),(92,626464157218677832465725423761),(94,72845455265533977341075596),(99,1860040527677202491),(100,13288669265),(102,3726625153941189591045),(104,118209647992979),(113,462801633332184017079218392570527962292244),(122,120960574496901),(124,14765695109),(142,9150553421901131186296),(147,844304426712134747995058151444),(157,92915846799445),(161,122060556427411),(162,557139212270719283052967755910),(163,53332153114646),(166,1135000021944164437),(168,463918595878305799),(173,3984960646211776618500),(175,197369921331294),(177,8191138083033805144206),(183,981897982156013608),(193,1026920227352682521),(194,3456759802112935745219127364654724322785640452),(195,66523809234966),(196,1787965337627713540),(201,17614319690372888063741565640026431525),(204,11474338740140002156585),(205,119989023840511190087385094),(206,13577312605487772336145),(209,10773348923201055662084),(210,32040223973969267557703684),(211,810742502202318980),(212,131407076245678),(213,77380587624817691030454296),(219,32039744336098754359009305),(221,10847144907794660253702),(223,60150036960040899428024454),(224,8486331029157569429638),(226,1950091627557437481),(227,1387164214124453908),(228,981897982156111924),(231,3800484189479333339156),(233,207263780880409),(234,29058572310),(239,828759099802173573),(240,2292187139941215088357867306467372),(243,139100905914530),(246,9445872508951536083120),(248,66527366406185),(249,114362498097297),(250,175929444540433),(253,7261835529744121292993717613133828),(254,1603336999258267693),(256,1842030525804879918),(257,8523422683936004055175),(258,6287809440369762416709180925820934),(261,15089819494548301324294),(265,13503521126143398363185),(266,170427658133519),(268,15680227885003563122702),(270,127006881939590),(271,11438233373678686634002),(275,1333088032240345093),(280,15385048483766427336781),(281,18611342099260499994968268333337944110),(289,13209309965288424726560),(292,959354142073208977),(293,2292182188181463838263381710028846),(294,122060220391577),(297,59156893428488453847937601113900220436),(302,170427859460137),(307,14942159959822749024260),(308,8043748802220791185540),(311,3468379744108309454855),(319,74960337607122626161082516),(320,170428396429350),(322,122060220391571),(323,28412966877236173258014740),(324,1842008532686258180),(329,102762421355449467036540948),(331,13134545706772720951337),(333,2292187139941215097370564656316460),(337,1441184869127495697),(338,80273342496835),(342,9150274191576469110904),(343,887298196832829572),(344,896305396087570564),(347,8523422699328428482695),(349,3099395315889445421062),(350,20804460563),(356,1026937276964839556),(358,67798376512282331440707740127304712258),(360,1468220762757849094),(361,127004733988935),(377,1013431976714674336),(379,1720502064537452638),(381,1333091880732368901),(382,127008022790278),(383,175925417607213),(384,15053020595190753755202),(386,923326993851793540),(388,932334193106534532),(389,1914160141344555088),(390,21476286524),(391,986377388634980484),(392,25300811814),(393,119860593524899),(400,1135000025098764425),(403,126941195970631135958433804),(404,13758939272),(407,923346238124064922),(410,12986944728737727963168),(411,1657386791655301168),(412,108211847827261846859669536),(415,720660063086346373),(419,8781650092015765151889),(431,9445818456959444811983),(439,8892253978219376681096),(443,11363649245956354228265),(450,11363649242107861958661),(451,14351972260597132320786),(465,210014304976943),(473,138553096519884),(474,123324527390597732566097986),(475,53175367061162516977590561641689399302),(482,9482765963555997745204),(483,17614157431096058850378155918396276740),(497,138553566380241),(499,34155954870289456265691158),(512,2150175606465360032561456914800686),(533,2251602510973310830817941712748588),(534,20737130544),(535,262463237744553761984097738756),(550,3023169),(554,66528036986897),(557,1035947774888738918),(560,1612356293946564646),(565,1639371844329701420),(567,32946918338680239438708780),(569,132506520756388),(573,1080994217999302828),(576,262472608284849956897687650308),(583,13503521126143398363182),(586,131957436039342),(587,16710443045),(589,139104864895076),(590,1914091971422060592),(591,13577312605488510509093),(596,207264854622249),(600,20805115926),(608,139104932995256),(625,15973802199),(629,1819512527668027438),(638,14094924821460748582982),(647,1751936540138848260),(648,262474118076930293647676858374),(649,1769950938648330244),(650,1787965337157812228),(651,1531274456545517588),(653,1823994134176776196),(654,3318039),(655,63472928973489064975064603318074793990),(657,3514711),(658,463924093772152873),(660,3547445),(661,27716730918),(662,210027525554198),(664,3252489),(665,3318025),(668,3547409),(669,1751958533056086060),(670,1769972931565568044),(672,114362498228377),(674,123709958086810),(675,1139543211977179296),(676,16979525716),(677,3350807),(680,18857984032),(681,14508622630536774728974344),(682,3514649),(683,3547417),(686,8264952076524132671509),(687,227069955784726),(688,1603338098971279396),(691,1116976830227726456),(693,1153060609002840217),(694,20871757918),(696,3252519),(698,3350823),(699,163284389371945),(700,8302003224201131196575),(701,3449129),(702,3481897),(703,3547433),(704,14352044320389790793794),(705,14499618272979467206722),(706,1783483730447679532),(707,1400679964164792358),(708,1819512527466643500),(709,1842030525603495980),(710,14942340130748496445506),(714,270245118056071188),(717,51177427936563469212387987540404125700),(718,11474383776134128279590),(720,3137847),(723,3547447),(725,3350845),(732,3547457),(733,170427591024662),(734,30528992813381748808515604),(735,1612345298024325127),(736,25636356155),(737,103374078441400680801665031),(738,8855247886883912065045),(739,1612459098283761702),(741,3252551),(744,14647120165776485146642),(745,15052948535398095282194),(746,14610298737421724516418),(747,76473450448213247631343792),(749,3318097),(750,3318109),(751,277330608654923736974124138512),(752,10330559509787811454981),(753,3318111),(755,80273342496875),(756,756685010740740136),(757,1026900988382969956),(760,9150598490336890830968),(761,3514709),(767,1121523314164293729),(770,67798091991571342324599619614803509296),(771,954843394345042004),(775,138548264091780),(776,1080944183911415920),(780,544988887534764064),(782,3514721),(783,963850593599782998),(785,1035908187637710950),(786,684627416702812184),(788,10920981453922841731110),(789,3481957),(791,3383655),(793,3449191),(794,3481959),(797,1008886589873487968),(802,810728206269186100),(803,6641544024097335312436),(807,544997684567212080),(808,3481969),(810,123709890871443),(811,1860053722890649650),(812,66524480405536),(813,15385039458423552778281),(814,1117012568181407864),(818,15503909032),(822,66524480446484),(823,8120664096),(824,1080990366486618164),(826,8117553784115428581524),(834,1387164214124494893),(837,1013431975909367967),(838,51682885672982),(853,923334691372802184),(867,170430141210649),(868,86871217586308),(873,123706333732904),(879,828761847977156758),(881,13209264929288661360678),(885,122060220391559),(889,1013431976714305681),(891,67077121941551),(893,127008022667411),(897,25300434976),(904,66528037167136),(909,1603411770545578082),(921,262468981064678267941168398340),(923,15384967400829514850324),(925,1657386792527462447),(927,210014909112367),(928,25636380763),(929,8302025739450421870751),(930,3689691126247949647876),(931,123314603042287727034376258),(932,13577312605488041033805),(934,1121528813467713696),(936,1116972980930379896),(938,3910984495093021786156),(952,1153060607929073823),(959,9335065932723052249140),(969,138555108810837),(974,202317723697199),(976,169880385396761),(984,25636356179),(985,3416421),(986,11363577188362718978073),(988,3383639),(989,3383607),(990,238708374114582548),(991,382835107532316694),(994,210014909112423),(995,680096876355780640),(996,188572754436118),(997,1540401503171960854),(998,20804182038),(999,3383679),(1000,954847243776589908),(1001,123709488226454),(1002,77380587498732843845845076),(1003,14094924823110485860422),(1004,1482872),(1005,1612349146651205702),(1006,3137913),(1007,3137657),(1008,202317723689008),(1009,1153045213625295008),(1011,2292174757820739162940200808988716),(1012,12950091770787864870978),(1014,53332421550112),(1015,495449291633590304),(1018,2548021),(1019,3416405),(1020,15503909030),(1021,1445708812874547232),(1023,15503909014),(1025,123709487833238),(1026,14094852763866106617878),(1027,66524010545172),(1029,981901280825409620),(1031,66526963433497),(1032,3137857),(1033,8120565792),(1034,60479448154144),(1035,2629943),(1036,27491012231200),(1037,120960574922900),(1038,8191070525740457050254),(1041,169328347742228),(1042,2039860),(1044,16979230772),(1045,262470492037476332793191841836),(1047,16979525684),(1048,968383332164452484),(1049,139102919516319),(1050,544994935318528068),(1051,33853944744784538091667500),(1052,92369782513704),(1053,7896039713597162946600),(1055,210014305050718),(1057,3416373),(1058,9445872508950931939516),(1059,1153060609002676412),(1061,25692699239112873404039188),(1063,10805780576),(1064,1153060607592603709),(1065,3449209),(1068,1013428126947205270),(1069,25636356187),(1070,25636356147),(1071,9445872500154973159629),(1072,1531270607113969684),(1073,33551491928950896100589612),(1074,25637544030),(1075,1720563080452825110),(1076,84122774044758),(1077,32988704587808),(1078,27917778976),(1079,32988905865236),(1080,716156463458975889),(1081,828755250907390085),(1082,1540284404713799750),(1083,2271904730338006202848682145497134),(1084,7674638255618497020040),(1086,169328817643556),(1088,18777495616067495222851165422361100332),(1089,20803952659),(1090,13134590742771008118852),(1091,20804182054),(1092,13134568224770857803817),(1093,1540282755446382662),(1094,19931766822),(1095,1531277205727518788),(1097,175928370397209),(1099,117658348167263),(1100,1387155418031357977),(1101,11363577184513824161817),(1102,1720571877821046854),(1103,1026937277233332422),(1109,1445673074249875476),(1111,10330415389651463372805),(1112,8117414157133750149267),(1113,16912752793),(1115,138552894759063),(1116,1121489226686472340),(1117,1441184868859117585),(1118,8302025743298779676831),(1119,8302025743298712887456),(1120,1585320401255964704),(1122,127008694296791),(1123,3579091739247865233428),(1125,1612350795918647366),(1127,1153060607928934560),(1128,1153045214363574432),(1129,101165808427141),(1130,1139534415481462938),(1133,29319919527919614859411478),(1134,954847243642388564),(1135,7674638256169192398983),(1136,1612349146651205670),(1137,3375225),(1139,1482836),(1140,32039965719555534293139522),(1142,9150589481488032718968),(1143,108208011408953200419414117),(1144,210027525054511),(1146,1396143375027191815),(1147,936845490254913669),(1149,12987016787981436035104),(1150,15089819494550180372486),(1151,968387732626989206),(1153,981897982155882520),(1154,1612345298225651719),(1155,3129451),(1156,945896810859050859097854951470),(1157,25636462686),(1158,15503966423),(1159,170430141087763),(1160,14094897806459651350560),(1161,6896281739058667973788143892611076),(1162,544953148775759880),(1163,1603340847884836932),(1165,21476384800),(1167,118210788769887),(1168,210013029802063),(1169,118207567093831),(1170,210014908981327),(1171,25636487227),(1172,2941049),(1174,15053047628335000698926),(1175,1819512527466668073),(1176,981902380337037398),(1177,7748142940296344128765738736795692),(1179,127008023117960),(1180,1117025213370474616),(1181,1585320401323024416),(1183,14942340134597927993410),(1184,14610298741271156064322),(1186,32988905996310),(1187,114362967720069),(1188,262472608284894998395076755462),(1189,127008492937366),(1190,113812742217864),(1191,1026937276561686660),(1193,15385134050510751096882),(1194,1468220762757849127),(1195,170431214927919),(1196,421967749342159459622477478531062644752388),(1197,12544240884268098854917),(1198,110025384171170425272369220),(1199,1153045214564835488),(1200,1153045213557817503),(1201,123709487833241),(1202,6789122482486937452679),(1203,118208171401311),(1205,136905171460193),(1206,1026937276561793160),(1207,1603340847884836900),(1208,1153054010859307168),(1211,4464575992129231691817),(1213,3088695),(1214,8120606758),(1215,210014841978902),(1216,8120606742),(1217,169328817643540),(1218,1720563080654151702),(1220,1153045214564941977),(1222,8120582182),(1224,1153054010859307228),(1226,76473450434700800018350225),(1227,15973802191),(1228,828755250437603476),(1229,761196308224721044),(1232,1085491220020125855),(1233,1585381974309847072),(1234,9445872508951267483824),(1235,1116968032187777040),(1236,123314344747336099095494722),(1237,8117414157133347471493),(1239,32988704538646),(1241,127008023093384),(1243,14899929223),(1244,828750302635278471),(1246,29058572326),(1247,238051180060713),(1248,126041880375618785197236244),(1249,1153045214564941983),(1250,123709487833235),(1252,210014103625815),(1254,12544168821175965876229),(1255,1585320401457225760),(1256,252559716987521837668862312452),(1257,262463237744553761983627837444),(1258,3136216737648679845913),(1259,19948751844240868136501252),(1262,210014103674967),(1264,1008926177124515936),(1267,11363649242107862130708),(1269,127008022798471),(1273,10134429749),(1274,828750302635278483),(1275,828750302635253896),(1276,170431214952489),(1278,210014305050683),(1280,463926290513526825),(1281,130857387212871),(1284,1540282755446358035)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2692196,get4 s2692196 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2692196 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x242c002833501c5 0x1f3c2f9861d10ea 0xa1c2c985990f72 0xdec0cb80df04ca) (w 0x2052103c16b07d2 0x146c4978589091a 0x40c07183910572 0xa3c1468127020e)) (q (w 0x37c103816b050e 0xfa43a7879f06f6 0x1ee43e782cc81c7 0x33413182890b26) (w 0x1a34085824f06f6 0x21c156410387d2 0x34c0a9812f027a 0x41e1e081710206))) (q (q (w 0x19d2093c491132d 0x5c4081865d01a6 0x9bc1de83c1108e 0x1af40d583e9016a) (w 0xdec12781b70dae 0x65c3a7879f0876 0x40e2618127105e 0x124c030821b0959)) (q (w 0x1be408184f103ce 0x3fc08340618986 0x51c05a826f0dae 0x38c35e827b049e) (w 0x13b4277878307d2 0x1e340cb80610a06 0x130c417879f0e9e 0x27e2030c37b0876)))) (q (q (q (w 0x204442e40b58332 0x1c60b6807081c7 0x1cb43c680b50f2d 0x18626580610986) (w 0x1c52081c1ad05a5 0x113a030c0610986 0xefc4994107835a 0x51e2d8829c825f)) (q (w 0x154a0d5c34d081d 0x13aa037c06f02ce 0xa740d781b78a36 0x16c444382bd0b86) (w 0x210c3dd87b90afa 0x33413185930b2e 0x8e40cb837b049e 0x6bc4468628819b))) (q (q (w 0x13ac216825e840f 0x8e41bd826f0a36 0x86e103824f032e 0x51a0f0c48703c1) (w 0xc0427582b50cb6 0x36407088fd0a36 0x16743e64147800a 0x81c0a3810d0362)) (q (w 0x51e1f783ed0472 0x27e04f81eb0531 0xcc20f5c22d09d5 0xb041ef83690132) (w 0x1d3c066425b88f2 0x1843d387150f3e 0x130c24d84c30e5a 0x38e0718594819b))))) (q (q (q (q (w 0x1d3c3cf81470435 0x1c5424d80d901c2 0x1cb406680610f4e 0x10b413040618986) (w 0x3cc46e40cd849e 0x86e28189a4828f 0x15e2143c5030ad5 0x140c0f6429982ea)) (q (w 0xaae155873283db 0x16a00ac0150289 0x115c125405b8036 0x7b60f685d6828b) (w 0x7ea125c1b50dc5 0xaa41da41fb832e 0xa9e15386048553 0xaa202dc0e700b5))) (q (q (w 0x1f8415342a99216 0xab60bc8960854f 0xb36317857d03f5 0x130c3cf805100c1) (w 0x5040b040518fb2 0xb4e0ca826280c3 0x13aa071c0e3053d 0x99e103862904ce)) (q (w 0x5b41a987fb03e9 0xbe60ba841e85e3 0xc66245856d12ad 0xc9611a822d0b15) (w 0x21d4188810309f5 0x197c3e787b907d2 0xcd61ac87428207 0x1b22028c00100a1)))) (q (q (q (w 0x3fc3e64353803a 0x210c3d9825286ab 0x6842cd4253832e 0x27021c5c1c704ca) (w 0xa34497439d9086 0xa7c0f582a08743 0xec6275838a83d7 0x9821dac0270865)) (q (w 0x4244c0440b84a2 0x11f450181d2883f 0x4243e7897f09ba 0x109e08487bb0962) (w 0x1442a4442991c6 0x1ab2214c4290867 0x11b6028845f899a 0x1f3c1f487b10205))) (q (q (w 0x8d406641038cbe 0x170428f4235851e 0x10a6214846c88f3 0x19ba236c1811329) (w 0x4244c2448382d6 0x12b608184e08923 0x6160cb81910309 0x1f343e485a110cd)) (q (w 0x93c0c2419187d2 0x50c00e4185800a 0xfb41c0839e8287 0x143c29f80e48963) (w 0xb412f40e5800a 0xe0c50444ed81ca 0x2e60b980b88707 0x1a1a277c0c501c9)))))) (q (q (q (q (q (w 0x2ea278c2390476 0x75433540a38146 0x169c15e82048177 0x75640384dd0cd6) (w 0x93c0ea810d11e9 0x75626e866b0b4e 0x260a102c58b1259 0x19ac29484ed89da)) (q (w 0x181a284c24f09ba 0x3fc4d5899b056e 0xf8402d84cb0516 0x1f3c3af870508f2) (w 0xa3c44386cb0cbe 0x434284875907b6 0x19ac2d382bd0f9a 0x1d8c21d812109ba))) (q (q (w 0xbec072405b80a2 0x1d8c02d823903aa 0xa342bf875f000a 0xaf43e6810d0a12) (w 0x48426e866b0b4e 0x10a41ed854700a2 0x13343b287590e3a 0x1d64214817f00a2)) (q (w 0xdda02dc051099a 0x130c02d40e5885a 0x93c0d9818680b7 0x169c3dc87ca830f) (w 0x75626f866b0cbe 0x15fc294822713cd 0x65c0ad896f0c5a 0x10620adc1b3049e)))) (q (q (q (w 0x894150422786b2 0xade04682e6844b 0x17a2173c08d05dd 0xdde0b988f711be) (w 0xd761b4835d02dd 0xed2151c1fd0545 0x10da1dac8af0342 0x4a216c025004e)) (q (w 0x1bca23cc35b06ce 0x4240c845098302 0x8f429d858e8a1f 0x14f4146825e8a33) (w 0x6ec4e8856f0342 0xaf4136810d0d0a 0x93c2d38529110e 0x147e06f8124821b))) (q (q (w 0x14863c285050f51 0x83410481490089 0x11ec17082e30562 0x13cc26583a7136e) (w 0x270a022c0cf0296 0x8ec32740cf8796 0x1141d541498ee6 0x11ec0f48149008b)) (q (w 0xeec0a584f308c6 0x132c0288349060e 0xf2c20e841906e2 0x13cc18586668293) (w 0xd2420e814b09b2 0xdcc34d869508fe 0x2354462841906e2 0x10641b981490d22))))) (q (q (q (q (w 0x23520a4c0510796 0x130c37c8775008a 0x106420e830706e2 0x1160a480510796) (w 0x11406784cd0d95 0x33e0b38682808b 0x52638e80510e3d 0x181a0a5c4330ee9)) (q (w 0x1b9c0f4c4cd00a2 0x82600d8011002e 0x89a106c2d5074d 0x59448a422787ee) (w 0x8361fb820c85c3 0x1b22171c3f712bd 0xf6c113430b87f2 0x24c4028880a844f))) (q (q (w 0xdb4266880a8777 0x118e1f980448867 0x1dc223dc9630d91 0x121427d44f387f2) (w 0x9c1ca452787d6 0x18842ab80dd0256 0x492297c6170fee 0x10c229ac1290046)) (q (w 0x124489419f833e 0x14fe4ad81250256 0xe3c02480270555 0x151e092812b072a) (w 0x4a4025804d088d 0x8b42ef404d920a 0x25ec2dd45538456 0x274a2acc81309ba)))) (q (q (q (w 0x14d409482550096 0x155c2ac826d04e2 0x137433585a71106 0x14d63ef88f08097) (w 0x1122acc2b1074d 0xd3c3a4455b87ea 0x14426687588acb 0xb640c684508ad3)) (q (w 0x13340a4456b8dce 0x15b626186fc8293 0x133437e45738df2 0x166e3f483f08af3) (w 0x1bf42cec1e90ad5 0x1bbc00b80110036 0x5c0f486fc8b5b 0x181a2ddc0110036))) (q (q (w 0x5c00d80110af2 0x1b7426786fc8b87 0xbce1ec82f28b9b 0x93c06c80e10015) (w 0xaa43a080748017 0x211c28186e9127e 0x1d618a86f10dc2 0x139c221833b1055)) (q (w 0x1f1423f883f096a 0x1d437a86f10dc2 0xa3c37e84eb0b16 0x1bc4336828b051a) (w 0x197c3e7862f062a 0x136c33585a712ae 0x6e40054075849e 0x1d4370858b910e))))))) (q (q (q (q (q (q (w 0x16b426d866b0b4e 0x15cc2dd85cd0b86 0x169c2c5866c80eb 0x170c37084dd0cd6) (w 0x15cc2d685bb0b9a 0x4cc4cd827a8b17 0x2b41a281f28baf 0x5c1b9808d017e)) (q (w 0x88c11d801f03de 0x136c33386510942 0x140c1a486f508fe 0x20cc1f984630836) (w 0x5c00885ad0626 0x2b60bf83db0036 0xfdc45f89f30751 0x2b61ed817f015a))) (q (q (w 0x17ac118837f043d 0x1b843a0882b0996 0xa3c32f87cf0cc2 0x255c275851d051a) (w 0x1ba426e866b0b4e 0x16b42e186fd015a 0x1d42c586f1049e 0x1a8c2b985bb0c3e)) (q (w 0x173400b80110036 0x66e06c819a815b 0x1b22056c3330159 0x1d437e83131066) (w 0x4400d85bb0c3e 0xe3a03ac0ad002e 0x2522056c0d906fe 0x20fa118c6f10dc2)))) (q (q (q (w 0xd1626c865f0f9e 0x8c22b9c4cb0dd9 0x232c2b288e100a6 0x7a423f83450ae6) (w 0x18bc00b801b0022 0x136433386510cbe 0x11144aa84428463 0x37c26786dc888b)) (q (w 0x8c42ce86ee8ae7 0x1d4400b80110036 0x1bf400b801b0022 0xb342cb42318ada) (w 0x1b02166c24f0b26 0x1b94028861f09e6 0x8c437485010af2 0x6c00880170dfa))) (q (q (w 0x5ec1ed88bc89e7 0x1ba422a801f06e6 0x1d42dd861f0462 0x6c00884f30ea2) (w 0x8c636086fd002e 0x188a279c3731179 0x13ca229c1ad08a6 0x59c00f86c907b6)) (q (w 0x45c42c44f382ca 0x13cc48186c90adb 0xc1418482b1061e 0xeb2279c60f0462) (w 0x240c43482310562 0xc3c27989e102d6 0xe6411883050612 0x162e04782ea89e7))))) (q (q (q (q (w 0x14ac41f847d08a5 0x1f3c11882b1102a 0x1562229c2a10b5e 0x8e4229852b87c2) (w 0x14aa2acc4f30462 0x162c00f452b8462 0x17a429584530476 0x8c415882af0ab2)) (q (w 0x130c307445389e6 0x35c06e851a89e7 0x17542e584448a57 0x24c40f4860e8ab3) (w 0xc3c182830908a6 0xfdc4db41e98462 0x114e1f989b68463 0x28a01bc03705d1))) (q (q (w 0xb5c44f40a380f2 0x16760b688ba8b17 0x26622d6c3fd0755 0x88424a45bb84e6) (w 0xb7403c82e88443 0x12561f983aa80f3 0x1760ee805d0381 0x4a0eec4c30935)) (q (w 0x1b12134c26905aa 0x3bc19f45c3822e 0x17361fc86c4867f 0x156647d83390ab1) (w 0x176627d84090541 0x171e2d386330b8d 0x1c922f2c1810845 0x17b616582d91196)))) (q (q (q (w 0x13dc33f85c70cf1 0x4fe09f814e8b8f 0x1b120a7c1691229 0x170c1d443ff87fe) (w 0x5a60b486a70b87 0x1ac05880290255 0x18bc3e787d68053 0xf842e140b188fe)) (q (w 0x1c841e284628b87 0x46c32245ef8292 0x52441986c48beb 0x17e608b88708bef) (w 0xea407f87bb0abd 0x209439688e30292 0x24a42f6455f87c2 0x132c39181490abe))) (q (q (w 0x13ea2afc8250e5a 0x1cb42af84db0fba 0x41c188455f904a 0x157c33882d908fa) (w 0x1cb424c84db0292 0xf841d34107904a 0x157c33882d9020e 0x1562083c1490932)) (q (w 0x26c19845599182 0x7f432c409b8586 0xefc2e089330466 0x2ac1f0840d081e) (w 0x1f6c19c8447042e 0x1ecc31787cf0c3a 0x1364330865f0cd2 0x1c6445e872102da)))))) (q (q (q (q (q (w 0x109416a82cb0e4e 0x132c39182d90e4a 0x133438e83150d12 0x26c322813d0236) (w 0x1cac1b3847507be 0x1b744198269020e 0x2094396814905b6 0x4be097840c8587)) (q (w 0x20dc28a82b9122d 0xa8c09788c11282 0x187402683390486 0x155c3d9862f0f9e) (w 0x198432f86690b72 0x1c8435384e10cd6 0xb0c0b2817502e2 0x1c7404d86450186))) (q (q (w 0xd9c23a84cd07be 0x1c644198269062a 0x41c39586dd0e4e 0xb64392842505b6) (w 0x1c8c412872d0292 0x1062026c6890996 0x1c841e283710efe 0x1b12097c1070e56)) (q (w 0x12a437f404d809a 0xb6439282cb09b2 0xa8e412872d0292 0x23c257871b03b5) (w 0x11f40d682a3048e 0x1ecc31787db088e 0xb2c26c86610cbe 0x52416c8725084a)))) (q (q (q (w 0x132c39188250e5a 0x41c395804d06ea 0xc0c2e6812e809b 0x722097c1490e42) (w 0xf142f7812f044e 0x4be0a48721020e 0x89e33585b9016d 0x5cc051864702a9)) (q (w 0xa2c11386890132 0x19140f380b28547 0x2640b980a3017a 0x26c151859d0d12) (w 0x11d41b386dd07be 0x19ac2dc81070e56 0x2094396812f09b2 0x17d2059c6ff0d8a))) (q (q (w 0xe4205ec3a90dd6 0x82c17482b312ba 0xeba151c04700fe 0x1a9c15186450236) (w 0x1b1431e83010b86 0xf8449f83e507d6 0x1c8c0a487270e32 0x19843d987f7009a)) (q (w 0x1cb4265812f09b2 0x7f2151c107104a 0x78e14881e31212 0x78c32c822b0465) (w 0x160c2ef85a90c82 0x170433087b30b02 0x1874207865f0f9e 0x1b120f1c4d90cd2))))) (q (q (q (q (w 0x91c047809910f2 0x103c0f1834d0d12 0x1c64353816b1182 0x1cac1b383150e4e) (w 0x1cb426c86690c3a 0x26c1518541104a 0x133438e80b307be 0x1c8c18a836708ea)) (q (w 0x134083872b0996 0x2f436240b3825e 0x17dc0e440bd87c2 0xe405e40b38166) (w 0x2cc1ad804d0292 0x78a05ec1070e56 0x1c8c393871910b6 0x1f3c0598333020e))) (q (q (w 0x19a430e89cf0cbe 0x209439684cb09b2 0xd1c3448169025e 0x4bc0a480b3009a) (w 0x136432f87cf10ca 0x1b1405e88250e5a 0x136059814907fe 0x120c059c1f90541)) (q (w 0x16e40b5804b017b 0x1afa083c4e10cd6 0x201a097c71704ee 0x52645780db004a) (w 0x98a051c3690145 0x165c3e6821f018a 0x11aa0b4c24f0b46 0x1d120e4c53b0c72)))) (q (q (q (w 0x78e1c8838f063a 0xf0a0fec4bb0b79 0x1842151c3c905ea 0x14435742c383d2) (w 0xabc17542e98d5a 0x12e44c642f58562 0xcce091829e863b 0x9321a3c4c30295)) (q (w 0xf6c236424d87fa 0xf0e1b0843286b7 0x8120e4c4570391 0x93c0fd420588b2) (w 0xf16181858a83f7 0x154a037c23700dd 0x2a0f2c23303ca 0x37c397400b800a))) (q (q (w 0xfd417c42338d7e 0x4c16142f9879a 0xffe0a0813d0793 0x4ac09481050415) (w 0x27423b83308867 0x28e04c80a2813b 0x16f2198c3cd1311 0x73416680270046)) (q (w 0x93c0d9857710fa 0x116a011c197084a 0x13343ae42cd86da 0x1b42223c05106db) (w 0x6041e18457917a 0xf0e223876d07b6 0xf0c235c8330da1 0x1db21e1c4470eda)))))))) (q (q (q (q (q (q (q (w 0xb32235c05108d6 0xfe436842cd86c2 0x11ac166845686c3 0x1443b6818107b6) (w 0x111c3b641818786 0xf0e0ba86d0859b 0xf6c1e183610839 0x1b421e1c2cd0a02)) (q (w 0xd8416644478ee2 0x1ad2223c44706c3 0x116c1a0856d08aa 0x1b440ba88330836) (w 0xb340c0869507b6 0xf0c3cb85030f2a 0xfcc22d4181888e 0x606166818107ee))) (q (q (w 0xd84368817505e5 0x5ac03841818302 0x1860b8806080e3 0x47a1a0c3f90db1) (w 0xdc40ba84190caa 0x232c3d485210e9a 0x1e3c16582d90f32 0xe9c1d589b7041a)) (q (w 0x168c31a8405098a 0xd041d580ff0f9a 0xeca1b0c1210683 0x200c36c43b387b2) (w 0xc8408886d88787 0x8cc097817f0272 0x135c3ec80d301be 0x1c5c2638767104a)))) (q (q (q (w 0x1740c785bc8643 0x176212843b049e 0x209220cc361025d 0x24402e444786c2) (w 0x1e3c41284470d7e 0x105c177405d898a 0xacc1a080911172 0x209420c84e500ba)) (q (w 0x4ea02ec7170642 0x4ee26387670f46 0x1c5c02e83218eee 0x183c01f81c080bb) (w 0x4b4065896d00be 0x131c26286bf025e 0x17e02e843b0e2e 0xc8420c843b0381))) (q (q (w 0x3f40068035007e 0x174065805f0242 0x209426384d70fb2 0xd8419040358e2e) (w 0x27dc307403f904a 0x5fc43980910406 0x4bc26284d70fb2 0xd43cc803f0d7e)) (q (w 0x1c5a01ac3c30e2e 0xd601a87770276 0x18d42d3867b0a59 0xfd4198403f8c6e) (w 0xfec1d9405d87c6 0x174211842107ea 0x54a02ec6d902f2 0xd641b280ef07fe))))) (q (q (q (q (w 0x44430789450516 0x8e428280ff022a 0x105401a84050a42 0x27a02fc05d082e) (w 0xa2c40e81550152 0x34c066814100c2 0x1e00a860f000e 0x1c00681410155)) (q (w 0x8e41f1836506e6 0x105401a84050a42 0x17c02e84170826 0x1dda003c6d906b2) (w 0x1c4124015916e 0x81c0a28888800f 0xb1c1f683ef0f1e 0xb2c17783a50566))) (q (q (w 0x4443078039010e 0x1ddc1bd86d9022a 0x251414680070ea6 0x1ecc01a85210472) (w 0x1f342d285230b3e 0x101402e80ff104a 0xb743074039916e 0xcfc09882ed01ce)) (q (w 0x195445886d880bf 0xcfc02f807d0c1e 0x1e3c1e280e50516 0x1c1c480350472) (w 0x14840bf824f0072 0x1e262840500ba 0x1e6405a84c50f1d 0x1e4128035000e)))) (q (q (q (w 0x1e00384c70ecd 0xe6172832b113d 0xd8444c87a10eed 0x1afc01a8825092e) (w 0x1e2638767000e 0x210c4f380db03f5 0x168c31a857d0b3e 0x17e0a0854480bb)) (q (w 0x1e4a030c22709b5 0x9c0f1409f800e 0x15f42f9890f039a 0x164c2cb85990f76) (w 0x5440d9884b04c6 0x1e4a054c37b049e 0xe82055c717092e 0x98c0e580e10a36))) (q (q (w 0x168c421857d04be 0x6cc3a987a30b3e 0x1cbc12781510e2e 0x1c5c4fc80ab06f6) (w 0x66405440cb8e5e 0x2ac065890f01b2 0x2a639787170366 0x164c3dc83e90705)) (q (w 0x27c3c280d904c6 0xfa43c240ab849e 0xb2c22840cb813e 0x98c2c987b91116) (w 0x3363cc80cb049e 0xb2c227847d13b9 0x1e143dc87cf1116 0x97a07ec0cb013e)))))) (q (q (q (q (q (w 0x1e8c07e859309d6 0x38428d81ad049e 0x6b40d881af019a 0x1cbc3cc80ab0ea6) (w 0x97c1d081ca81fb 0x167c2d188430afa 0x1e8c070851b04d6 0xbaa09dc24f0ea6)) (q (w 0x17fc2be81cd00ca 0x98c06682b30b2e 0x2ac07e813b1096 0x93c1bd826f0f26) (w 0x1cbc05487990196 0x125c04f87850e2e 0x1e4c26487170f26 0x183a04fc7a3029a))) (q (q (w 0x52054c1190226 0x5626a8767013e 0x27c3bb88b70b75 0x2ae07884d50ece) (w 0x1e62065c1191371 0x1ffc3cc40cd8952 0x33207ec3110366 0xf841d482cb05b2)) (q (w 0x27c3bb801501fa 0x1d9c055871709b6 0x9d436f401589aa 0x1ddc45b80150f56) (w 0x22cc26a8767013e 0x140a481b6802b 0x190c11c82128157 0x414002818913a2)))) (q (q (q (w 0x183c16f83ae819b 0x24941f080cd0042 0xa0c14085c1124e 0x7e4441875501a2) (w 0x1b6407f87990f46 0x41c08280ab0e5e 0x120c00287a30eee 0x169c29a88830aae)) (q (w 0x5ac33585b90542 0x197c3dc87cf0922 0x23ec41440cd89c2 0x15d42c186490426) (w 0x249c49281bb0ade 0x3343aa82830502 0x1f3c3a086690c3a 0x41405581f90cbe))) (q (q (w 0xa8429a8005020e 0x155c2d388830b72 0x5ac24184e10cd6 0x33621288348157) (w 0x1f8a026c04d0e5d 0x2340df40fd82ea 0xc4c134410785b6 0x50619d84428277)) (q (w 0x5360d9831d0b8d 0x9b417d80c504cd 0x16cc3dd839d0af6 0x93c11c85af0b62) (w 0x6c42168070818b 0x15f431581cb03a2 0x1cd406282a102d2 0x13ac28e8533032e))))) (q (q (q (q (w 0x1dbc11c824f01ca 0x14cc03840c5840e 0x81c12780e509d6 0x8e40e581b103a2) (w 0x1fd41c24071832e 0x1c400182fb043e 0x14740cb81690afa 0x8e412780e509d6)) (q (w 0x512038c2070ede 0x16bc24287cf0e82 0x24fc03882a1102a 0xa3427580c508ca) (w 0x1dbc127820701ca 0x2562038c2390e6a 0x8c400c40c58202 0x43ad415188a6))) (q (q (w 0x140c42f4169899a 0x28e0b980a28333 0xb0a0d7c07d12c9 0x27c3b341b181ce) (w 0x1744fc41bf8eee 0xfd402f405d849e 0x6d4125821880bf 0x8620e0c2150916)) (q (w 0x85424581b511e2 0x7361e8881a8397 0x1afa0e8c93b0a7d 0x273c4744015802a) (w 0x84e2b4876883c7 0x1ed20b4c1690ed5 0x1c3c24215851a 0x89e45588928433)))) (q (q (q (w 0x132118c93f03d5 0xa3407241838306 0xf34009424b84a2 0x14404f426787b2) (w 0x27e1ed85e480a3 0x1d9a137c2110219 0xb7e26382758986 0xe2418ec4c3037d)) (q (w 0x13c005432185be 0x1f3444382630017 0xcae12785a70a52 0x1f320f0c28f03c1) (w 0xf8407f84fb0b42 0x19fa198c3a7075a 0x130c35f43418656 0xdee261821886c3))) (q (q (w 0x93c136800b04d5 0xe7607f83ae8017 0xd428543a18f9a 0x139426181c3074b) (w 0x130c4b58218875f 0xf841a084fa8767 0x63c15881130756 0xcc422481d903be)) (q (w 0xebc1d9847d094e 0xd8413b84e513d6 0xe6416f84c9009a 0x7120efc0750642) (w 0x45c47f41c5849e 0x3c6078804c8683 0x64a1d7c0b70d1d 0x12d42518431069e))))))) (q (q (q (q (q (q (w 0x1d0427c85c1028a 0x12143e787b30ca2 0x16c42da8459090e 0x1415088150b5e) (w 0x19940df41938472 0x77e26184c703be 0x15e16e805705d5 0xd3e00e80190791)) (q (w 0x212a1d9c4e70b35 0x16520fec1a103fa 0x129444f43c3851a 0xb6418e43c58896) (w 0x3416480568793 0x13941e28378801b 0xd0c22881d7011e 0x3410e844b113e))) (q (q (w 0x47a02bc4c5098e 0xc743ff83a707fa 0x15c4a7800f0026 0x484225889f0686) (w 0x1314263800d03be 0xc12006c4c70792 0x63404484030236 0x1ffc16c89b3074e)) (q (w 0x131c101831d0ff2 0xc0c262882504b2 0x26ca007c00d060e 0x131c18e87f903ae) (w 0xc82006c00f001a 0x130c003800d0cca 0x3e1b2834e801b 0x1a02bc0d50f79)))) (q (q (q (w 0x1f9c3f740078986 0x221a08dc47f0632 0xfcc0b741d78b0e 0xb8c211841d06ca) (w 0x19fc31b889c83bf 0x18bc31085588407 0x87623f854d0aae 0x68615c81a10b79)) (q (w 0xd02183c0670865 0xa4c44d431d85aa 0x19ac29484bd0976 0xa4e06f86610fee) (w 0xc86233849f0861 0x1321a0c4d50099 0xdac0cc40fb81f6 0x1a1c1ae83768687))) (q (q (w 0xd76380851500d6 0xdae3d184cd0ebd 0x27743d8844110e9 0x3de07b804c86f3) (w 0x132075c0eb0099 0x134c02643c5899e 0x9ce139804c8793 0x9f213cc25904f1)) (q (w 0x96413d427d84b2 0x69e12c81a684f7 0x13214ac2950099 0x34402643cd8fb2) (w 0xf46473804c81a3 0x157213fc27f0099 0x9642e243d984b2 0x16e12c805a87c7))))) (q (q (q (q (w 0x8ca1f6c2590bad 0x54026423384b2 0xae44308384802b 0xe4425f889a809b) (w 0xb4a012c027004a 0x8b440c402781b6 0x14bc47d4259836a 0x46c1f5893f1352)) (q (w 0x13ac14682010a36 0x27540808105046a 0x46e3df87ed01be 0xb4e00c801306a5) (w 0x108a007c359001d 0xb8c03488d10be2 0xb6c02a83ac80d3 0x3a403a82b080ab))) (q (q (w 0xc2a1a9c12101ea 0x1540e680f901da 0xc121f7c365057e 0x48407a80e900ea) (w 0xfbc08f83aa87eb 0x1541fa829901da 0x1560e68365057e 0x47c24a813b0759)) (q (w 0xbaa08fc20d02a2 0xd4c15783ad025a 0x3a407a805502a2 0xa62074c12100ea) (w 0x54408f82c306e2 0x15407480f901da 0x50c1f9801c81d3 0xa6423d811e81db)))) (q (q (q (w 0x54410680ed06e2 0x3a41cb82c500aa 0xe5c16280ed0586 0x1540748151041a) (w 0xf5c134405587aa 0x1141a740e98796 0x4c2022c2e3119e 0xc12076c07d0232)) (q (w 0xa207ac0ef01ce 0xa2411e80a106a2 0x174c2c785371282 0x21a2014c3870ba2) (w 0xdd443882e7058a 0x1182050c69101e6 0x168c2e380f98c6a 0x7ea08cc88708fe))) (q (q (w 0x93c4f38297005e 0x4b61a38776823f 0x25f207cc0f90b45 0x3c409c413b842e) (w 0x50e1ea87848273 0x53e312814f003d 0x5463dc87cf1009 0x1f3c1f4847f1009)) (q (w 0x272447441fb8f72 0x185429189cf0cfa 0x11fc0a8839f11b6 0x1c5a0a8c3e707d2) (w 0xa34205420d899a 0xa662658716852f 0x264215fc0510e0d 0xb1628186c307f2)))))) (q (q (q (q (q (w 0x25604a80f702b1 0x2a07bc1f710f9 0x8b4250400b81be 0x2ce059866e83ef) (w 0x14f425a85c90889 0x1f32171c92709ee 0x151a173c887009e 0x17a21a3c395062e)) (q (w 0xcfc07880d101da 0x1b0a076c11702e2 0x32c07a4353917a 0x20cc0b7827b07da) (w 0x3b408b831d0e2e 0x1c5a076c6db0d86 0x20e4076816f8986 0x7960f2880e81db))) (q (q (w 0x11c2f48043006d 0x1c0438789410a2a 0x12ec21a40378692 0xdc15a831b071a) (w 0xa54134827f031e 0x34438b83cf07be 0x104406980df01ae 0x18744ad81d1081a)) (q (w 0x19a42ab87f70f66 0xef426e866b0cc2 0xa6438586db0e1e 0x1a94106870502d6) (w 0x10e0b7871501da 0x19c38689050251 0x250401b851505b2 0x5640b9868706a2)))) (q (q (q (w 0xa54068827f0076 0x1c5c06980df01ae 0x256c0e8840d0822 0xa6438587010e1e) (w 0x19ac2ab804302d6 0x197c31786610fee 0x1a9426e86690c3a 0x1c140b7871501da)) (q (w 0x24840f24037841a 0x1c0438784070b82 0x230432f87cf0932 0x1c5426e86690c3a) (w 0x1c141e086a502d6 0x8ac4074047841a 0xa7c02480730402 0x37c28f8915009a))) (q (q (w 0x19ac29485570b72 0x5ac26e86610fee 0x88c441835c809b 0x137433585a7101e) (w 0x1ce0b580bc80cf 0x494095804900cd 0x134068866b0aae 0xfac4d489410a62)) (q (w 0x1c5c4198047081e 0x1374334861d02d6 0x5bc38a80370782 0xa6438580ed0d4a) (w 0x1c3c380820d0e0a 0xc1c34340678d86 0x9fc01d815902e6 0x19c06980dd078e))))) (q (q (q (q (w 0x26a448d8531009a 0x11c20783eb1282 0x187446080370782 0x19ac33485b90aae) (w 0x1c2c380870f09ba 0x834382816b0532 0x5bc38a80ed0d4a 0xb1201bc6c30086)) (q (w 0x1c5c01b870907b6 0xddc06189d6806f 0x88c278823b0d86 0xed448a8049101e) (w 0x1c0406f82930a3e 0x19ac2ab82990e16 0x1c1427086610f66 0x268a01dc16b041a))) (q (q (w 0x1c04387803b0462 0x187447d866b0b72 0x83438284dd0cd2 0x1a9401b8713078a) (w 0xa4201dc71701da 0x16ac14f8321124e 0x1d1c2dc864b0cf6 0x18dc317863501be)) (q (w 0x23042ac81d10822 0x1fdc212821d08fe 0xc8441540438f66 0x249c1f283eb0aca) (w 0x1f3c41f86510486 0x185430d85b90c5e 0x1094380870f0c42 0x11e23f82990e16)))) (q (q (q (w 0xfac20381f71055 0xe8c440840e8093 0x19ec19089270092 0x10c31786350c96) (w 0x11c46088fb0ab2 0x1c14380870f0f66 0xa643858425041a 0x18c42ac404388fe)) (q (w 0x109423f80430c2e 0xec38a800d0e1a 0xa6438587010e1e 0x1c1401b87130732) (w 0x5ac07686a5041a 0x77a01dc0ed0d4a 0x1c5c1ed85010da6 0x1c0a021c03b0e12))) (q (q (w 0x142434384f102ce 0x3c1a9404787c2 0x11c41f870d118a 0x137432f87cf0da6) (w 0x1c5c1ed80430e2a 0xdc389803b0e12 0x1c1415f80ed0d4a 0xf5c4224037841a)) (q (w 0x10e17389d08077 0x70c27f827909c9 0x93c12c811a808f 0x15ac17a404982d6) (w 0x19e03d8036809b 0x1361cc86fb0099 0x1ee2d3826f110d 0x2f61128201053d))))))))) (q (q (q (q (q (q (q (q (w 0x6a2061c31b0765 0x35e25584b30482 0x1a4a016c02d09dd 0x1ac2076c68102d6) (w 0x54a08dc16702da 0xea075c13d01d6 0x24417a403b8a06 0xac42b682d2824b)) (q (w 0x4a6182830f0612 0x18ea0acc375056d 0x7c01b812900c2 0x130c3a882af02b2) (w 0xaea030c2c30562 0x404082831f01be 0x56c0c38977100e 0x233a094c183032e))) (q (q (w 0xc14303857305c2 0x140c2618751099a 0x27c04941598586 0x18ec281837105d6) (w 0xb0c26187510252 0x189401b85eb0c46 0x24c16584a88127 0x130c3a8862309be)) (q (w 0xc2c0cc4093806e 0x18ec02a83710592 0xdc2f580930252 0x1d4417e86230c4a) (w 0x24e26582c30986 0xabc03a81210c1e 0xc0c28180d6813f 0xb2419683710c1e)))) (q (q (q (w 0xe64161856b00aa 0x183a04fc09f055e 0x27e04f80d78996 0x181a094c579055d) (w 0x187c094816f80a2 0x6a4255409f813e 0xabc00682c303de 0x4a427f860e8253)) (q (w 0xcb418182c306ce 0xce441b41298592 0x197c317842502d6 0x7fc26c86690c3a) (w 0x1ecc4478561122e 0x188c26c86610fee 0xa940f4856b00ea 0xc542f582af0566))) (q (q (w 0x18ec09487510592 0x27e0b78607013e 0x27c094c4cd0c1d 0x484049409f81ae) (w 0x35e307820900ea 0x203a0b7c06b085d 0x245403281db0446 0x1334372418782d6)) (q (w 0x56418941998ae6 0x118c172806505aa 0x18ec28183710012 0x130c3a88199030e) (w 0x27c0c6818b0586 0x82406b80750c1e 0x49403040098c1e 0xc1418781290776))))) (q (q (q (q (w 0x18630780090612 0x23c1b8814f0c75 0xac417a82e500ca 0x189430380df013e) (w 0xeec04984c30ea2 0xc24182830f0252 0xb0c030860f0012 0x24e028836a80eb)) (q (w 0x22007c371001d 0x130c01a40098036 0x27e08d80ec806b 0x112040c17d0101) (w 0x1540f6404592e2 0x3b622c887681af 0x61208dc0e10341 0x5ac1134125832a))) (q (q (w 0x9606e8024829f 0x139406ec277006d 0x616122803682b3 0xda0c3c247006d) (w 0x8fc01b418b8482 0x22e0458036831b 0xda047c08f006d 0x21401b40918122)) (q (w 0x1fe03f8036810b 0xda0ccc1bd006d 0x9cc01b40898112 0x6a60ec80368343) (w 0x69a01bc1db006d 0x70c13c41a78386 0x70e0e1827a837b 0x54202bc10100ad)))) (q (q (q (w 0x247c2e0415180a2 0x23c4025875501fe 0x5ac150829f00e6 0xc2418783bb0562) (w 0x1d43078009060a 0x169c2dc85e7054a 0x137432f87cf0cd6 0x1d4403086250252)) (q (w 0x7e4025407389e6 0xfe4158839c8097 0xeec039863b0d92 0xc140948309061e) (w 0xa7a03ac60f0012 0x7a025c8130096 0x1d4025816706b6 0x19ac2dc86c907f2))) (q (q (w 0x179c039863b09ba 0xc3c1dd82c3054a 0x183c00483050612 0x189427987510252) (w 0x244175400980c2 0x1861b88936803f 0x10ca039c2290e75 0x23b41d540758aa2)) (q (w 0x10e416082c7023a 0x1e7c0068790823b 0x158c00181a28253 0xa3c28e853b021e) (w 0x98413184eb051a 0x9ac005826d0372 0xe29485a7049e 0x1afa0d1c09105d9)))))) (q (q (q (q (q (w 0x44400441d188be 0x1fc0044111822a 0x664227407f8112 0x248c058408985ba) (w 0x232a08ac7cf107e 0xeac16583e102be 0x63c01b415f875a 0x226c11181d9835a)) (q (w 0x14a4150888713f2 0x76e12785b90b4e 0xe640efc2130f09 0x255c03d83b683cb) (w 0x714173829d057a 0x14a42d385b9049e 0xc4017882280f7 0x7a60d98118805f))) (q (q (w 0x19aa0f6c479128d 0xfdc1af41ef937e 0x64009800883ef 0x2140044013803a) (w 0xc94180401980ce 0x19e0c08798803b 0x672042c0a70025 0xad444240a78476)) (q (w 0x4e60bf81388303 0x6c00880170011 0x2440d081388023 0x7c163804c802f) (w 0x1fe40cc82d90122 0x10cc05788128037 0x155c002834d0602 0x1360b584dd0cd6)))) (q (q (q (w 0x5cc04b81850181 0x1361a8804c812f 0x2be12b837f0cad 0x2fa060c09b034d) (w 0x2160b9836f010a 0xd8c00940bf830e 0x4e60c3836f010a 0x13ea0c2c13d0031)) (q (w 0x6140b0413b8276 0xe54017851282c3 0xb9c10f800b0a86 0x2b6056824f000a) (w 0xfac20480bd1351 0x71417381b6817b 0xf0a0c2c5a704ba 0x1134053419984a2))) (q (q (w 0xd2c00e40a783ea 0x16d20cec7ef102a 0x101c118801d093a 0x7840ce41a787d6) (w 0x4da0cec19901c6 0x920f0c171022e 0x16c40c488430fee 0x740f5814f00ea)) (q (w 0xefc4d4858d0baa 0x5ac06f81990782 0x6640d3819c803b 0x69203ac3c1077e) (w 0xfac0ce414f8062 0x37c1e083bf003a 0x23c0ed401d82d6 0x241c053867f0d2e))))) (q (q (q (q (w 0x1400e84590252 0x1e7c00e412982d6 0x1d41f5829a803b 0xefc11a8199033a) (w 0x17e436b40758782 0x21aa0cec0a70d3a 0x80414489af009e 0x67424384851352)) (q (w 0x1d406980d901c2 0x159a027c24f0f3e 0xc742fc865d0146 0x5b434e86d71066) (w 0x4a426186bd009e 0xd3428c404f800a 0xfac3f78319102a 0x13c26187a680eb))) (q (q (w 0x3660b98138809f 0x38614f88170015 0x4a60ee82b903f9 0x1d3c3cf84eb0a36) (w 0x8444de419d849e 0x123427d88150cfe 0x4a414441a587d6 0x4140ce81a51352)) (q (w 0x5ac3df89d50202 0x130c3a7879f01be 0x3e437b4129849e 0x93c4318957036a) (w 0x22c419813881f3 0x5940b6869d0dae 0x1d643180748117 0x24dc3ff83490f8d)))) (q (q (q (w 0x20ac49f80750f2e 0x1d3c3cf849909d6 0x1d61478091049e 0xf40ab83b9074d) (w 0x7c4a7896d1272 0x24416c801b126e 0x221c0ec82628037 0x19fc11185a70a52)) (q (w 0x13ac49f84fb102a 0x6c3cb886301f2 0x21bc0cc828b051e 0x244127874f0f3e) (w 0x1d407c8796803f 0xa2c147828d0036 0x1af4045801f01c2 0x1d3c1c483990252))) (q (q (w 0xefc1e0804f0986 0x71c0a7401b877a 0x7e421873704ca 0xf64d380850d39) (w 0x20ac100801f10d9 0x6641e083bf1352 0x88c115803c803f 0x384437403d9272)) (q (w 0xd341478518809f 0x12243f780e3102a 0x7e0cc801f07d6 0x24e44d380bf0d39) (w 0x155401288ae80eb 0x169414488430fee 0x6944ab89a90b3e 0x1efc00f8101020a))))))) (q (q (q (q (q (q (w 0x6c2a4401f849e 0x9a44a6834e8037 0x5c41f640258022 0x22e00d87aa810b) (w 0x142c0ac80490d7d 0x1d4c3d187990f52 0x6c20284c70ece 0x7a05fc08b001a)) (q (w 0x5ac263876701be 0x1e643d187530932 0x78436c401f801a 0x4bc35f809101c3) (w 0x6c04580bf003e 0x7e04e80c08037 0x72045c4cd0f55 0x1e9c04587650e9e))) (q (q (w 0x55409e8008803b 0x11d404c80a30136 0xdd441981730cba 0x1bc0f3869d0dae) (w 0x138c09381970926 0x1e5c00880df03ba 0x1eac0458765003a 0x11ca00ec3bd0036)) (q (w 0x77200fc2c1003e 0x6c3d5801d00ba 0x1be0458764803b 0x26e36b81170ffd) (w 0x2763cb801d0d7a 0x1b5c0b8811707d9 0x2fe00e86bd01a6 0x94c31888ef0759)))) (q (q (q (w 0x1b5c08b850d0936 0x10141de87a7017e 0x7435e87ab0036 0x7c0e7878c8183) (w 0xc7449c801308ea 0xef405f86d71066 0x7435e87ab0036 0x76060809d00de)) (q (w 0x7400684c30f31 0x218c11782fe803f 0x19fc05e85c109f6 0x221c3dd85a70b5e) (w 0xb7c00e409d8366 0xf041df809c817b 0x2f426187a3000a 0x6e00d801d003e))) (q (q (w 0x106a00ec0550ef1 0x6c1bd401f801e 0x1eec1aa8114813b 0x169c441851a817b) (w 0x6e42c9867f0762 0x2f408d8319107e 0x1df4212824f0232 0x2fe1ec86b10e72)) (q (w 0xfe40ba8833003d 0x1e0c060c6d7003f 0x38e04e83bd0036 0x22f207cc4b70f89) (w 0xef44d0411586e2 0x1b5c04e801b0f06 0x5d40344127813a 0x1e0c09385070dae))))) (q (q (q (q (w 0x6e04e80e30036 0xd0c23181f70025 0x63405240698a06 0x56c4288022813b) (w 0x3fc1f0894a8047 0x1243de88c70f2e 0x5ac3a7879f0036 0x22c3b280df0f4e)) (q (w 0x1032052c7830d7a 0x18840f588fb127e 0x38e2aa85570b6e 0x104401883170555) (w 0x188444c838f072a 0x153c2ab88430fee 0x1fec449412781be 0x16142ea803d06a2))) (q (q (w 0x49c095806b0312 0x20cc08283eb00ea 0x1efc0cc88c7051e 0x6c43787ed0dae) (w 0x37c0b5874f0f3e 0x29404587650f56 0x279a01ec7830d7a 0x1d642187f70a2e)) (q (w 0x472094c5ad0025 0xe3c25f889b031e 0x37c00d88430fee 0x1784217851e823b) (w 0x1e7c2d8854f044a 0x21bc146828f0e9e 0x472097c0df02d6 0x4bc03a878d08e2)))) (q (q (q (w 0x1b5c00d87ab01be 0x1af4052808b0eca 0x197201ec03d0f06 0x1b203ac7d3092a) (w 0x440f3406d8022 0x29600882688117 0x2e2020c0110081 0x4408340b98022)) (q (w 0x3a600880e8820f 0x20c207ac01101e9 0x3e41c740118022 0x153c2a687f70f9e) (w 0x86c05280d681f3 0xe206bc50308c6 0xf6c060403981d2 0xf63d5803d0183))) (q (q (w 0x4dc09980e70031 0x39c00883ac8033 0x5c408b8131067e 0x3a601e80910dae) (w 0x4763cb87a703d2 0x27dc17688d30021 0x1a74046837502fa 0x9ac3dd85af016e)) (q (w 0xf412781b30386 0x1e5c3c1811d01d2 0xfe4179807481d3 0x3a436b817f022e) (w 0x4fc0364075807a 0xf2036c09d0116 0x32a01ec0750136 0x250415440758386)))))) (q (q (q (q (q (w 0x66c47e867f0406 0x46400581b90b4e 0x220c10a89588137 0x27612785a70a52) (w 0xb2c07f803f1195 0xfe23f833102be 0x42065c00d00cd 0x275c1d482850042)) (q (w 0x4ac07f810507c2 0x1efc17888c700ae 0x1d7406f86d101c6 0x1e4435a816b098e) (w 0x1400d803d001a 0x241c0ed867e80af 0x3e4095804900ca 0x126002816b01be))) (q (q (w 0x38e047825b0049 0x3a636580490d41 0x940b982230d55 0x1a3c4198893011e) (w 0x1ab405e80a70b5e 0x104197411988fe 0xbbc04b806d0516 0xda404c83290716)) (q (w 0x940b9809b0146 0x189c3408181011e 0x29c0dc81b50b26 0x10940eb8833017a) (w 0x46402486b70d66 0x11fc26680e90996 0x15c002801b0732 0xfc268801c8083)))) (q (q (q (w 0x4ac0cc816e803b 0x27c34982590f7e 0x1df43588005049e 0xa1201fc3d9046a) (w 0x28c05f800907c2 0x38c01287790106 0x1b3c419803f011e 0x743ac83d901f2)) (q (w 0xf400680410ef6 0x1243b3401d8036 0x86400687990d7e 0x6c01e801d098e) (w 0xf200ec03d000e 0xc542404025898e 0xea416180a50042 0xf842d686eb050a))) (q (q (w 0x231c07f81050202 0x1d8c1f186d50f7e 0x1e6c3a5801b004a 0x7435d878102d6) (w 0x10da00ec03d000e 0x1ecc3288145054e 0x16d41f583e50402 0x64c12580e50b62)) (q (w 0x5ac4498197040e 0x7a43c886b50f0e 0x86002824f0472 0x1aec3ca805d0f15) (w 0x1dea010c021004b 0x9400681e9000e 0x7400684c50042 0xe94272401d807a))))) (q (q (q (q (w 0xf2010c0dd0986 0x1d041804025898a 0x4c33f83150a4e 0xe6418e824d0656) (w 0x1d743688121000a 0x1dec0728201099a 0x1e4412780cb040e 0x843cc81970472)) (q (w 0x343c3800d0f2a 0x9401081e9007f 0x1ea2020c03d003a 0x15e3b18049899a) (w 0x1043c58021016a 0x9401e801d007e 0x29403281ec803b 0xa141d4812b0012))) (q (q (w 0xfac2d681270dd6 0x231c07f810507c2 0x1d9c3d182330f7a 0x130c36c84c302d6) (w 0x6c2618219098e 0xf41b0803d003a 0x24406e80e08037 0xb1c05440218986)) (q (w 0xdd40f982ef020e 0x2dc3c7869f011a 0x15f431a85af023e 0x168c3dd88430f66) (w 0x1e640d988870b3e 0xdec01084c3001a 0x6e01e801d0036 0x6c00ec14b0f55)))) (q (q (q (w 0x961ee80b88043 0x1e3a01ec1610261 0x11bc039403f89a2 0x17626187768083) (w 0x1b600684cd0f31 0x2772039c4c70041 0x11fc127826d0b42 0x6c287805c8107)) (q (w 0x78c20640978042 0x7ec0a886150702 0x1cc43af83e707d2 0x1443b3800d059a) (w 0x5ac00d802100ba 0x14403987590212 0x26600d802100ba 0x1d9c00680830599))) (q (q (w 0x8400d805d00a2 0x1b2c0b880188107 0xba406e808301fe 0x6c02e80510ece) (w 0x1d6404c81e90042 0x340398767059a 0x6c010805d00a2 0x20e2668762801b)) (q (w 0x174028800d00ad 0x82006c01b0042 0x1f42003c00d000e 0x5c406e801911a6) (w 0x174010400d8d96 0x131c3ac40198036 0x169c291867f0922 0x6401086c70b4a)))))))) (q (q (q (q (q (q (w 0x15c01a802080af 0xd40288018806b 0x25c26082188033 0x4840038021037a) (w 0x93c27640198032 0x1cc00686ac806b 0x1afa006c0190042 0x840038019008e)) (q (w 0x15e0368020808f 0xd414583dd0fa9 0xb3c085859f1086 0x1264292819104d6) (w 0x6c00c812d049e 0x8427f800d0366 0xf740114035800e 0x15c00384ff006a))) (q (q (w 0x1a7a011c00d0042 0x64411b80ff0492 0x8c36c803f1402 0x11c00d812d00ae) (w 0x9d4010400d801a 0xa1c10c400d801a 0x340ef80730d5a 0x6c00c80070042)) (q (w 0x1e00d812d00a2 0x982006c2e70a21 0xb343cc40198666 0x1f3408081848037) (w 0x10441540218b4e 0xd606f80828047 0x1dea01fc00103a1 0x107c003404180ce)))) (q (q (q (w 0x15e1e98068808f 0x9b417381b70031 0x35406d824f0382 0x93c4ab80c480cf) (w 0xa3c07b829c80d3 0x169c021897c80db 0x10e00384e10cd6 0x221a039c0ab000d)) (q (w 0x3c49b400d801a 0x169c14b800c8107 0x1c270866b0a52 0x36c06a8042812f) (w 0x203c0614043812e 0xe8c25083370e7e 0x8b4003879d090e 0x199c3e786510086))) (q (q (w 0x10e00384e10cbe 0x6aa04bc08f01b1 0x266275882b127e 0x1fc48a89c5019d) (w 0x3c49b8065011e 0x1dcc3c08035118a 0x112007c0070f52 0x1a7c34886930a06)) (q (w 0x201c0c781a9030e 0xa840b281670246 0x3409d88f107c2 0x9f400c81ad051a) (w 0x135c12788870f9a 0x19ac29485a70b72 0x1c270865f0f9e 0x10c0398041001e))))) (q (q (q (q (w 0x13d41f0890c801f 0x1dbc26d865f0f9e 0x3c22e84590f22 0xf8417b400f800e) (w 0x169c44383a1035a 0x6632f87cf0cd6 0x3e0238005001d 0x1b201ac0df06d9)) (q (w 0x137433585b90a52 0x82007c007001e 0x1374403866b032a 0x140038791006a) (w 0x14a40138020806b 0x62010c005049e 0x9e26e801985b2 0x3c01a8043800e))) (q (q (w 0xd40218798806b 0x1dbc010800e806b 0x19ac01a801b0852 0x1dda007c00709ba) (w 0xd40078021883e 0xa34034400f800e 0x241c3e6806d053e 0x169c2dc8149000a)) (q (w 0x1f3c33585290aae 0x1c0b584dd0cbe 0x24c3b74035801e 0x139c4a984f88087) (w 0x10fc1ab83270602 0x1f3c42986610912 0x169c443824f0cbe 0x12d40a040458cd6)))) (q (q (q (w 0x241c27b82e309f6 0x1140b38148808f 0xa8c023847f0392 0x177401783850056) (w 0x13ac100851b0bb6 0x70444182e7052e 0x1b403388231306 0x169c2dc8667049e)) (q (w 0x18bc33585290aae 0x197c3e78399120e 0x3c01a800709b6 0xfc42e5860c8057) (w 0x139c221833b088a 0x122c27b84fb096a 0x136c32f87cf0c5e 0xfc43d8402f800e))) (q (q (w 0x12242f1839106fa 0x27402385890062 0x1fdc2dc806d1132 0x1f3c483862f0cc2) (w 0x85406f802f0cbe 0x1c26d866b0a52 0xd41cc802b005f 0x13343ab402b801e)) (q (w 0x136c33585a70d8e 0x40174031800e 0xd4003802b0062 0x82015c005001e) (w 0x1d9c003878500aa 0xba010c02b006a 0xd401080510ea6 0x4a007c02b001e)))))) (q (q (q (q (q (w 0xf540e6833500be 0xec009402182ea 0x118c1ed808b03ee 0x1afc06b818b0a06) (w 0x27c027402b801e 0x133441986ad012e 0x1aec01586bf0d42 0x262017c00f0d5e)) (q (w 0x2b415083c10456 0xa3c146809f1182 0x1ab401786b7000a 0x16e441980970d02) (w 0x1fdc33585290b4e 0x1374334861d0cc2 0xac35886bf099a 0x1c00786af0d76))) (q (q (w 0x1aba015c00f0d42 0xbe0078007004e 0x704018c06d008d 0x1f3c01786b508fe) (w 0x16e42d385290c5e 0x1374335865f0cce 0x1c007802b049e 0xae003800f007e)) (q (w 0x136c0f780190d69 0xae00780070056 0x1c015803f0d5d 0xa1c3bb400f801e) (w 0xd64176402b83be 0x884031402f85ae 0x39c00482dd0112 0x6b407f833f07da)))) (q (q (q (w 0x1c26b88870f9a 0x1dca01ac00f0122 0x182022c00f0056 0xa2c186404f8122) (w 0x3a01dc03b0436 0x244041404f809e 0x3c4b186d480bf 0x13e0208045009e)) (q (w 0x18600380270ef5 0xd2027c045009e 0x169c048817f005e 0x77c24c84db0cd6) (w 0x13c3b68007001e 0x104462805e805f 0xba01ac02f001e 0xd426c877b0032))) (q (q (w 0x57401e4019800e 0xf840b180f302a6 0x4ec07f828b0286 0x5e43e6820f00f6) (w 0x1b642d3810d0f9e 0x24c26d866b0cbe 0x1c26680050f1e 0xbe007801903ca)) (q (w 0xe6401ac05b037d 0x3a017c02f0032 0x1344017403d81e6 0xbe00c8399006a) (w 0x6401783990035 0x97c0168260805f 0x92016c00f0242 0x225c007869101e6))))) (q (q (q (w 0x5b41f083ab0eee 0x84410b82a109f6 0xb4146800d041e 0x1b413582e7120e) (w 0x16e42d385290f9e 0x2604335865f01fe 0xe2421d802f09ba 0x1c2568007049e)) (q (w 0x1762012c43b005e 0xdc0068223042e 0x2c056818f052e 0x40c0d687570656) (w 0x244021806d04d6 0x169c29487f70f9e 0x19ac330865f0b72 0xbc007812109ba))) (q (q (w 0x1c12780250876 0x4a2012c007004e 0x1a013c117063a 0x3c26b808513e6) (w 0x133401e86d9000e 0x1ee43e78378805f 0xfa426e865f0622 0xe6c0584035800e)) (q (w 0x1f341438763068a 0x136c335865f0b4e 0x1c01a8213001e 0x940df801b00a2) (w 0x35805e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8120885333),(1,71946615462322433109485013691412054040),(2,67),(3,983093),(4,9798992004),(5,1396163169189535765),(6,767554864654552587065868255272),(7,1245237),(8,118210855846020),(9,14631420108),(10,16911859736),(11,123705326207016),(12,459419944321720360),(13,15436791910),(14,16644751480),(15,1139534415548571807),(16,123709353615508),(17,500914421603244913353435305122192305782825),(18,15502581800),(19,118211191496857),(20,63331308279165466588157442845904941668255772596136906351931467902182674808838),(21,1085485168208904278),(22,93090387433575947713044486),(23,1744949),(24,7748766930388495693197006455873582),(25,8120885315),(26,117653583077416),(28,76472970819354333479076048),(29,1441290985154552013),(31,83571004596248),(34,963831899351597109),(35,115465624137406451854721068),(36,16107872368),(37,96718530158654018220662806),(38,299613529620355535199514337297),(40,712789),(42,15101255893),(43,9335137992517187461333),(44,123709487833223),(45,1139537705760907317),(46,16711860310),(48,1008924520876867637),(54,175942530408493),(55,16643981396),(56,529872492695226070266752081944),(58,74961333636718766017912873),(60,1040445876286398599),(64,84122707042437),(72,10268778536),(74,8117414157132810461236),(80,72845676797599097536823312),(81,112710613344391),(85,4464589503479815667737),(86,841892929828687448547950764056),(87,1860053722890674195),(89,175929980985376),(91,175928370339857),(93,25300475926),(94,1860104851188146229),(96,1139547060267835512),(99,1860040527677202491),(100,13288669265),(102,544994935452770372),(104,118208171499572),(117,8117414157133750100020),(118,277332120254960645426268094510),(120,10268876852),(122,112710210723974),(125,14295408692),(126,1153045213625295007),(136,87421443301508),(138,8892344074404871012511),(141,3726683702385613094917),(146,6287809446716622969688733140688914),(150,14362280022),(157,1720441584417677359),(163,84122639843412),(166,66527836299305),(180,1139536064412590180),(193,1026874044844417049),(194,130870130980293949803085828),(207,13134568224772871004165),(208,101715093651496),(209,114362498097192),(215,828750303037956231),(216,1080948033208762500),(221,10847144907794660253702),(223,16913187028),(224,15681344921750932439087),(225,136351857418281),(226,238048294379561),(229,15681453008141989330991),(233,207263780880409),(234,66526762426390),(239,15034138720),(248,66527366406185),(250,175929444540433),(256,1842030525804879918),(258,33854018585804027250196524),(261,15089819494548301324294),(302,170427859460137),(307,123709890871429),(320,170428396429350),(323,139104395993241),(330,16980090932),(331,169328750534676),(340,1837678660996923463),(342,1153045213557809305),(356,1026937276964839556),(358,139103657705574),(360,1468220762757849094),(371,20804182023),(380,1153045214363517087),(381,1333091880732368901),(398,118211392823449),(404,13758939272),(405,15975267724133226807320),(415,87971199107205),(416,1744948),(419,56497869158019043824793587025449263124),(449,188022797295635),(471,11806871049466463027241),(472,8194856082979735404881305390972934),(482,2072628),(484,1876020),(486,983092),(488,688180),(502,9150305720623023947829),(512,2150175606465360032561456914800686),(531,1860113647817908249),(533,2251602510973310830817941712748588),(537,123622995615119364820508680),(554,66528036986897),(557,1035947774888738918),(577,66526963531801),(583,13503521126143398363182),(596,207264854622249),(600,188022595969046),(629,1819512527668027438),(638,14094924821460748582982),(649,1769950938648330244),(650,1787965337157812228),(653,1823994134176776196),(659,210014305001551),(660,3547445),(661,14942245541958624911366),(666,170432422879279),(668,3547409),(677,3350807),(683,3547417),(685,1153060607929049247),(696,3252519),(703,3547433),(717,262472306053458114634320543810),(723,3547447),(732,3547457),(735,1612345298024325127),(736,25636356155),(780,544988887534764064),(782,3514721),(791,3383655),(808,3481969),(822,66524480446484),(837,1013431975909367967),(904,66528037167136),(928,25636380763),(931,123314603042287727034376258),(938,3910984495093021786156),(984,25636356179),(985,3416421),(988,3383639),(998,20804182038),(999,3383679),(1019,3416405),(1029,981901280825409620),(1031,66526963433497),(1041,169328347742228),(1042,2039860),(1045,262470492037476332793191841836),(1049,139102919516319),(1053,7896039713597162946600),(1055,210014305050718),(1063,10805780576),(1073,33551491928950896100589612),(1082,1540284404713799750),(1089,20803952659),(1091,20804182054),(1103,1026937277233332422),(1120,1585320401255964704),(1129,101165808427141),(1155,3129451),(1160,14094897806459651350560),(1171,25636487227),(1183,14942340134597927993410),(1184,14610298741271156064322),(1200,1153045213557817503),(1203,118208171401311),(1206,1026937276561793160),(1215,210014841978902),(1224,1153054010859307228),(1236,123314344747336099095494722),(1254,12544168821175965876229),(1274,828750302635278483),(1276,170431214952489),(1278,210014305050683)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2692196 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x218c49f82a909f9 0xa5c1d883c10402 0x2c00180ad0cda 0x3c09080050e82) (w 0x19843fb876f0eae 0x14a42dc806d0c5e 0x93c32f87cf0396 0x169c17386670eda)) (q (w 0xbc01a84dd0cd6 0x11a01bc007004a 0xdc015877308fe 0x16e4036862f001e) (w 0x93c32f87cf0396 0x942d386670eda 0x1c26e866b0a52 0xa5c215402b806a))) (q (q (w 0x2c05681cb0062 0x48400287670f32 0x169c3338399001e 0x93c31786610fee) (w 0x19ac29485b900da 0x136c32f87cf0e82 0xd600380250056 0xc74405831510c5)) (q (w 0xb43658833051a 0x19b2016c00f000a 0xb400580ad0802 0x140e580310912) (w 0x1fdc333800f0242 0x93c483862f0cc2 0x14a42dc806d0732 0x19ac2d382e70f9a)))) (q (q (q (w 0x136c32f87cf0e82 0x4ea016c0070056 0x116c00680f512ce 0xc74419829707da) (w 0x1d74368800b02e2 0x1f3407f8035005a 0x169c2dc84d700da 0x3c017866b0a52)) (q (w 0x136c32f87cf120e 0x1c0158399004a 0x68c07380108017 0x5fc1b883ed067e) (w 0x1c26b800f0f52 0xa1c3b1400d8056 0x360068784804b 0x332012c0250eb1))) (q (q (w 0x20ac15a83930646 0x146c1bf80af09ce 0xa5c00184eb0236 0x10fc00680250cda) (w 0x11c05e80d30912 0x48400284d707da 0x241c01786610fee 0x14a42dc806d0f9e)) (q (w 0x6412781c1110e 0xb9c333865f0c5e 0x19ac2d387cd01fe 0x1c005884f09b6) (w 0xe007802b0732 0x3c19f81b107d9 0x3a005c00709ae 0x3600384d707da))))) (q (q (q (q (w 0xea41f080c9081d 0x4d407380ef0022 0x70c007813702ca 0x1874001800709ae) (w 0x4600384db0cd2 0x4400cc0ff0175 0x1a0a008c00709b6 0x340b88003016e)) (q (w 0x16e4007811301ce 0x23400384db0cd6 0x44043807d0012 0x27e4030400d801e) (w 0x136c33585a7001a 0x4ca006c0070006 0x135c0e184db0032 0x340bf80070006))) (q (q (w 0x135c03a4011801e 0x240bf80070006 0x39c077800d001e 0x6fa006c00f0022) (w 0xcaa008c00d0996 0x1d5c0088169032e 0x136c335800f0242 0x340df80070006)) (q (w 0xcf443a4011805e 0x170427d87b1040a 0x441f4806d13f2 0x14a42d385b904ba) (w 0x197c3e787b90cd6 0x340ef800309b6 0x340224019800e 0x6fc4fc82cd00b6)))) (q (q (q (w 0xc26d866b0b4e 0x1c0178019080a 0xf040114019801a 0x1d0429380ad051a) (w 0x140368071038a 0x14a42d385b90242 0x1f3c33087f70cd6 0x136c33386510cbe)) (q (w 0x3c0ef80190006 0x1c01787570ede 0xbec4114023801a 0xe0c0928239030a) (w 0x1d7c12e83e90b82 0x140ef80230002 0x19ac294857f0b4e 0x136c32f87cf0f72))) (q (q (w 0x1c006802f0006 0x6bc005400d8032 0xc3e681c301fe 0x169c365817909ae) (w 0x424c800f000e 0xbc00680190022 0xe00384db0cd6 0xd02003c0770011)) (q (w 0xc412400b8006 0x2ac4fe8754801b 0xf12007c0030906 0xc1e440118006) (w 0x5600180148033 0xb44087854b0b9d 0x122421e82570b7e 0x534254826b04e2)))))) (q (q (q (q (q (w 0x18bc33585a70366 0x11fc11e40238cbe 0x164421981bb00d6 0x24fc4d485710a2a) (w 0x249c14089111282 0xf043aa82830b82 0x8f2012c00303f2 0x82c29587470b22)) (q (w 0x10441f58347009a 0x7e408280250c32 0x12c14f88830a6a 0x5ac48382a11182) (w 0x19ac2ab85a70b72 0x197c3e786610fee 0x9626e86690c3a 0x3ea015c0110f55))) (q (q (w 0xc14a402d8006 0xc600183cc805f 0x34201ac0031075 0xc1e840378006) (w 0x1060018754807b 0x3c2021c0030305 0xc04a40458006 0x13600181a0808f)) (q (w 0x5a027c00301d5 0x20400340038006 0x22003c0450262 0x6bc469811113ea) (w 0x1164b08012802f 0x1d8a00fc3db003d 0xbe4022405b80a2 0x3043d5404582ea)))) (q (q (q (w 0x144c10589cc80bf 0x166c1f8860b0c26 0x12dc27384430676 0x220c41f8105096a) (w 0x19ac2d3897f09ee 0x1f3c31786610fee 0x18623f84e10cbe 0x1b2a022c0fd0089)) (q (w 0x23419440638016 0x1d741d7802705b2 0x136c33580230b72 0xb6c0a340238d5a) (w 0x134048813512da 0x1ab408b80230032 0x282011c06f0016 0x136c33585b9016e))) (q (q (w 0x1abc0968773006a 0x9c0b88016804f 0x5e01186af0eae 0x640b580430051) (w 0x31c21280aa8047 0x13a42e089110046 0x1d0408281f90082 0x12c14f88830a6a)) (q (w 0x155c29c87cf0c3a 0x197c33485b90b4e 0x1d9426e880f0cd6 0x14005875b0ebe) (w 0x18c00b816b0086 0x2c3ac40178032 0x5200bc0170047 0xdc0034027899a))))) (q (q (q (q (w 0x7d4347811702ee 0x1b2c26d866b0b72 0x2cc388800e800f 0x1ab4007c04302d6) (w 0x197c2dc87cf000e 0x1d7c3b284db0cd6 0x1e00c80170016 0x16e43e7800f004d)) (q (w 0x1dbc26d866b0cbe 0x5c00387570eea 0x52003c0230032 0x10c012400b8022) (w 0x1e12002c019000a 0x1c00580050022 0xf2002c00d0056 0x2642002c00500a2))) (q (q (w 0x15c28183710072 0x443c740078032 0xb54133400f8032 0x1a2c08a8009113e) (w 0x1641b88175006e 0xb401040178032 0x4e01d80128043 0x15400380170db1)) (q (w 0xfcc00986d8800f 0x16e400383f907ee 0x1e26e80050cd6 0x1e00380110eed) (w 0x1c3b9801f0da9 0x1e00387a9000a 0x15436b83f9002d 0x5e0068007000a)))) (q (q (q (w 0xdc4022401f8d9a 0x1c3ba801f0a0a 0x1e9a00bc005002e 0x1e00b8007001a) (w 0xfc001c0030009 0xc35e4017800e 0x109c00d4003802e 0x25fc13881d30882)) (q (w 0x19ac2d383990212 0x1c26e865f0f9e 0xe6400e40038006 0xe0038003002f) (w 0x1b2c156855b0025 0x140c266803f0002 0x19ac2dc8005002a 0x144a009c00709b6))) (q (q (w 0x8143208469033e 0x12f412a80ed091e 0x9c419d8053042e 0x25fc0ea826d0962) (w 0x4240f8888303a6 0x19ac2d380330026 0x1f3c3dc86610f66 0x1c00784db0cbe)) (q (w 0x3400380170006 0xc02d80490007 0xdcc0224003800e 0x141c22a86d90d3e) (w 0xc0058499000a 0x17c00240078022 0x1e2003c00d000e 0x11c00480a30592))))))) (q (q (w 0x1db401783db009e 0x5ec010875700c2 0x115434883730d9a 0x101402e87770eea) (w 0x1cd40058003000a 0xe00c80070ede 0xc400180010079 0x0)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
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
  intro h14 h15 h27 h28 h32 h44 h52 h58 h59 h62 h63 h64 h78 h91 h100 h108 h116 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u63 (R u32 (R u27 Z1560 27) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2692196 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1085 21),(R Z2429 u127 127),Z3724⟩,⟨Z178,(R u21 Z1452 21),Z2812,Z3895⟩,⟨(R u27 Z515 27),(R u37 (R Z1888 u5 5) 37),Z3302,Z4020⟩,⟨(R u78 Z818 78),(R u57 Z2076 57),Z3517,Z4137⟩⟩,⟨⟨Z35,(R u85 Z1171 85),(R Z2486 u108 108),Z3764⟩,⟨(R (R Z326 u5 5) u15 15),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R (R Z2884 u52 52) u64 64),(R Z3919 u15 15)⟩,⟨Z565,(R u37 Z1912 37),Z3328,Z4041⟩,⟨Z903,(R (R Z2194 u44 44) u59 59),Z3575,Z4157⟩⟩,⟨⟨(R u65 Z70 65),Z1215,Z2613,Z3820⟩,⟨Z405,(R u100 Z1750 100),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3962 u15 15)⟩,⟨(R u78 Z648 78),(R u101 Z1985 101),Z3420,Z4090⟩,⟨(R Z988 u91 91),Z2340,Z3635,(R Z988 u91 91)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1311 u28 28) u58 58),(R u101 (R u85 Z2742 85) 101),Z3859⟩,⟨Z479,(R u100 Z1845 100),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z3991⟩,⟨Z773,Z2046,Z3472,Z4119⟩,⟨(R Z1041 u116 116),Z2382,Z3690,(R Z1041 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u85 Z1109 85),Z2439,Z3749⟩,⟨(R u100 Z183 100),(R u85 Z1487 85),(R u63 Z2823 63),Z3901⟩,⟨(R u27 Z522 27),(R u101 Z1894 101),(R (R Z3313 u96 96) u127 127),Z4025⟩,⟨(R u21 (R u1 Z849 1) 21),Z2117,Z3524,Z4143⟩⟩,⟨⟨(R u1 Z40 1),Z1189,Z2541,Z3776⟩,⟨Z343,(R u37 (R u1 Z1672 1) 37),Z2905,Z3926⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 Z1932 101),Z3339,Z4045⟩,⟨Z932,(R (R Z2218 u105 105) u108 108),Z3598,(R Z4163 u62 62)⟩⟩,⟨⟨(R u1 Z90 1),(R Z1229 u96 96),Z2639,Z3825⟩,⟨Z429,Z1763,(R u122 (R u121 Z2976 121) 122),(R Z3968 u15 15)⟩,⟨(R u78 Z698 78),Z2011,Z3428,Z4094⟩,⟨Z1001,(R (R Z2355 u14 14) u62 62),Z3644,Z1001⟩⟩,⟨⟨Z149,(R u27 Z1355 27),Z2772,Z3863⟩,⟨Z489,(R (R u100 Z1867 100) u116 116),(R u63 (R u57 Z3118 57) 63),Z4000⟩,⟨Z795,(R u100 Z2050 100),Z3495,Z4124⟩,⟨(R u85 Z1061 85),(R u63 Z2388 63),Z3701,(R u85 Z1061 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1130 21),(R (R Z2461 u44 44) u64 64),Z3756⟩,⟨(R u100 Z187 100),(R (R Z1525 u14 14) u62 62),Z2838,Z3908⟩,⟨Z539,(R u101 Z1901 101),Z3318,Z4029⟩,⟨Z894,(R (R Z2141 u44 44) u58 58),Z3550,Z4148⟩⟩,⟨⟨(R u1 Z45 1),Z1194,(R (R Z2563 u52 52) u58 58),Z3786⟩,⟨Z375,(R u101 (R u65 Z1698 65) 101),Z2909,Z3931⟩,⟨(R Z613 u108 108),Z1957,Z3353,Z4081⟩,⟨(R u27 Z944 27),Z2276,Z3615,(R u27 Z944 27)⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1242 57),(R (R (R Z2644 u113 113) u116 116) u123 123),Z3829⟩,⟨(R (R Z455 u89 89) u105 105),(R Z1787 u36 36),(R u122 (R u121 Z2980 121) 122),(R Z3974 u15 15)⟩,⟨(R u78 Z719 78),Z2026,Z3434,Z4098⟩,⟨(R (R Z1015 u28 28) u52 52),Z2366,Z3661,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨(R Z163 u36 36),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),Z2790,Z3875⟩,⟨(R u78 Z497 78),(R u37 Z1873 37),(R u122 Z3202 122),Z4007⟩,⟨(R u78 Z804 78),(R u100 Z2054 100),Z3501,Z4128⟩,⟨(R u85 Z1068 85),(R Z2404 u15 15),Z3712,(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1154 u31 31),(R Z2482 u108 108),Z3760⟩,⟨(R u78 Z288 78),(R (R (R Z1601 u91 91) u96 96) u127 127),Z2859,Z3913⟩,⟨Z547,(R u37 Z1907 37),Z3323,Z4036⟩,⟨Z899,Z2170,Z3569,(R Z4152 u62 62)⟩⟩,⟨⟨(R u65 Z65 65),(R u32 Z1200 32),(R (R Z2590 u113 113) u116 116),Z3810⟩,⟨Z400,Z1732,(R u57 Z2925 57),Z3935⟩,⟨(R Z617 u108 108),(R u37 Z1961 37),Z3399,Z4085⟩,⟨(R u27 Z956 27),(R u101 Z2317 101),Z3619,(R u27 Z956 27)⟩⟩,⟨⟨(R u65 Z118 65),Z1288,(R u37 (R u21 Z2716 21) 37),Z3835⟩,⟨Z469,(R u100 Z1799 100),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R (R Z3979 u15 15) u62 62)⟩,⟨(R u78 Z723 78),(R u100 Z2042 100),Z3441,Z4115⟩,⟨(R Z1037 u116 116),(R u78 Z2370 78),Z3668,(R Z1037 u116 116)⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z1441 u91 91) u96 96),Z2796,Z3883⟩,⟨(R u78 Z503 78),(R u37 Z1879 37),(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64),Z4012⟩,⟨Z810,Z2061,Z3509,Z4133⟩,⟨(R u21 Z1078 21),Z2415,Z3718,(R u21 Z1078 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1103 85),(R Z2432 u127 127),Z3742⟩,⟨(R u100 Z180 100),(R u21 Z1456 21),Z2813,(R Z3897 u15 15)⟩,⟨Z516,(R u101 Z1889 101),Z3304,Z4021⟩,⟨(R u21 (R u1 Z836 1) 21),(R u57 Z2080 57),Z3519,Z4138⟩⟩,⟨⟨(R u1 Z37 1),Z1182,(R Z2487 u108 108),Z3769⟩,⟨Z331,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R Z2885 u52 52) u64 64),Z3921⟩,⟨Z566,(R u37 Z1913 37),Z3331,Z4042⟩,⟨Z906,(R (R Z2195 u44 44) u59 59),Z3577,(R Z4158 u62 62)⟩⟩,⟨⟨(R u65 Z71 65),Z1218,(R (R Z2615 u52 52) u59 59),Z3821⟩,⟨Z406,(R u100 Z1751 100),(R u122 (R u121 Z2973 121) 122),(R Z3963 u15 15)⟩,⟨(R u78 Z651 78),(R u101 Z1987 101),Z3424,Z4091⟩,⟨Z989,(R (R Z2352 u14 14) u62 62),Z3637,Z989⟩⟩,⟨⟨Z139,(R (R Z1312 u28 28) u58 58),Z2753,Z3860⟩,⟨(R Z480 u14 14),(R u100 Z1851 100),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3992⟩,⟨Z775,Z2047,Z3488,Z4120⟩,⟨(R u21 Z1044 21),Z2383,Z3694,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1110 85),(R (R Z2456 u44 44) u64 64),Z3752⟩,⟨Z184,Z1500,(R u63 Z2824 63),Z3904⟩,⟨(R u27 Z528 27),(R u101 Z1895 101),(R (R Z3314 u96 96) u127 127),Z4026⟩,⟨(R u85 (R u65 Z862 65) 85),Z2135,Z3525,Z4144⟩⟩,⟨⟨(R u1 Z41 1),(R u32 Z1190 32),Z2551,Z3780⟩,⟨(R Z349 u69 69),(R u37 (R u1 Z1677 1) 37),(R Z2906 u116 116),Z3927⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 Z1936 101),Z3341,Z4046⟩,⟨Z934,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3604,(R Z4165 u62 62)⟩⟩,⟨⟨(R u1 Z91 1),(R Z1230 u96 96),(R (R (R Z2641 u113 113) u116 116) u123 123),Z3826⟩,⟨(R u65 Z434 65),Z1765,(R u122 (R u121 Z2977 121) 122),(R Z3970 u15 15)⟩,⟨(R u78 Z700 78),Z2019,Z3430,Z4095⟩,⟨(R (R Z1011 u28 28) u52 52),Z2358,Z3645,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨Z152,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R Z2775 u62 62),Z3864⟩,⟨(R u78 Z491 78),(R (R (R u100 Z1868 100) u108 108) u116 116),(R u57 Z3124 57),Z4001⟩,⟨(R u32 Z796 32),Z2051,Z3496,Z4125⟩,⟨(R u85 Z1062 85),(R u63 Z2390 63),Z3706,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1133 21),Z2469,Z3757⟩,⟨Z188,(R u78 Z1536 78),Z2839,Z3909⟩,⟨Z542,(R u101 (R Z1904 u69 69) 101),Z3319,Z4030⟩,⟨Z896,(R Z2142 u58 58),Z3563,Z4149⟩⟩,⟨⟨(R u65 Z62 65),(R u32 Z1196 32),(R (R Z2565 u52 52) u58 58),Z3787⟩,⟨Z376,Z1712,(R Z2911 u116 116),Z3932⟩,⟨(R Z614 u108 108),Z1958,Z3357,Z4082⟩,⟨(R u27 Z945 27),(R u37 Z2278 37),Z3616,(R u27 Z945 27)⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1245 57),(R (R Z2646 u113 113) u123 123),Z3830⟩,⟨Z459,(R Z1788 u36 36),(R u122 (R u121 Z2981 121) 122),(R Z3976 u15 15)⟩,⟨(R u78 Z720 78),Z2031,Z3436,(R Z4099 u62 62)⟩,⟨Z1016,Z2367,Z3663,Z1016⟩⟩,⟨⟨(R Z164 u36 36),Z1434,Z2791,Z3880⟩,⟨(R u78 Z498 78),(R u37 Z1874 37),(R Z3208 u125 125),Z4008⟩,⟨(R u78 Z805 78),(R u100 Z2055 100),Z3505,Z4129⟩,⟨(R u85 Z1073 85),Z2409,Z3713,(R u85 Z1073 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1156 85),(R Z2483 u108 108),Z3761⟩,⟨(R u78 Z291 78),(R u32 Z1620 32),Z2863,Z3914⟩,⟨Z551,(R u37 Z1908 37),Z3325,Z4037⟩,⟨Z900,Z2188,Z3570,Z4154⟩⟩,⟨⟨(R u65 Z67 65),(R u32 Z1202 32),Z2594,Z3811⟩,⟨Z401,(R Z1734 u36 36),(R u57 Z2926 57),Z3936⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u37 Z1969 37),Z3403,Z4086⟩,⟨Z959,(R (R Z2325 u105 105) u125 125),Z3620,Z959⟩⟩,⟨⟨(R u65 Z127 65),Z1293,(R u37 (R u21 Z2719 21) 37),Z3841⟩,⟨Z473,(R u100 Z1800 100),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3982⟩,⟨Z761,(R u100 Z2043 100),Z3443,Z4116⟩,⟨(R Z1038 u116 116),(R u78 Z2371 78),Z3670,(R Z1038 u116 116)⟩⟩,⟨⟨Z175,(R (R Z1442 u91 91) u96 96),Z2802,Z3884⟩,⟨(R u78 Z504 78),(R u37 Z1880 37),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),(R Z4013 u62 62)⟩,⟨Z812,(R u57 Z2067 57),Z3510,Z4134⟩,⟨(R u21 Z1080 21),Z2417,Z3719,(R u21 Z1080 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u85 Z1105 85),Z2435,Z3746⟩,⟨Z181,(R u85 Z1475 85),(R u63 Z2814 63),Z3899⟩,⟨(R u27 Z520 27),(R u101 Z1890 101),Z3307,Z4023⟩,⟨(R u21 (R u1 Z842 1) 21),(R u57 Z2083 57),Z3521,(R Z4139 u62 62)⟩⟩,⟨⟨(R u1 Z38 1),(R u32 Z1187 32),(R u57 Z2490 57),Z3773⟩,⟨Z334,Z1659,Z2893,Z3922⟩,⟨(R (R Z588 u28 28) u44 44),(R u37 Z1914 37),Z3333,Z4043⟩,⟨Z908,(R Z2196 u59 59),Z3578,(R Z4159 u62 62)⟩⟩,⟨⟨Z87,Z1220,(R (R Z2616 u52 52) u59 59),Z3823⟩,⟨(R u1 Z408 1),(R u100 Z1753 100),(R u122 (R u121 Z2974 121) 122),(R Z3964 u15 15)⟩,⟨Z657,(R u101 Z1997 101),Z3425,Z4092⟩,⟨Z990,(R (R Z2353 u14 14) u62 62),Z3639,Z990⟩⟩,⟨⟨Z141,(R (R Z1314 u28 28) u58 58),Z2765,Z3861⟩,⟨(R Z481 u14 14),(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R Z3103 u108 108) u116 116) u123 123),Z3996⟩,⟨Z777,(R u100 Z2048 100),Z3489,Z4121⟩,⟨(R u21 Z1052 21),(R u63 Z2385 63),Z3696,(R u21 Z1052 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1112 85),(R (R Z2458 u44 44) u64 64),Z3753⟩,⟨(R u100 Z185 100),(R u32 Z1501 32),(R u63 Z2826 63),Z3905⟩,⟨(R u27 Z532 27),(R u101 Z1896 101),(R (R Z3315 u96 96) u127 127),Z4027⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z2138 u44 44) u58 58),Z3540,Z4145⟩⟩,⟨⟨(R u1 Z43 1),(R u32 Z1191 32),Z2560,Z3783⟩,⟨(R Z352 u69 69),(R u37 (R u1 Z1678 1) 37),(R Z2907 u116 116),Z3929⟩,⟨Z593,(R u101 Z1937 101),Z3351,Z4047⟩,⟨Z936,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3613,Z936⟩⟩,⟨⟨(R u1 Z92 1),(R Z1232 u96 96),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3827⟩,⟨(R u65 Z437 65),Z1782,(R u122 (R u121 Z2978 121) 122),(R Z3971 u15 15)⟩,⟨(R u78 Z704 78),Z2020,Z3432,Z4096⟩,⟨(R (R Z1013 u28 28) u52 52),(R u78 Z2359 78),Z3649,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨Z155,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R Z2777 u62 62),Z3866⟩,⟨(R u78 Z492 78),(R (R (R u100 Z1869 100) u108 108) u116 116),(R u122 Z3196 122),Z4002⟩,⟨(R u32 Z797 32),Z2052,Z3498,Z4126⟩,⟨(R u85 Z1064 85),(R u63 Z2394 63),Z3707,(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1141 21),Z2475,Z3758⟩,⟨(R u78 Z284 78),(R u78 Z1545 78),(R Z2856 u127 127),Z3911⟩,⟨Z543,Z1905,Z3321,Z4031⟩,⟨Z897,(R (R Z2143 u44 44) u58 58),Z3564,Z4150⟩⟩,⟨⟨(R u65 Z63 65),(R u32 Z1197 32),(R Z2566 u58 58),Z3789⟩,⟨Z395,Z1729,(R u57 Z2923 57),Z3933⟩,⟨(R Z615 u108 108),(R u37 Z1959 37),Z3359,Z4083⟩,⟨(R u27 Z954 27),(R u37 Z2284 37),Z3617,(R u27 Z954 27)⟩⟩,⟨⟨(R u65 Z116 65),(R u57 (R u27 Z1248 27) 57),Z2700,Z3832⟩,⟨Z462,(R u100 Z1796 100),(R u122 (R u121 Z2982 121) 122),(R Z3977 u15 15)⟩,⟨(R u78 Z721 78),(R Z2034 u36 36),Z3437,(R Z4100 u62 62)⟩,⟨Z1020,(R u78 Z2368 78),Z3665,Z1020⟩⟩,⟨⟨(R Z165 u36 36),Z1436,Z2793,Z3881⟩,⟨Z500,(R u37 Z1875 37),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4010⟩,⟨(R u78 Z807 78),(R u100 Z2056 100),Z3506,Z4130⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2412,Z3715,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1168 85),(R Z2484 u108 108),Z3762⟩,⟨(R u78 Z293 78),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R (R Z2880 u52 52) u64 64),Z3915⟩,⟨Z556,(R u37 Z1910 37),Z3326,Z4039⟩,⟨Z901,(R (R Z2191 u44 44) u59 59),Z3572,Z4155⟩⟩,⟨⟨(R u65 Z68 65),Z1205,Z2606,Z3816⟩,⟨Z403,(R Z1735 u36 36),(R u57 Z2927 57),Z3937⟩,⟨(R u78 Z645 78),(R u37 Z1970 37),Z3410,Z4087⟩,⟨Z972,Z2329,Z3632,Z972⟩⟩,⟨⟨(R u65 Z128 65),Z1305,(R u37 (R u21 Z2720 21) 37),Z3854⟩,⟨Z474,(R u100 Z1801 100),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3984⟩,⟨Z764,(R u100 Z2044 100),Z3469,Z4117⟩,⟨(R Z1039 u116 116),(R u78 Z2374 78),Z3674,(R Z1039 u116 116)⟩⟩,⟨⟨(R u100 Z176 100),(R (R Z1443 u91 91) u96 96),Z2806,Z3885⟩,⟨Z509,(R u37 Z1882 37),(R u63 (R (R Z3237 u31 31) u59 59) 63),(R Z4014 u62 62)⟩,⟨(R u78 Z814 78),(R u57 Z2070 57),Z3512,Z4135⟩,⟨(R u21 Z1081 21),Z2421,Z3721,(R u21 Z1081 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u85 Z1108 85),Z2437,Z3747⟩,⟨(R u100 Z182 100),(R u85 Z1481 85),(R u63 Z2815 63),Z3900⟩,⟨Z521,(R u101 Z1891 101),(R (R Z3312 u96 96) u127 127),Z4024⟩,⟨(R u21 (R u1 Z847 1) 21),Z2086,Z3522,Z4141⟩⟩,⟨⟨(R u1 Z39 1),Z1188,Z2511,Z3775⟩,⟨Z335,(R u37 (R u1 Z1666 1) 37),Z2894,Z3923⟩,⟨(R (R Z589 u28 28) u44 44),Z1931,Z3337,Z4044⟩,⟨Z930,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3579,Z4162⟩⟩,⟨⟨Z88,Z1227,(R (R Z2618 u52 52) u59 59),Z3824⟩,⟨(R u1 Z420 1),(R u100 Z1754 100),(R u122 (R u121 Z2975 121) 122),(R Z3967 u15 15)⟩,⟨(R Z670 u69 69),Z2009,Z3427,Z4093⟩,⟨Z992,(R (R Z2354 u14 14) u62 62),Z3641,Z992⟩⟩,⟨⟨Z146,(R Z1335 u89 89),Z2766,Z3862⟩,⟨(R u78 Z486 78),(R (R u100 Z1866 100) u108 108),(R u63 (R u57 Z3117 57) 63),Z3998⟩,⟨(R u32 Z794 32),(R u100 Z2049 100),Z3491,(R Z4122 u62 62)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2387,Z3697,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1129,(R (R Z2460 u44 44) u64 64),Z3755⟩,⟨(R u100 Z186 100),(R u32 Z1511 32),Z2829,Z3907⟩,⟨(R Z534 u15 15),(R u101 Z1898 101),Z3317,Z4028⟩,⟨Z883,(R (R Z2140 u44 44) u58 58),Z3545,(R Z4146 u62 62)⟩⟩,⟨⟨(R u1 Z44 1),(R u32 Z1193 32),(R (R Z2562 u52 52) u58 58),Z3784⟩,⟨Z372,(R u101 (R u65 Z1692 65) 101),(R Z2908 u116 116),Z3930⟩,⟨Z612,(R u101 Z1938 101),Z3352,(R Z4048 u62 62)⟩,⟨(R u27 Z941 27),(R (R Z2222 u105 105) u123 123),Z3614,(R u27 Z941 27)⟩⟩,⟨⟨(R u1 Z102 1),(R u57 (R u27 Z1239 27) 57),(R (R Z2643 u113 113) u116 116),Z3828⟩,⟨(R u65 Z443 65),Z1785,(R u122 (R u121 Z2979 121) 122),(R Z3972 u15 15)⟩,⟨(R u78 Z718 78),Z2025,Z3433,Z4097⟩,⟨(R (R Z1014 u28 28) u52 52),(R u78 Z2365 78),Z3651,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨Z158,(R (R (R u27 Z1365 27) u28 28) u59 59),(R Z2778 u62 62),Z3868⟩,⟨(R u78 Z496 78),(R (R (R u100 Z1870 100) u108 108) u116 116),(R u122 Z3197 122),Z4004⟩,⟨(R (R Z799 u14 14) u15 15),Z2053,Z3500,Z4127⟩,⟨(R u85 Z1065 85),(R u63 Z2399 63),Z3708,(R u85 Z1065 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1142 21),Z2481,Z3759⟩,⟨(R u78 Z287 78),(R u78 Z1546 78),(R Z2858 u127 127),Z3912⟩,⟨Z545,(R u37 Z1906 37),Z3322,(R Z4032 u62 62)⟩,⟨Z898,(R (R Z2165 u105 105) u108 108),Z3568,Z4151⟩⟩,⟨⟨(R u65 Z64 65),(R u32 Z1199 32),(R (R Z2567 u52 52) u58 58),Z3792⟩,⟨Z399,Z1730,(R u57 Z2924 57),Z3934⟩,⟨(R Z616 u108 108),(R u37 Z1960 37),Z3385,Z4084⟩,⟨Z955,(R u37 Z2287 37),Z3618,Z955⟩⟩,⟨⟨(R u65 Z117 65),(R u57 (R u27 Z1251 27) 57),(R u37 (R u21 Z2710 21) 37),Z3833⟩,⟨Z463,(R u100 Z1797 100),Z3052,(R Z3978 u15 15)⟩,⟨(R u78 Z722 78),(R Z2036 u36 36),Z3439,Z4114⟩,⟨Z1023,Z2369,Z3666,Z1023⟩⟩,⟨⟨Z172,Z1440,Z2795,Z3882⟩,⟨(R u78 Z502 78),(R u37 Z1878 37),(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64),Z4011⟩,⟨Z808,Z2057,Z3508,(R Z4131 u62 62)⟩,⟨(R u21 Z1077 21),Z2413,Z3716,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1169 85),Z2485,Z3763⟩,⟨(R Z296 u69 69),(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R (R Z2881 u52 52) u64 64),(R Z3916 u62 62)⟩,⟨(R Z559 u91 91),(R u37 Z1911 37),Z3327,Z4040⟩,⟨Z902,(R (R Z2193 u44 44) u59 59),Z3574,Z4156⟩⟩,⟨⟨(R u65 Z69 65),Z1214,Z2607,Z3817⟩,⟨Z404,(R u100 Z1749 100),(R u57 Z2928 57),(R Z3938 u62 62)⟩,⟨(R u78 Z647 78),(R u37 Z1972 37),Z3412,Z4088⟩,⟨(R Z983 u91 91),Z2330,Z3633,(R Z983 u91 91)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1310 u28 28) u58 58),(R u101 (R u85 Z2736 85) 101),Z3858⟩,⟨Z475,Z1811,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3989⟩,⟨Z772,Z2045,Z3471,Z4118⟩,⟨(R Z1040 u116 116),(R u78 Z2375 78),Z3689,(R Z1040 u116 116)⟩⟩,⟨⟨(R u100 Z177 100),(R (R Z1445 u91 91) u96 96),(R u63 Z2811 63),Z3886⟩,⟨Z512,(R u37 Z1885 37),Z3301,Z4017⟩,⟨(R u78 Z816 78),(R u57 Z2074 57),Z3515,Z4136⟩,⟨(R u21 Z1083 21),Z2426,Z3722,(R u21 Z1083 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
