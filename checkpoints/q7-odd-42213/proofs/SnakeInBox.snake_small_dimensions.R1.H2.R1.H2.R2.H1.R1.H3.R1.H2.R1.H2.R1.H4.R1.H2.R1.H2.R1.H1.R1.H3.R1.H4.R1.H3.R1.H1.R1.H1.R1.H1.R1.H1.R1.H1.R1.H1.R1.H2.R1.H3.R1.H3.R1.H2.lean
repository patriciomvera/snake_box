import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2675448 : Store4 := (node (node (node (node (node (lf 57349) (lf 1728707) (lf 128108608659625) (lf 15302156388)) (node (lf 936836693155217544) (lf 1053962173398220994) (lf 2023635) (lf 15033262176)) (node (lf 119859250946194) (lf 51682885648406) (lf 3227941) (lf 119859250946194)) (node (lf 483375) (lf 1826911) (lf 10939924496) (lf 483375))) (node (node (lf 2483200005) (lf 125908377247941) (lf 909419) (lf 136350717116456)) (node (lf 29139004497941) (lf 7449731143) (lf 1024123) (lf 16913358972)) (node (lf 1368227) (lf 15101239497) (lf 3277117) (lf 1368227)) (node (lf 385041) (lf 123710025195735) (lf 117657945423896) (lf 385041))) (node (node (lf 10134610055) (lf 127008023060679) (lf 16980484269) (lf 15033983072)) (node (lf 99516071190661) (lf 14027432137) (lf 8188182622) (lf 99516071190661)) (node (lf 125906229502117) (lf 6241869907) (lf 3260747) (lf 125906229502117)) (node (lf 99517749035156) (lf 59930162520133) (lf 117658213859356) (lf 99517749035156))) (node (node (lf 92919001325703) (lf 13490495625) (lf 17248919785) (lf 123159530176596)) (node (lf 5838659603) (lf 1744981) (lf 3318163) (lf 5838659603)) (node (lf 127005338443943) (lf 68725987057693) (lf 3228003) (lf 127005338443943)) (node (lf 12550824091) (lf 60480052543558) (lf 15301640222) (lf 12550824091)))) (node (node (node (lf 1106053) (lf 55530505183301) (lf 136904835915945) (lf 16644333688)) (node (lf 1812127763) (lf 7315529805) (lf 2056371) (lf 126459138850916)) (node (lf 990878240020267148) (lf 14430036119) (lf 3227943) (lf 990878240020267148)) (node (lf 1925295) (lf 53332690001999) (lf 123154966773776) (lf 1925295))) (node (node (lf 11074117765) (lf 8412634141899923931268) (lf 1958123) (lf 116560312827956)) (node (lf 46732801155093) (lf 14966972615) (lf 1007675) (lf 46732801155093)) (node (lf 29139809902597) (lf 14295834777) (lf 3195205) (lf 29139809902597)) (node (lf 434227) (lf 53332622934096) (lf 10201423896) (lf 434227))) (node (node (lf 22541666164743) (lf 7896134315035445444742) (lf 9298226494919463764140) (lf 16644595832)) (node (lf 117110136283269) (lf 14027399313) (lf 17249050873) (lf 117110136283269)) (node (lf 8412526040113556504708) (lf 4501428942933745877018) (lf 3211601) (lf 8412526040113556504708)) (node (lf 409622) (lf 59380406698020) (lf 10469859356) (lf 409622))) (node (node (lf 92919001391241) (lf 876621) (lf 140753462198480) (lf 15772319828)) (node (lf 84023517438318590189256710) (lf 50583239802900) (lf 3178773) (lf 84023517438318590189256710)) (node (lf 2751782949) (lf 105181121531399715726917660) (lf 3195245) (lf 2751782949)) (node (lf 483357) (lf 128108608413863) (lf 16643981342) (lf 483357)))) (node (node (node (lf 1335431) (lf 55531042086981) (lf 15638241449) (lf 109962437656616)) (node (lf 7748434236364146507923) (lf 14027432133) (lf 1126035161941164210) (lf 138553766936676)) (node (lf 88521223381137) (lf 16711868629) (lf 3195179) (lf 88521223381137)) (node (lf 15906218149) (lf 53332689936415) (lf 85772107743256) (lf 15906218149))) (node (node (lf 1105927) (lf 56630151028807) (lf 68726792429645) (lf 126455917625396)) (node (lf 83417800140907063963435012) (lf 53331750412305) (lf 2072701) (lf 83417800140907063963435012)) (node (lf 10773132748219717271556) (lf 16711950489) (lf 3342661) (lf 10773132748219717271556)) (node (lf 12550840499) (lf 15101305041) (lf 10469228572) (lf 12550840499))) (node (node (lf 22541666164741) (lf 43985364631620) (lf 7449731119) (lf 123158724870216)) (node (lf 47830433718291) (lf 6107603027) (lf 141304157634784) (lf 47830433718291)) (node (lf 2751782919) (lf 53332555816989) (lf 3342675) (lf 2751782919)) (node (lf 136901614280873) (lf 1062977070778040516) (lf 1335326) (lf 136901614280873))) (node (node (lf 86321394720901) (lf 1695949) (lf 1007699) (lf 125358687682646)) (node (lf 13745371906056) (lf 14832804037) (lf 3211543) (lf 13745371906056)) (node (lf 22542538801160) (lf 121510733455517) (lf 3244399) (lf 22542538801160)) (node (lf 434205) (lf 9076870068535266394278) (lf 1597603) (lf 434205)))) (node (node (node (lf 873787397950718084) (lf 11953940565911115702276) (lf 16712016041) (lf 125355600674856)) (node (lf 46730922074131) (lf 5436465223) (lf 2039929) (lf 138553901154406)) (node (lf 319523) (lf 15101255833) (lf 3326251) (lf 319523)) (node (lf 7449468967) (lf 6376054863) (lf 98966247473176) (lf 7449468967))) (node (node (lf 2617434119) (lf 12027664488512367419398) (lf 16980484325) (lf 138550545711156)) (node (lf 117110136283283) (lf 12396576851988690042896) (lf 140754468946156) (lf 117110136283283)) (node (lf 125905692598437) (lf 1117010369560772760) (lf 3342663) (lf 125905692598437)) (node (lf 29140413874196) (lf 6913040483) (lf 98966515908636) (lf 29140413874196))) (node (node (lf 40134926082057) (lf 114912455614661) (lf 16040714415) (lf 15772221512)) (node (lf 1677910023) (lf 14430150867) (lf 3227907) (lf 1677910023)) (node (lf 6912598055) (lf 68725987057749) (lf 3342685) (lf 6912598055)) (node (lf 136351858458776) (lf 1062977070777794724) (lf 13422362654) (lf 136351858458776))) (node (node (lf 113809185431687) (lf 1695939) (lf 679987) (lf 136353804124246)) (node (lf 12416393365) (lf 990909030104334484) (lf 3326231) (lf 12416393365)) (node (lf 1044936279962468516) (lf 139103322218653) (lf 3252619) (lf 1044936279962468516)) (node (lf 1564858) (lf 9076870067985174806694) (lf 14362001443) (lf 1564858))))) (node (node (node (node (lf 155653) (lf 1859779) (lf 16712016103) (lf 15436374118)) (node (lf 1543675923) (lf 1679437) (lf 2023603) (lf 15772418144)) (node (lf 1286173) (lf 47834259308566) (lf 3309861) (lf 1286173)) (node (lf 1342130966965370914) (lf 53332690034775) (lf 98965710602256) (lf 1342130966965370914))) (node (node (lf 4630683653) (lf 125907840311429) (lf 876643) (lf 138549740404776)) (node (lf 46731190542357) (lf 7449862223) (lf 8389615707) (lf 138555109113976)) (node (lf 1466531) (lf 16711950549) (lf 3326269) (lf 1466531)) (node (lf 335889) (lf 123710025162959) (lf 123155503644696) (lf 335889))) (node (node (lf 13356032135) (lf 127008023109831) (lf 139104127590605) (lf 15302418532)) (node (lf 117110136316053) (lf 15101206733) (lf 999534) (lf 117110136316053)) (node (lf 125906229436549) (lf 8255152219) (lf 3293515) (lf 125906229436549)) (node (lf 101167217803412) (lf 55531981545509) (lf 123155772080156) (lf 101167217803412))) (node (node (lf 110512261111943) (lf 15638077641) (lf 1153052362330144976) (lf 125358553464916)) (node (lf 2080563207) (lf 51132995624981) (lf 3326211) (lf 2080563207)) (node (lf 127004935774343) (lf 68725718556749) (lf 3309923) (lf 127004935774343)) (node (lf 16845856923) (lf 60480052543526) (lf 15435874334) (lf 16845856923)))) (node (node (node (lf 1204357) (lf 55531042054213) (lf 128108608430249) (lf 16912769148)) (node (lf 3422740499) (lf 6241755205) (lf 1859795) (lf 15301697636)) (node (lf 990879889489035404) (lf 9076798001593970114710) (lf 3309863) (lf 990879889489035404)) (node (lf 1925307) (lf 6510338135) (lf 126453501706256) (lf 1925307))) (node (node (lf 11074183301) (lf 8412670170696942895236) (lf 1925347) (lf 117659824472116)) (node (lf 46731190509573) (lf 16040714439) (lf 16980599003) (lf 46731190509573)) (node (lf 55528894308389) (lf 16711852185) (lf 3227973) (lf 55528894308389)) (node (lf 3557187603) (lf 6510329948) (lf 15771828248) (lf 3557187603))) (node (node (lf 40133852209159) (lf 1646665) (lf 1957999) (lf 16913031292)) (node (lf 1237015) (lf 15101206673) (lf 141304224751841) (lf 1237015)) (node (lf 1368103) (lf 1810525) (lf 3293521) (lf 1368103)) (node (lf 3355754518) (lf 55531914428452) (lf 15771861020) (lf 3355754518))) (node (node (lf 110511187435657) (lf 745551) (lf 140753462165712) (lf 136353669906516)) (node (lf 1253401) (lf 46734747664404) (lf 3277077) (lf 1253401)) (node (lf 22542605918217) (lf 105181121517887267174711324) (lf 3309933) (lf 22542605918217)) (node (lf 1024059) (lf 127008828350631) (lf 16912449566) (lf 1024059)))) (node (node (node (lf 1597575) (lf 55531042021381) (lf 136904835899561) (lf 116559507521576)) (node (lf 1220629) (lf 14832738501) (lf 16712130791) (lf 15435915366)) (node (lf 123705863938193) (lf 14430150809) (lf 3244331) (lf 123705863938193)) (node (lf 1433647) (lf 6510338079) (lf 10200793112) (lf 1433647))) (node (node (lf 1543577607) (lf 56630687899719) (lf 1639370194860933196) (lf 12080472116)) (node (lf 83418980840616371454885892) (lf 53331750395977) (lf 8389501021) (lf 83418980840616371454885892)) (node (lf 10773348921001831055364) (lf 16711753881) (lf 3211591) (lf 10773348921001831055364)) (node (lf 12148170899) (lf 15101206689) (lf 10469269532) (lf 12148170899))) (node (node (lf 40133852209157) (lf 40136872591368) (lf 13503516619794991923246) (lf 125357748158536)) (node (lf 17044108140551) (lf 5704933395) (lf 3162371) (lf 17044108140551)) (node (lf 6912548903) (lf 68725718605909) (lf 3178845) (lf 6912548903)) (node (lf 136901614280857) (lf 1062977070778040484) (lf 11274616862) (lf 136901614280857))) (node (node (lf 95118293082253) (lf 1679555) (lf 1007667) (lf 126458199326806)) (node (lf 1677901832) (lf 14832803989) (lf 3227927) (lf 1677901832)) (node (lf 101716168319113) (lf 139103053766813) (lf 3285391) (lf 101716168319113)) (node (lf 1024053) (lf 8781695141208057757862) (lf 13423108168) (lf 1024053)))) (node (node (node (lf 1409359877) (lf 117111747322053) (lf 15638012073) (lf 126455112319016)) (node (lf 46731190509587) (lf 6376005711) (lf 17249018041) (lf 16643981419)) (node (lf 417827) (lf 16711868617) (lf 3178801) (lf 417827)) (node (lf 16040452263) (lf 6376054815) (lf 13087473688) (lf 16040452263))) (node (node (lf 4764917767) (lf 12027736546106405347334) (lf 15906676941) (lf 13423370312)) (node (lf 86321931657349) (lf 12396644407632502292496) (lf 140754468946140) (lf 86321931657349)) (node (lf 99517145063557) (lf 1117015867253129368) (lf 3162443) (lf 99517145063557)) (node (lf 101167217918116) (lf 13060772241828668530722) (lf 13087506460) (lf 101167217918116))) (node (node (lf 79791760533807327459983364) (lf 14027399367) (lf 131407143362735) (lf 136352864600136)) (node (lf 47830433718279) (lf 14698586323) (lf 3252619) (lf 47830433718279)) (node (lf 6912532487) (lf 53332555767837) (lf 3211615) (lf 6912532487)) (node (lf 136351858360472) (lf 1892455) (lf 14227767326) (lf 136351858360472))) (node (node (lf 1187857) (lf 1794255) (lf 67076786634802) (lf 138552827412566)) (node (lf 6789122479188201341064) (lf 1761367) (lf 3293467) (lf 6789122479188201341064)) (node (lf 1044928033423917192) (lf 139103053717709) (lf 3187075) (lf 1044928033423917192)) (node (lf 1564846) (lf 15638257893) (lf 14362632278) (lf 1564846))))) (node (node (node (node (lf 155655) (lf 1613893) (lf 15638257865) (lf 1335403)) (node (lf 3422724115) (lf 5436448837) (lf 2056419) (lf 136354475212896)) (node (lf 6241361947) (lf 51682885550102) (lf 3326245) (lf 6241361947)) (node (lf 1433773) (lf 6510338139) (lf 13087408144) (lf 1433773))) (node (node (lf 4630814725) (lf 125908377182341) (lf 1007723) (lf 13087703092)) (node (lf 29138736029701) (lf 14027448519) (lf 8389615675) (lf 29138736029701)) (node (lf 1859747) (lf 15101239449) (lf 3350935) (lf 1859747)) (node (lf 167128854757392) (lf 1843297) (lf 125354526933016) (lf 167128854757392))) (node (node (lf 1122313) (lf 127007486173319) (lf 139104127590573) (lf 15436636262)) (node (lf 99516339626117) (lf 14027432081) (lf 999518) (lf 99516339626117)) (node (lf 6641602578041397330052) (lf 6376087635) (lf 3342667) (lf 6641602578041397330052)) (node (lf 3422871575) (lf 59930162274341) (lf 125354795368476) (lf 3422871575))) (node (node (lf 110510650499205) (lf 8560226109437932765320) (lf 140753462198504) (lf 126458065109076)) (node (lf 5838725143) (lf 51132995510293) (lf 3350935) (lf 5838725143)) (node (lf 783718705347707014) (lf 51132995575837) (lf 3342691) (lf 783718705347707014)) (node (lf 1126004372998078618) (lf 56631426072614) (lf 876574) (lf 1126004372998078618)))) (node (node (node (lf 1335429) (lf 46734143692805) (lf 16712016101) (lf 98967321215016)) (node (lf 5570224147) (lf 7315497029) (lf 1859763) (lf 15772450916)) (node (lf 51679127093262) (lf 15101255893) (lf 3326247) (lf 51679127093262)) (node (lf 1053944579064430754) (lf 53332690001951) (lf 15771762704) (lf 1053944579064430754))) (node (node (lf 13221666949) (lf 1630279) (lf 2056427) (lf 123157382692916)) (node (lf 46732801187861) (lf 1712209) (lf 16980598971) (lf 46732801187861)) (node (lf 55528088969221) (lf 16711950537) (lf 3260741) (lf 55528088969221)) (node (lf 483379) (lf 6510329936) (lf 136349643374616) (lf 483379))) (node (node (lf 40134925950983) (lf 40136939708425) (lf 7449927759) (lf 116561655005256)) (node (lf 17044108140563) (lf 8265082710607389065360) (lf 17249050849) (lf 17044108140563)) (node (lf 3154452519) (lf 53332555817045) (lf 3342673) (lf 3154452519)) (node (lf 311318) (lf 59380406452260) (lf 136349911810076) (lf 311318))) (node (node (lf 110512261177481) (lf 876623) (lf 140753327947984) (lf 138552693194836)) (node (lf 13745439023113) (lf 414377900465750036) (lf 3293461) (lf 13745439023113)) (node (lf 2751782921) (lf 139103322218715) (lf 3342701) (lf 2751782921)) (node (lf 3959857181) (lf 131407143297191) (lf 11275624488) (lf 3959857181)))) (node (node (node (lf 1335443) (lf 11953868503918762827780) (lf 128108474212521) (lf 117659019165736)) (node (lf 15944596496403) (lf 15906480325) (lf 16712130775) (lf 15772467302)) (node (lf 123705863905425) (lf 15101255881) (lf 3260715) (lf 123705863905425)) (node (lf 385063) (lf 6376087639) (lf 10939990040) (lf 385063))) (node (node (lf 2617319431) (lf 47833655336967) (lf 1639378441399517260) (lf 15772057652)) (node (lf 99516071190675) (lf 53331750395921) (lf 68727664902236) (lf 99516071190675)) (node (lf 10773348927598900822020) (lf 1117015867253227720) (lf 3227975) (lf 10773348927598900822020)) (node (lf 1482805) (lf 9445746397716005126304) (lf 10940022812) (lf 1482805))) (node (node (lf 22541666230281) (lf 43985364631560) (lf 16040911055) (lf 126457259802696)) (node (lf 2080579607) (lf 5839151123) (lf 3187075) (lf 2080579607)) (node (lf 56627600613383) (lf 51133398294557) (lf 3277149) (lf 56627600613383)) (node (lf 136901614182553) (lf 1044961022799544484) (lf 12080021534) (lf 136901614182553))) (node (node (lf 112710479126669) (lf 1794253) (lf 811091) (lf 14362173526)) (node (lf 1677885448) (lf 14295802005) (lf 3277079) (lf 1677885448)) (node (lf 128105521160357) (lf 139103322218709) (lf 3309935) (lf 128105521160357)) (node (lf 1024029) (lf 9076843046387410583718) (lf 14227767331) (lf 1024029)))) (node (node (node (lf 2483101701) (lf 125907840344261) (lf 1925227) (lf 11275165736)) (node (lf 46732801122323) (lf 7449747535) (lf 1153058410315186360) (lf 16644923512)) (node (lf 811043) (lf 14430052505) (lf 3211569) (lf 811043)) (node (lf 385065) (lf 6375989279) (lf 109961363914776) (lf 385065))) (node (node (lf 4765048839) (lf 12027736550504854511622) (lf 15906676909) (lf 14228676692)) (node (lf 99516339658901) (lf 14027448521) (lf 139105000063196) (lf 99516339658901)) (node (lf 125906229469349) (lf 1117015867118911640) (lf 3195211) (lf 125906229469349)) (node (lf 101167217918100) (lf 15504023779) (lf 109961632350236) (lf 101167217918100))) (node (node (lf 84122371432583) (lf 14027399365) (lf 1076488969238724782) (lf 138551887888456)) (node (lf 5838675991) (lf 14295916691) (lf 3260675) (lf 5838675991)) (node (lf 88859811084653856798556166) (lf 68725987057741) (lf 3244383) (lf 88859811084653856798556166)) (node (lf 483379) (lf 61029808365639) (lf 14362001438) (lf 483379))) (node (node (lf 5435957257) (lf 1925327) (lf 2056439) (lf 125359358771296)) (node (lf 50029859676187) (lf 52232641372183) (lf 3178789) (lf 50029859676187)) (node (lf 1044936279962468488) (lf 139103053717661) (lf 3219847) (lf 1044936279962468488)) (node (lf 1614019) (lf 136904835916005) (lf 15033720928) (lf 1614019))))) (node (node (node (node (lf 1161947396767268868) (lf 46734412161093) (lf 15638257833) (lf 1925283)) (node (lf 5570207763) (lf 6241787981) (lf 2056403) (lf 138553498501216)) (node (lf 6241361941) (lf 14430134471) (lf 3211559) (lf 6241361941)) (node (lf 1532079) (lf 53332690034719) (lf 117657408552976) (lf 1532079))) (node (node (lf 11074084997) (lf 7822338331541218279556) (lf 1941739) (lf 109963242962996)) (node (lf 46730922074117) (lf 16040730831) (lf 1007707) (lf 46730922074117)) (node (lf 1351717) (lf 16711852233) (lf 3178821) (lf 1351717)) (node (lf 1466419) (lf 53332690051153) (lf 126454038577176) (lf 1466419))) (node (node (lf 13745036271623) (lf 127008023044231) (lf 139104127393965) (lf 1597547)) (node (lf 117110136348821) (lf 15101206729) (lf 901214) (lf 117110136348821)) (node (lf 8412490009117514285188) (lf 8255168603) (lf 3178833) (lf 8412490009117514285188)) (node (lf 409638) (lf 59380406698052) (lf 126454307012636) (lf 409638))) (node (node (lf 92919001325701) (lf 647245) (lf 130857723298000) (lf 14227955796)) (node (lf 5838659591) (lf 50583239802948) (lf 3178761) (lf 5838659591)) (node (lf 1384489) (lf 68725718556701) (lf 3178861) (lf 1384489)) (node (lf 483381) (lf 60480052314150) (lf 1925150) (lf 483381)))) (node (node (node (lf 1597573) (lf 55530236715013) (lf 15638241481) (lf 13087604776)) (node (lf 3025491222364862709779) (lf 7315628109) (lf 1728691) (lf 136354743648356)) (node (lf 51679127060494) (lf 14430150857) (lf 3162411) (lf 51679127060494)) (node (lf 11611185293) (lf 6510338127) (lf 136349106503696) (lf 11611185293))) (node (node (lf 13221798021) (lf 47834058006599) (lf 1941613) (lf 125356405981236)) (node (lf 46732801122309) (lf 53331750412361) (lf 16846119099) (lf 46732801122309)) (node (lf 55528894275589) (lf 15101141145) (lf 3293509) (lf 55528894275589)) (node (lf 417811) (lf 6510313552) (lf 138548666662936) (lf 417811))) (node (node (lf 13745036271621) (lf 44535120437257) (lf 7449927727) (lf 117661166649416)) (node (lf 1677910035) (lf 5839167571) (lf 17249018081) (lf 1677910035)) (node (lf 56628003282983) (lf 68725987057755) (lf 3227987) (lf 56628003282983)) (node (lf 101716973658265) (lf 130307497435301) (lf 138548935098396) (lf 101716973658265))) (node (node (lf 110512261243017) (lf 1486246157188972620) (lf 1007715) (lf 123159664394326)) (node (lf 1677901844) (lf 50583239688212) (lf 3326229) (lf 1677901844)) (node (lf 2751766537) (lf 139103053766869) (lf 3211631) (lf 2751766537)) (node (lf 8389091381) (lf 9076870068535266394310) (lf 12080930868) (lf 8389091381)))) (node (node (node (lf 1597587) (lf 11953940561512800755716) (lf 16712016073) (lf 123156577386536)) (node (lf 29138736029715) (lf 1695823) (lf 16577781975) (lf 136354877866086)) (node (lf 303139) (lf 16711950551) (lf 3309867) (lf 303139)) (node (lf 909359) (lf 6376087583) (lf 92369177608216) (lf 909359))) (node (node (lf 4764803079) (lf 56629748359175) (lf 13429788191944845590604) (lf 136351522422836)) (node (lf 99516339626131) (lf 53331750363153) (lf 1153060609606910172) (lf 99516339626131)) (node (lf 99517413531813) (lf 1008923978503880856) (lf 3293511) (lf 99517413531813)) (node (lf 3557072917) (lf 1859683) (lf 92369446043676) (lf 3557072917))) (node (node (lf 40133852274697) (lf 43985364615176) (lf 16040911023) (lf 13422649416)) (node (lf 47830836387863) (lf 12470404365078758055954) (lf 3195139) (lf 47830836387863)) (node (lf 3154436103) (lf 53332555767885) (lf 3293533) (lf 3154436103)) (node (lf 101716906541208) (lf 1062975421309026468) (lf 1597470) (lf 101716906541208))) (node (node (lf 43432789811215) (lf 1925325) (lf 811059) (lf 15772336214)) (node (lf 12416393367) (lf 121510330671253) (lf 3293463) (lf 12416393367)) (node (lf 828755251310133384) (lf 139103322218701) (lf 3342703) (lf 828755251310133384)) (node (lf 1423205655862738972) (lf 9076870068535266164902) (lf 14228414548) (lf 1423205655862738972)))) (node (node (node (lf 4630585349) (lf 125908377215173) (lf 893035) (lf 15771959336)) (node (lf 15944596496389) (lf 6375989319) (lf 2056315) (lf 16912449643)) (node (lf 1351843) (lf 16711868569) (lf 3309873) (lf 1351843)) (node (lf 3154452497) (lf 105784551419033653416149022) (lf 116558433779736) (lf 3154452497))) (node (node (lf 13355786375) (lf 127007486189767) (lf 16980484301) (lf 14362894422)) (node (lf 117108525703317) (lf 15101206735) (lf 140754468831452) (lf 117108525703317)) (node (lf 99517413499013) (lf 6376104027) (lf 3244363) (lf 99517413499013)) (node (lf 828761849185206420) (lf 1876069) (lf 116558702215196) (lf 828761849185206420))) (node (node (lf 92918464454791) (lf 15638012101) (lf 17248936173) (lf 117661971955796)) (node (lf 2080563219) (lf 14698602707) (lf 3293443) (lf 2080563219)) (node (lf 96218610196615) (lf 53332555702301) (lf 3318163) (lf 96218610196615)) (node (lf 1007675) (lf 61029808136231) (lf 15033171998) (lf 1007675))) (node (node (lf 936836693155233928) (lf 1794243) (lf 2023651) (lf 126458870415456)) (node (lf 10404369013426366930962) (lf 51682885648454) (lf 3195173) (lf 10404369013426366930962)) (node (lf 1044936279962452104) (lf 139103053652125) (lf 83572547584016) (lf 1044936279962452104)) (node (lf 1630403) (lf 128108608659657) (lf 15301640227) (lf 1630403))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x3ba352c23305fd 0x4ec0e146a78152 0x128426246a9818a 0x1ab616783008d57) (w 0x12d4357c47105cd 0x1ace23884c48d63 0x72a35ac38d0609 0x1aaa35bc3e508ee)) (q (w 0x14400346b98726 0x5340e346bb8092 0x144c09981830d7b 0x136426a84db09fa) (w 0x3ba35fc00709a6 0x11cc0e446c181ba 0xc02362c4c50d87 0x6a40e446c788f2))) (q (q (w 0xba2365c0e50d93 0x30400c46cd859e 0x5cc0de46cf816a 0x39418141738382) (w 0xe6c18046d1859e 0x1ad2369c2cf01ca 0x10e431746b581ae 0x11f425b46d58c72)) (q (w 0xcac199864c8daf 0x196c194866a8db3 0xc9c2cf46d98db2 0x1b6636c85ad0b3a) (w 0x14f236dc2cf05fd 0xc7433746dd8afa 0xcbc32746df8ca2 0xf2a36fc6df0632)))) (q (q (q (w 0x10e41e846e188ea 0x1b9623884c08dc7 0x1b9e2ec832f0bbd 0x4dc09e868d0319) (w 0x30c2df46e9823e 0x120c0de46eb8b72 0x1bbe0d481b88ddb 0x13da378c439097d)) (q (w 0x157c2a144e189c2 0x13de0c1826f0a2e 0x2e4379c1b30379 0x1bde05c80188deb) (w 0x14660c184e50a31 0x18a2279c57909e5 0x2fe37580bd017e 0x6227cc4e509f1))) (q (q (w 0x12fa324c6090c92 0x19e2375c37f087e 0x193a37cc31d0666 0x1bee37c865b063e) (w 0x87c0e0848f05f1 0xd642d746fd827a 0x1c060e8849c8dff 0x1312381c42f097d)) (q (w 0x10e42314705894e 0x1c1e1b9828088c7 0x60a384c47905d5 0x58c0be45178a2e) (w 0x12ea386c40b0e17 0x1acc180470f86f2 0x17442eb80188e23 0x1bde06486f68baf))))) (q (q (q (q (w 0xf52389c44908cd 0x12bc2484715843e 0x1c6626485ae8e2f 0x15ba38dc38b05fd) (w 0x1c76229826f0dba 0x71c38fc4730989 0x164a391c38b0e43 0x15e426c472581ca)) (q (w 0x1ca600385130e4f 0x14fa395c38b0d55 0x1c9e13780070e4e 0x14fa396c72b0b41) (w 0xe4c2c9472f8af2 0x1cce23b81c68e63 0x1c1a39ac1a9038d 0x4ac1e5470786fe))) (q (q (w 0x1ce61c983ac8e6f 0x5fa271c4e509c5 0x24c17744e5827a 0x1cf623a83c68e77) (w 0x10bc25a473f85ce 0x1d0e09081648e83 0x1ae42c947458086 0x1bce05b86f28e8f)) (q (w 0x6323a4c4a10969 0x12ac2568281088e 0x111e38384bf0976 0xb9a383c7310989) (w 0x11cc0e3473188f2 0x1c1e0a587070e97 0x1d360d4814b038d 0xeaa3a7c25b08d5)))) (q (q (q (w 0x374182475186b2 0xa9423547538716 0x7fc3a782490eab 0x3ca3abc0430e9f) (w 0x1cd4314475981ae 0x1d7639c85da8eb7 0xb9a3afc05904a9 0x28c2dc47618416)) (q (w 0x1d9615683ae8ec7 0x1a3b3c74107a5 0xbba3b4c4db09b2 0x11e4174476b8416) (w 0x1dbe02c80f48edb 0x17523b8c05904a5 0x1dd61d587738726 0x18ba16fc2df0e2d))) (q (q (w 0x1dc438bc6270416 0xa3425a47778c4e 0x1d963b284668ef3 0xfa425083590e82) (w 0xd643b2474187da 0x1dee0d980188ecb 0x6323bec1bd0d52 0x2a4377477f82c2)) (q (w 0x84c10686528f03 0x1ca639481828f07 0x9ba3c2c5130305 0x7443be453f8a7e) (w 0x6f409d877a8efb 0x82c3b8477b8386 0x82c05482ee8f0f 0x12ec24481c08f13)))))) (q (q (q (q (q (w 0x1e3602280f48f17 0x6e23c7c43907a5 0x2a40dc47918e12 0x1a9e06a86a68f27) (w 0xbba3cac4c908d5 0xd6c05184390e2e 0x132422385b908ca 0x4840ff874d0c6a)) (q (w 0x90c12083ed07d2 0x1c02223c1610e0e 0x124c1f484470992 0x16e60548762888f) (w 0xf4a3b1c0710215 0x3540e64797888a 0x12440d381c68f33 0x119421f82810956))) (q (q (w 0x1e76264849c8f37 0x28c177479f8926 0x7fc24d879a8f43 0x90c1f6814b0926) (w 0x10c09081650312 0xfa41f584470f3e 0xd5c1734447860e 0x52c3cc85ea8f3f)) (q (w 0x135426980068f47 0x13561c985ea89a7 0x1e8a3d2c0a901e9 0x111e3838741088e) (w 0x173c3a0c35b05d1 0x1e9e06e83028f47 0x1c1c11686b50bd5 0xeaa35ac4470cf6)))) (q (q (q (w 0xe342ea47a986b6 0x1eb616787a68f57 0xd643b647af845a 0x1db635a814b038e) (w 0x1df6090877d02c9 0x1c3d8c0d901e5 0x144c26d84d90d76 0x19d42fc81eb0306)) (q (w 0x1df40c981610c2a 0x26405380a30b82 0x7cc315876d0126 0x1c1c02181ff0f5e) (w 0x3ba26cc6b5088e 0x132426c44db8126 0x37406a85dc89b3 0x96c1f6846a8a27))) (q (q (w 0x111c1f484d9066e 0x92212dc3a505c2 0x7fc32f8447864e 0x1364183879a89b3) (w 0x10c0a581ff0eaa 0x124c12d83eb07da 0xbec3ab43eb87d2 0xfa41f6818907d6)) (q (w 0x136602980f487d7 0x7443a783110eb5 0x96c1f680430296 0x5941f48493093a) (w 0xfae021812107d6 0xfaa35ac12b02e1 0x7443bd43eb8992 0x7fc09080430dee))))) (q (q (q (q (w 0xc0c23c81ca8d77 0x640a187128eab 0x1d5e23c83028e27 0xfb41f4849b0e9d) (w 0x6cc389449b8086 0x126c389c1bd0386 0x48437b83ed07d2 0xa94138818507d6)) (q (w 0xc9c0ff83110492 0x1aec0b280430312 0x176a0b2c0430242 0x96c383814b0f32) (w 0x3d20b2c16504b7 0x3743aa43eb814a 0x1aee1c685ea8937 0x3ba37bc05901e5))) (q (q (w 0x1d642f54707812e 0x28407a474f80b2 0x176402c85d28eab 0x1db61c586148eb7) (w 0x1d343bdc7230c55 0x59612181650296 0x5940ff8311088d 0x6fa0b2c04304b6)) (q (w 0xd6c2e7425b834e 0x1df6264866c888f 0x1e523cdc31f02c9 0x92415283ed07d2) (w 0xccc02181ff0f36 0x3942f5479582ca 0x19ec33682cf0606 0x8b43ca831f0656)))) (q (q (q (w 0x784248479582ca 0x1b742ad41e183c6 0x1eac36d41e384de 0x52c0e9877a8ab7) (w 0x1b6e3cd874d02ca 0xcac314822d0ab5 0x1d343cd862b02ca 0x6409f87128ab7)) (q (w 0x4840e181bd0366 0x92413e8271054a 0x1b6c2ad86cf0666 0x10c0ff81210f36) (w 0x12c40b283ed07d2 0xc5c2d1413f8f2a 0xfa623882ea82cb 0xfb61ea829507a5))) (q (q (w 0xf222adc39b0989 0xcda367c1b908ee 0xc1236dc243047e 0x127236ec2330736) (w 0x1c4e2498403099e 0x124c1fe83bd07e9 0x82c37082ea8ef7 0x14a62be85288f2b)) (q (w 0x1e6e226844f09ed 0x19623d5c39b0d55 0x2f40e147af882e 0x12ec24481bc8f67) (w 0xb9c175834b0126 0x1ede21c84b88f6b 0x6ea3dcc2330605 0x125c1fc47bb891a))))))) (q (q (q (q (q (q (w 0x138e27180068f7b 0xef41fd849707e9 0x1ee616787b88f7f 0xf923e0c3b907c5) (w 0x127c25e47c38772 0x1f1e1de83ee8f8b 0x14aa3e4c4a10985 0x1cbe10b826f0e5e)) (q (w 0x1f2e32e820b0d21 0x47c014818f028d 0x1176214845c831f 0x89a124c1ff0491) (w 0x7f4114422783fa 0x8ae0fe822a8453 0x51a224c4270891 0x47c0a24147823e))) (q (q (w 0x52608f8148828b 0x10d221bc41f086d 0x107c2194435883e 0x57608c815c8867) (w 0x114a098c1170261 0x108c1dd44538842 0x4ce08b81328777 0x1c3209ac1170269)) (q (w 0x3940e6406380c6 0x1f361b083aa8e1b 0x1afa3cdc4210f35 0x137c00346bf822e) (w 0x135e26b800689bf 0x60a003c4dd000d 0x14440c144dd8a1e 0x60e28a81828a1f)))) (q (q (q (w 0x9ba288c53b04dd 0x150413745158a7a 0x14f62a1826e8a77 0xb5a137c54504dd) (w 0x154416b45418a9e 0x150e2b083ba85af 0xeea2a2c5650775 0x15ec26e43bb8ac6)) (q (w 0x14462bd851089bb 0x15a227fc57d09fd 0x15f426b454f8afa 0x143e2be850e89af) (w 0x140228ac57d0a29 0x15e428445018af2 0x14ae2bc852a8a13 0x150229ac5790a69))) (q (q (w 0x15e42a145418af2 0x14b62b9852c8a87 0x60a003c573000d 0x15cc29d41838ae6) (w 0x13b62af84ec8a77 0x14ba27dc55f09f5 0x157c29b452f8abe 0x152e2af854a8a6f)) (q (w 0x137a2a8c55f0aad 0x157c29e44df8abe 0x141629285048a7b 0x13ba286c5250a19) (w 0x149429144ef8a4a 0x9e613c80188a47 0x62100c2010031 0x191c00c41fd83fa))))) (q (q (q (q (w 0x7fe0ff80188a4b 0x62101c2030031 0x9fc00c427384e6 0x155e307801884ff) (w 0x622afc6430031 0x18f400c45618c76 0x159632580188ac7 0x622b4c63f0031)) (q (w 0x166c00c45738c8a 0x15ee32080188af3 0x622bec6250031 0x16ec00c45858b0a) (w 0x5e00b82808033 0xa022cdc5f10501 0x4c140400f801e 0xa06303859a8027))) (q (q (w 0x80a292c6050a49 0x4742a24203824a 0xeee08e83ba8a8b 0x155a2a1c11d0a85) (w 0x18042af45578bda 0x15862f985608abf 0x15922b1c5f70ac5 0x17ec2b445658c16)) (q (w 0x15ce30185728ad3 0x15ea2bcc5950af1 0x17bc2be457b8bfa 0x16062c085848afb) (w 0x1b3a00cc5b50031 0x4ac1e645858256 0x4c00b86488b37 0x7222ddc69d001e)))) (q (q (q (w 0x6cc0df45f181ca 0x181e09d81be8c03 0xeaa307c0d50bd1 0x81417c46258696) (w 0x18f625484c48c77 0x18fe0e1818f0215 0x190616982d10e4d 0x3d2321c35b0f41)) (q (w 0x49c1e546458146 0xb9c04984750386 0x554394464785de 0x6440a3414f829e) (w 0x12240dd81bd0056 0x1da2324c4bf0976 0xe14382464b819e 0x1b3e05b85628d3b))) (q (q (w 0x3d2393c4890979 0x54c3e047cf813e 0x1f4e1c383aa8fa3 0x10da3eac24107f1) (w 0x138a21bc53d0ad6 0x3cc053809901b2 0x26407747d781ea 0x12427147d9819e)) (q (w 0x1f5e3ec87d700a2 0x33c3edc1af0391 0x1f7e1a682e68fbb 0xd343f0c3850755) (w 0x1f4e1a687d28fc7 0x33604c80cd01dd 0x11ea3f2c4790391 0x12b425d43c18782)))))) (q (q (q (q (q (w 0x1fa61c985e88fcf 0x60e0fb81830a41 0x1f82275c00709d5 0x4b410a452186a2) (w 0xf9210ac3c70792 0x1fae1dc87e182a6 0x137a3f6c393098d 0x82c12b47ef812a)) (q (w 0x19404047f180b2 0x34c079406580e2 0xf242ff40718092 0x192a069c117023a) (w 0x3540e4464b81b2 0x1fd61ac83ae8fe7 0x11ea3fbc4250969 0x65c26147f9835a))) (q (q (w 0x1ff60cb84c68ff7 0x5c408c803909a5 0x29c04c83c501e6 0xae417482e700aa) (w 0x15ac288854b05a2 0xa2414d84350ace 0xf1620f83af0756 0x1ffe21284210985)) (q (w 0xae22a6c7d70a99 0x70a2a6c54d0346 0xe40b8480183b6 0x10d2401c04901e6) (w 0xa24402c5110ace 0xb443b04807883e 0xeac14d8807078a 0x8442a643c5875e)))) (q (q (q (w 0x34c1d783ab0536 0xf161e2873f0416 0x1fea2a6c41f1009 0xf32402c1950e96) (w 0x14442a348098046 0x71a405c2b90a8f 0xf1c1e6847702d2 0x202c2118214901b)) (q (w 0x1524294854f086a 0xa2440645298572 0x72a294c529050a 0x3d22a4c0f302da) (w 0x108c1e4454f8046 0x138c093826f101f 0x34c406820f1002 0x201c049808301b2))) (q (q (w 0x16415980f501e6 0xa6c0b380eb0a52 0xeac1e281a3070a 0x114c26140d3875e) (w 0x203623b83e4878b 0x1fda408c1950399 0x112c23447f7883e 0x12c426888138986)) (q (w 0x45c0b848158942 0x10bc40a48178232 0xab41d284a1096a 0x84439f4815875e) (w 0x13ac05948198862 0x34e40a80d28167 0x1f02275c03b07c9 0x3d23e0c197032a))))) (q (q (q (q (w 0xf2240dc051014e 0x844320481d8772 0xf8240fc2e905de 0x153a410c29f0546) (w 0xe4275454f80a2 0x4b401183ca89d7 0x20961dc83c69047 0x14fa404c12d1011)) (q (w 0xa3c1e64827855e 0x2541b548298516 0x14ec3b485550132 0xb941e3482b8a7e) (w 0xa3c2a64215842a 0x14542b783c4905b 0xf2440e846f0846 0x76c12d482f9052))) (q (q (w 0x5a407a81c70126 0x20bc0b4c12702de 0x3ac19f838f105a 0x96e0ce80d302ce) (w 0x107c21a85190ad9 0x109421084c09063 0x59c07581689067 0x20d634e882c82d3)) (q (w 0x20d41e4846f0989 0x20d414e84c6906b 0x46408d81c6906b 0xeb40b488348233) (w 0x5a6069825b0237 0x95422983b90429 0x14ac254803b0986 0x14fc27b882b0ade)))) (q (q (q (w 0xa3c1e342158a2a 0x14ae12083ee84b7 0xbe241ac3b909d5 0xa74260483785b2) (w 0x203a41cc38f075a 0x364059480f883e 0x4b407980f50106 0x12cc417483b82de)) (q (w 0xd640da88391076 0x12843fd8361069e 0xb64063863a9077 0x4742fa85b30796) (w 0xd641b0883b022e 0xbc0fe41178696 0x34c08b8168823b 0x164187865281a7))) (q (q (w 0x3542f0411781e6 0x11ea08bc11702d3 0x54c07a83bb05c6 0x6b40e381df02da) (w 0x1ec22d9c19d0a2e 0x137c2d945f58092 0x198c40d87d90bea 0x34c2ff868b022e)) (q (w 0x94c2a78218822f 0x194c11680590566 0x198c16c830f0616 0x153e01081708433) (w 0x14434480f502a6 0x33c10c84df092e 0x8662fa85ff0196 0x3cc0d7805109bd)))))))) (q (q (q (q (q (q (q (w 0x145c29882190a92 0x17d42ff868b0a32 0x6b40b485488433 0x200a0b4c19d0432) (w 0x1e1426f8501026a 0x54c1e242198a2e 0x15dc0d681c703be 0x206c3ec87d70432)) (q (w 0xebc1c0829b02d2 0x1a2c0da819d0756 0x34e06981170bfe 0x45e16c80c705f1) (w 0x1cfa08ec11f0239 0xf1a0b4c2850512 0x130a10cc41f0846 0xa2435843c58952))) (q (q (w 0x15dc2294289850a 0x1c406687288a63 0x15260ce81eb1036 0x34c1d280eb0675) (w 0x18ee0ce85168b67 0xd3c41c853d03d6 0x3d2358c4a106ba 0x5bc09680f3042a)) (q (w 0x8560ce854d105e 0x170409380c71001 0x852394c35f1052 0x46c1d3833f071e) (w 0x3ac394811b8d62 0x85633a85f902ce 0xe1440a81a30a51 0x8541d583af0536)))) (q (q (q (w 0x92c069867105c2 0xd5c08d42158b66 0x202a08dc6750bf2 0xebc0b481a30536) (w 0x197c3f1811b0756 0x19d42d9824b042a 0x15a2069c0d30ce2 0x19dc00b800f0026)) (q (w 0x85615783ac8237 0x95a294c7e90755 0x18f427b45b380b2 0x1ca616882e68d63) (w 0x94a3ecc4ad0979 0xee41e54803841e 0x20560a981709017 0x632417c57508a5))) (q (q (w 0x12b41fa83ef0336 0x12fc25d8441090a 0x20f61c987509077 0x1e6241fc4ad0971) (w 0x59c3ad884182da 0x210e14d83aa8eb7 0x7323ebc7d704dd 0x115c1fb484582a6)) (q (w 0x33440d8768908f 0xe4c1d5407180e2 0x2126009811c819b 0x176c425c0d501e5) (w 0xe3c1c2853c909b 0xe3c1c2853e909f 0x214e32580f290a3 0x213242ac44b098d))))) (q (q (q (q (w 0x21363ad80d30622 0x176242bc3930bb1 0xb443ef48599096 0x216e0d681c68fbf) (w 0x21761ab82b3075d 0x95c15782b30fad 0x82c40b885f8d3a 0x205e42c820b0432)) (q (w 0x214c3eb88510429 0x217c34e8783040e 0x205c32985ff0d16 0x1baa2ffc75b109a) (w 0xad41d7475b8992 0x48c08f81ba8f07 0xc2c24583f4902f 0x31c0648018909b))) (q (q (w 0x2106420884a90a7 0x216606a83930d89 0x1d0a429c0b910a5 0x66e1fa83ef0336) (w 0x17fe069831b0bfd 0x17723a1c4a10981 0x42a425c0591096 0x212c327485f80ea)) (q (w 0x1e642ee48618bfe 0x31c0de486382a6 0x219e41e85dc90cb 0x177433a85f90a91) (w 0x17fc43083270cbe 0x15262ff867b01a6 0x1f5a434c8590bb9 0x12ec255811b052e)))) (q (q (q (w 0xd5c1a685c10eb6 0xd2c193865f06b6 0x17e626486750bf2 0x17e43ebc0cd0bb9) (w 0x17fc06988610a92 0x152629c823c81a7 0xabc128829f0759 0x82421883c68bf3)) (q (w 0x1426284815c8bff 0x17a2430c23104a1 0x20841d6486b8f32 0x210e42183ae9043) (w 0x72a436c159038d 0x137c325886f82b6 0x8e2438c5170f0a 0xf82439c3e102b6))) (q (q (w 0x208443ac29d0532 0x21de10586469043 0xbba43cc3910759 0xeb243dc213014e) (w 0x2f40de42b7856e 0x7e40c381fa90fb 0x7ee21c84b683f3 0xf1a43fc20b04a5)) (q (w 0xe341d54881885e 0x134c29382169107 0x10f40a083d28a4f 0x221e249849c910b) (w 0x4fe1f7813f07e1 0xf4a444c38d0759 0x13bc137488b877a 0x103424e488d855e)))))) (q (q (q (q (q (w 0xff41de83d0911f 0x184618d86109123 0x1e82449c4c9111d 0xef409f47a18416) (w 0x127244ac49307fa 0x224a24ec49307fa 0xf2a36bc4390dae 0xdd425f48978416)) (q (w 0x1cf639e82ea9133 0x226e19f834505d1 0x191244ec0a905d5 0x28c077489f80b2) (w 0x6f40d9811c9143 0xed2451c2f90386 0xfba452c4cd0596 0x4f40e1423f847e))) (q (q (w 0x77c3fc48a7839e 0x22ae0d4847a9153 0xbe2295c4970a55 0xdf425e48ad879e) (w 0x1c561de8714915f 0x1cd2458c1a90fe5 0x87c1e848b382a6 0x1c8e0a98722916b)) (q (w 0x22de0de81750381 0x20fa45cc13d037d 0xef41ea483f8872 0x22f606e86c89177) (w 0x1d616280750101 0x1bc2040c45908c9 0x100c3ce42c5899a 0x23061a584bc917f)))) (q (q (q (w 0x230e09e80b5037d 0x72a17ac2f507a9 0x5c2b148c58d8e 0x231e3348013001e) (w 0x232605a80c10ac5 0x512465c16102f9 0x132437848cd805e 0x1f663ec818c919f)) (q (w 0x234604e80af09c5 0x3c00980170af1 0xf418148d38b56 0x1c4246ac0e70396) (w 0xe6c38848d78716 0x2366049876e8e23 0x1c42303c0c90c0d 0x10bc1e448db81ae))) (q (q (w 0xb2c08a807e91bb 0x1b96372830091bf 0x1ab202ac05501e9 0x5043cb48e181ba) (w 0x238e0b381da8283 0x89a472c2ad0759 0x58442348e7852a 0xaae1558248908f)) (q (w 0x2242474c21f05f1 0x121c17c48eb85e2 0x23be1be84ba91db 0x1c6a478c28706d5) (w 0x23ce41c829908e2 0x117247ac34b075d 0xa9e232846d054e 0x232222ec02f044d))))) (q (q (q (q (w 0x124c09f48c98186 0x1b5e26486d6827f 0x230a465c4071195 0x101c42348c3839e) (w 0x20661b18818908f 0xfda21bc41f086d 0x230a1f9c3f308fe 0xa1c0b443f78366)) (q (w 0xa261b1828882d3 0x9ba461c12b0ddd 0x1cda47bc34d06ae 0x27c3f747378772) (w 0xde437847ef8232 0x1e2c24388ac91f3 0x31c1be84bb097e 0x212600b8848915b))) (q (q (w 0x5d412e846b08b2 0xbc14a81470452 0x64417c81bd031a 0x122425684ab023e) (w 0x1e2c25f842d090e 0x5d61be80c70976 0x5c212ec12f0371 0x149a0aac1550092)) (q (w 0x2c08044878232 0x63e0c781470212 0x149e25583730975 0x12fa47dc4190f39) (w 0xa4c22e48fd852a 0x1b5c1e883d311ff 0x34418149018872 0x1ccc1f1490385aa)))) (q (q (q (w 0x8cc1f04733832e 0x241e06e80f0920b 0x21f2484c441097d 0x6bc0e5487d839e) (w 0x1de4173490b81c2 0x13a4058490d86c6 0x2312487c11909a6 0xe2c2ee491181ba)) (q (w 0x39438849138726 0x11d421a83c68e23 0x384073890e922b 0x2a42c2491781ba) (w 0x71c01c80e88b0b 0x1b0c26149198392 0x246e29c823a8d87 0x24761d682870755))) (q (q (w 0x53a3cdc1190f35 0x464269414f8232 0x1e08c800689a7 0x190226bc11909ad) (w 0x46427146418232 0x1da608c876889c7 0x145a26fc11909bd 0x46428c45178232)) (q (w 0x1e1608c87848a33 0x143a26ec11909b9 0x46440f450f8232 0x1ac608c86b0903f) (w 0x18ea27bc11909ed 0x4640c1463b8232 0x1c608c80708307 0x2ca415c1191055))))))) (q (q (q (q (q (q (w 0x46441840b38232 0x192e08c864a9063 0x2342438c11910e1 0xc4c33c41198232) (w 0xcac2d048d18b5a 0x2346468891f8622 0x248632f831f0b3d 0x142e26f850b02b9)) (q (w 0x23c4491c53b0aa9 0x19c438a867291e3 0x137c28b47158c9e 0x12644688920924b) (w 0x19c409586149243 0x5de0a58176924f 0xac01481010211 0x134c273400b8016))) (q (q (w 0x3c009857a8053 0x9ba080c683002e 0xdcc469410989c6 0x56439a44e786fe) (w 0x23f614988fc9253 0x5e2495c12b0371 0x1dfa013c17d004e 0x24b61f9877f8242)) (q (w 0x1f24497c1990e69 0x7bc1b1835309ee 0xe6411782fe9263 0x24d606b80ee9267) (w 0x125c0b1824707e9 0xe241c1853e926f 0x114e0cb84529273 0x12e249dc2070211)))) (q (q (q (w 0xf4a49ec427085a 0x109c13b83d108ba 0x52c1fc493f8856 0x250e01f82489283) (w 0x25161f8804307dd 0x1e624a3c0e70211 0x109c45a494982a6 0xe5c3cd48b58856)) (q (w 0x24424a5c4c30d56 0x8b41f9494d82a6 0x19dc1c58910929f 0xfcc1f7814b092e) (w 0x246a4a8c42b0852 0x22bc2e5491b89c6 0x1e9a4a9c6a1115f 0x1a324aac1cb08f2))) (q (q (w 0x236c2f349578416 0x256e3d585e692b3 0xc342d587870cd1 0xa6c08447878632) (w 0x1a3437483d292bb 0x10ac213818b0312 0x3743f287a68313 0x7c40f989528317)) (q (w 0xbba374c427085a 0xbf40e647e5836e 0x14623e1c7c312a7 0x258647b895f83ce) (w 0x1a0a4b1c6b30d49 0x3542f34965899e 0x25a63b4885092cf 0x20360a9880d038d))))) (q (q (q (q (w 0x12d2014c02900b5 0x253202dc4a306a6 0x18d2251c1530f86 0x1f0e06980590f4a) (w 0x1f0e3e1831f0b55 0x54c40689530e41 0x15de28c8576929b 0x11924a9c4bd0d41)) (q (w 0x6f24b5c4270852 0x13244b5496d8186 0x119c1c588e492df 0xc8c18886830cee) (w 0x1d92472c4270852 0x25bc35084270852 0x25ac4b288e50cd2 0x239618986688ecb))) (q (q (w 0x25963b284190c3d 0x19dc3f5c2330fd5 0x100c34a87af12ca 0x25ae3b2840d0d1a) (w 0x259417d87c30f5d 0x10344b583110cd2 0xc5c34147658eca 0xf2a3b2c96b0eca)) (q (w 0xbaa3d7c12d041e 0x98c23247c38416 0x98e213842908d2 0x21da4b2c0cf01dd) (w 0x4c41e5496b86b2 0xe3c22684c08263 0x12c41d284d092df 0x259c07949718eca)))) (q (q (q (w 0xb2c2c6805712cf 0x25ce213842908ce 0x1f243ee844f1249 0x12c4bac1eb083a) (w 0x1ca24b3c96700a6 0x1a524bbc20b06a6 0x1a0c4b9840712ce 0x25e60d1858c92e7)) (q (w 0xf7c129497b8596 0x5c40a780230f92 0x7cc31a8801024e 0x3cc07a80830126) (w 0x1643b2841d03d6 0x18ea0a7c5ab0c3e 0x7d4059497d89be 0x1fc401d820f0167))) (q (q (w 0x20c02c875f04ae 0x8f429b863a92ff 0x19da4c0c41d05f6 0xa644c084c505fa) (w 0x36c05949818076 0x82c10787870cee 0x7cc4bf89810ee2 0x7ac07980f50106)) (q (w 0x1a541fd868d0942 0x109c214897b08ce 0x151c15d40b380b2 0x187c0a780b28577) (w 0x16ac4b8868312e6 0x119c16384d08167 0x12c421384290836 0x25f20a7c6590eca)))))) (q (q (q (q (q (w 0x20d40418823083a 0x151e1dc80f301ea 0x151c024805112e9 0x16ac34a861f03d6) (w 0x4b410983ca8a8f 0x10142a3868c8f0f 0x1a0c1638467081e 0x2cc32c814f12e2)) (q (w 0x1962059c4270852 0x25ec234414f84c6 0x14fa131c4270852 0xeb41a7835d053e) (w 0x1da41318683075e 0x3d401d80830046 0x1d7c02c825701e6 0x11a4156841d029e))) (q (q (w 0x19620a7c4270852 0x101c34a841b12ce 0x10a4232814f0c3e 0x2ce2d580b3084e) (w 0x14fc077808b0ed1 0x206c3f180a90f26 0x1ba4334408b883a 0x20740aa828d0116)) (q (w 0x34c31a812b0e6e 0x1a541dc882112b2 0x119c20784050d1a 0x196430f84270852) (w 0x2cc35084cd0d06 0xb244bc408b8b56 0x22e32c861f0116 0xeac0aa82b312d1)))) (q (q (q (w 0x20041a58127075e 0x206c0548635097a 0x24c213841d085a 0x16407980f50106) (w 0x1334341861f0116 0x1d942d580b30d42 0x10b40f488ae829f 0xa2c1d74263884e)) (q (w 0x18ea146c2b304ae 0xeaa2a3c41d109e 0x98c2a387379182 0x109c216814f0cd2) (w 0x22c30f8059051a 0x1a8426686830b56 0xe435a414f8166 0x34c40486350ed2))) (q (q (w 0xe3c1c588510a9a 0x20c02c841d070a 0x14f431d42638d1a 0xabc26284a70a8f) (w 0xfec131863d075a 0x3cc20e814f0d2a 0x187c02c828d01ea 0x133434185ab0116)) (q (w 0x25a20a7c0b30d42 0x95c1d6803b0046 0x53c23382ad0ebe 0x3cc07a8083051a) (w 0x1334341808b00b2 0x16ac213841d0852 0x22e30f80b30d42 0x22c234897b0c3d))))) (q (q (q (q (w 0x12da0a7c4270852 0x98e34183af0696 0x22c23482ad029e 0x1a842138429085a) (w 0x20d40c4408b8166 0x2a405386351056 0xc3c3348357083a 0x14ac34a80f301ea)) (q (w 0x1da20a7c4290856 0x214425bc82b12ca 0x1ad61c7833f083a 0x19a445a88250d19) (w 0x1ad41ab828b051e 0x1a540a7804f008e 0xe3c1c586770a56 0xebc1d6858d067e))) (q (q (w 0x106c23382ad0592 0x10ac21384290cb2 0x83c01083ca808f 0x3d441a80830ed2) (w 0xbaa0a7c3b901e6 0x1074320820b0132 0x3bc04a88ae8797 0x1da41e586690c96)) (q (w 0x21440a780530096 0x256213841d085a 0xacc104825b075d 0xeac1a184c48413) (w 0x14c02584b68797 0xf2c29f814f096f 0x208410480950756 0x256350841d0772)))) (q (q (q (w 0x62449f86e90c69 0x14720a7c68d0822 0x694029804b09ae 0x8b440282550313) (w 0xb344a8807b0fba 0x1a542038467055a 0x11c125814f012a 0x109c13e82770852)) (q (w 0x1a84266868302ce 0x19a41868676808f 0x95c12a820b0466 0xab4165858d00ae) (w 0x196434a868d04c6 0x106c2038411055a 0x22c023846508d2 0x10a421680b30d42))) (q (q (w 0x1da2023c5ab084e 0x138a03dc78502a2 0x2552045c0d101b6 0x25606e8037006a) (w 0x2ce0ae850f0a0d 0x256c35084cd1279 0x98e167890c829f 0x9de1fd895704a5)) (q (w 0x11c0a783190ced 0x52c0e6414f8d06 0xb36165846884fb 0x13da1e5c46f07c5) (w 0x1b1c2f84507853a 0x1e0a28ec38d01ca 0x14742f3452b86ba 0x1c27a458d829e))))))))) (q (q (q (q (q (q (q (q (w 0x8b413b40079232 0x1a5424b83f907e2 0x10ac214814b02a6 0x172a13bc58d0cee) (w 0x30c05e86690f52 0x1f52061c14f008e 0x52c0a98695092e 0x60a1fcc42b0852)) (q (w 0x1ea41d5819d06b2 0x107630f814f083a 0x11c1fc885b11ca 0x5b413b43f98c3e) (w 0x216c20e42778c3e 0xfe432c88e504ee 0x9de2c68677008e 0x191c4b5834b12a5))) (q (q (w 0x196418986690416 0x53c0238427085a 0xc74346858d0cee 0x163433b80c3114e) (w 0x11c31a8277039e 0x109c2168736808f 0x11c0a781f30d42 0x1d8410586e0808f)) (q (w 0x11c1c985e68187 0x2bc3b44047829e 0x12406d80f0829f 0xfe6266870e84ef) (w 0x1076108825b05cd 0x11ea213c0dd1089 0xa843a143438686 0x14ec2aa83688853)))) (q (q (q (w 0x24605b80908857 0x22c44d855906d1 0xbac145830305fe 0xda2216c2cf05d2) (w 0x114c1e244f584d6 0x1e142c6c3990a77 0x15c429d87848b57 0x15c602480f28a77)) (q (w 0xcfc41545cb81b6 0x1d8411a81690432 0x29c16787f10416 0x25dc11d45e7853e) (w 0x174a30fc53904de 0x138c30f463591b6 0x242c21081088c3f 0x145232cc1530fa2))) (q (q (w 0x242c299816b101e 0x25432c891b0476 0x226c145820b0426 0xa7c17482eb120e) (w 0x37435682cf0f4e 0x5a410c861e812b 0x246c3f8820b0bce 0x17d404c80a7053e)) (q (w 0xb3c3d380950946 0x25631a80dd0d5a 0x10b42a9829f0a21 0xbac145889b06d2) (w 0x23da216c2cf05d2 0xba41c480ef0116 0xf40b844a3859e 0x36c02483030a2b))))) (q (q (q (q (w 0x36e26688f88093 0x141427181350091 0x7340a8891a8093 0xb9414385b3129a) (w 0x3744708303053e 0xb3c36080a70132 0x14143ff826e8a0b 0x3740248303053e)) (q (w 0x25436080a70132 0x238419f82cf036a 0x9bc103891a8a0b 0x1b0c0e6842102a2) (w 0xc0c14f8395129a 0x12447085e7859e 0x1b04053809901ba 0x141417381b5012a))) (q (q (w 0x4d40b84095859e 0x7c12684868a0b 0x7c126872e8c3f 0x19a618180f1053e) (w 0xbac251801f01e9 0x226c33444a3859e 0xba4175828b0d5a 0xf7c0e64677859e)) (q (w 0x18d2346c6c30d07 0xa141d74095812a 0x1a5613788f705ce 0x1752350c4b30b09) (w 0x7c421646b58152 0x1752216c585083e 0x10b62168585926a 0x19a631980dd0cd1)))) (q (q (q (w 0x9dc068876f090d 0xb3c17482eb0516 0x108c0d5847a81a3 0x3c433b861f084a) (w 0x34633480d10606 0xa2c44d8277085a 0x3c616782e905d6 0xb3c17486a10b09)) (q (w 0x3c604a88e101e2 0xa2c44d827701a1 0x3c416782e905d6 0x1ad2068c8e1012a) (w 0x98c13740f18736 0x6ae1ca83990942 0x34404a80f111c1 0x8443cf40d19036))) (q (q (w 0x1da4045857081e3 0xe0c1c4893904de 0x18cc2518099014e 0x22e16780f111c2) (w 0x26404580490d29 0xb3c31984a3014e 0x25447083830712 0x1794251404981a2)) (q (w 0x23841c680490152 0x14dc417404981a2 0x103c236408b8476 0x21541f940958872) (w 0xd541b2810881a3 0x6c2a740f18156 0x98e2bb84528213 0x131c39082a10332)))))) (q (q (q (q (q (w 0x20cc16782ff129a 0x108c23d42778c7a 0x81c137442d884a 0x67e0cf878488db) (w 0x128e09581a90d7d 0x85a29bc43907ad 0x1554288852d045e 0x14b614583690aa6)) (q (w 0x153e1b183530a7d 0x67c0ca802902e1 0x13d2014c7690f0a 0x4a4377419f84ce) (w 0x79c31d4267815e 0x11b623682e689eb 0x5c228ac0370a29 0x145418180390066))) (q (q (w 0xc0c07084d28a2b 0xa2c1b4852d0aa6 0x128c070808e86d3 0x10b413381ed020a) (w 0xb3c17481a911aa 0xe2c1b4408f8dde 0xba4175889b011e 0x6a446a842d04ce)) (q (w 0x10b427a408f859e 0x2354047809d09be 0x9dc13382cf0352 0x41626f84f4811f) (w 0x23c09586ef013a 0x6a4133842d11aa 0x1cd2047c1f3059e 0xe6c2f241ed829a)))) (q (q (q (w 0x128e266862c86d3 0x141410b852f0a05 0xc0c019803904aa 0x13d6000829f0536) (w 0x13428280390605 0x14f43978503046a 0xf42026c00109ea 0x26c07844f5890a)) (q (w 0x140e1fd83d081e3 0x18ea296c0e10fb5 0xe6429e85750b1a 0xc0a2a9c94d0ffe) (w 0x7c0b8823b038a 0x11ec2718025041a 0xe6416783bb0a5a 0x9400f81708777))) (q (q (w 0x154a2aac90b09c6 0xba4175828b1136 0x6c12b4553859e 0xc0c01b85048ae3) (w 0x13fc26b80e702a2 0x16160a9823a89ff 0x179c0e6815109c5 0x1094261458d8a5a)) (q (w 0x1da40ce84530b56 0x13fc2b7858d01ce 0x14b41cc82cf0046 0x108413144ff929a) (w 0x1b0c0d6814d0adf 0x60a2d5c1c9039a 0x14ec2a1847b0952 0x5c40ce81c5085a))))) (q (q (q (q (w 0x41c48b801b0042 0x253427f82e70b56 0x23c2a982cf0732 0xef4281442d84ee) (w 0x18bc31886d50a07 0x636023818c8a77 0x4a007c047001d 0x11c00b4013808e)) (q (w 0x150e023883a802f 0x21222a9c0470fb1 0x11c49645e7808e 0x11e023877e8c3f) (w 0xc0a334c7f70d3d 0x114c261423b8476 0x12841b1853d0aea 0x1fe233bc277067e))) (q (q (w 0x54c1dd44a5894a 0x15f21ddc5550a6a 0x1341dd4555801e 0xb3c0d5854f0a7a) (w 0x9dc1cc8395011e 0x19da026c3630942 0x253426182e70842 0xb3c1cc84a109fe)) (q (w 0xbaa0d5c08f04ee 0x6ac16782e9009a 0x10b413b839b0bca 0x2c4276863a809b) (w 0x12841e087488357 0x7ac10981ab010a 0x12416786cd05ce 0x7d40b3804d011e)))) (q (q (q (w 0x14540f58028810b 0x25f4073858c8053 0x82c01483c3094a 0x13402482cf0426) (w 0xa6296816704ee 0x6aa1ddc4b30109 0xbac1dd880903d6 0x2141b3852d0052)) (q (w 0x59c0478049059e 0xcbc3404029809a 0x1fdc10583590cae 0x12401485a90432) (w 0x8ea014c04d02ce 0x21600280e10cb2 0x1da407381510399 0xe0c49c8535010a))) (q (q (w 0x84c10880858712 0x9dc167876105ce 0x82c04241ab809a 0x13413b82cf0426) (w 0x2022042c1ab06ae 0x14b4058423b886a 0x15ac04282eb0476 0xd5c47b853d09de)) (q (w 0xe241c181ab06b6 0x1240478277059e 0x1260b38029009a 0x15ca042c39b0b25) (w 0x6ae00780170026 0x84c10889470b19 0x9dc1cc8395009a 0x8441442118a5a))))))) (q (q (q (q (q (q (w 0x16ac083842b122e 0x253410882e705d6 0xb3c02483950732 0xa4026808f04ee) (w 0x2352014c27706d2 0xa6c12840498352 0x4c2aa404d853e 0x47c0df408f802e)) (q (w 0x5c2ab42118246 0x100445d423b801e 0xd9e0f3851684ef 0xda62d180a90c59) (w 0x16e42c880ad0b31 0x9de09e8276815b 0xfe21ddc28b05d5 0x621e0c87d0912))) (q (q (w 0x10b600780170026 0x8ea252c1270791 0x138c236423b8026 0x3c6055809b01e2) (w 0x632236c42f0799 0x104423244b3895a 0x14c2276c62f0daa 0xf4277c15d0a1a)) (q (w 0x1b0c0e683df0332 0x94a27fc2cf0606 0x145610682eb0036 0x13ba298c20d1275) (w 0x1c8415083df0332 0xbfc01d8029098e 0x138a2a7c6ad059e 0x13fa2aac099014e)))) (q (q (q (w 0x21227fc3990052 0x245a042c4ff01ba 0x14c428a82eb01e2 0x1b9c073852d059e) (w 0xe6404284ff05fa 0x2161c5839b072a 0x22ea078c3b90839 0x2142a7439b827a)) (q (w 0x13fe38885d4810b 0x145626682bf0769 0xa2c21581f10109 0xe561cc83950716) (w 0x104427ac43909e9 0x1e6c263458d83f6 0x16e609981b88b57 0x94217ec2fd0391))) (q (q (w 0x20141b34659850e 0xbac33bc0af09be 0x1a5449883948d2b 0xbf418180e10732) (w 0xb3c04281a90092 0x12433b42fd8a9e 0xb3c17e82e9013a 0x9dc3454049810a)) (q (w 0x108448286930416 0xa4024861d0846 0x24c45c4085840a 0x9de10c82eb0d16) (w 0x8c0df84a5090d 0xcbc2d442fd8126 0x17941c689350d02 0x6bc134841f05fa))))) (q (q (q (q (w 0x69c13b80850cae 0x1874211842508f6 0x12431982cf0052 0xf438685e484d3) (w 0xb3c13480e70606 0x203c34542698092 0x70217ec127027a 0x24d42f2438d8126)) (q (w 0x69c0e785a9071a 0x108c167842508f6 0x1874319826905fa 0x1a2a134c0490052) (w 0x246c20582130736 0x81404286930cae 0x71417f827707c6 0x384073847b034e))) (q (q (w 0x9b421282cf0d5a 0x16a40e784230842 0x1874319826911c2 0x22aa014c0290092) (w 0xa421182cf084a 0xa2c21540298092 0x9e20c80268093 0x1e5a042c409110d)) (q (w 0x115c1f840e18272 0x9a60af817c838b 0xf4a136c6d30bd1 0x4fa13bc4390822) (w 0x112c1f842cf88ae 0x155413742fd8986 0xe3622584c285ff 0x239a1cac47d11f5)))) (q (q (q (w 0xb61ea83d3005a 0x70c0d881370319 0x44c452439b837a 0x109602b8582883f) (w 0x12b40c680470389 0xddc0474487890a 0x1eac2c9408f86da 0x153e22583f2894b)) (q (w 0x177a33bc7ab0bbd 0xd4c27b46958d96 0xf0c17546a186c6 0x1ab636585928787) (w 0x1ad6022822d04c9 0x1afe08f812102f1 0x3822a7c22d0a9d 0x17c42f446c7890a))) (q (q (w 0xbac02482e88d9b 0x9de08f82768da7 0x116e0c6845b11a5 0xaa615482a50769) (w 0x12ea155c2ab0335 0x115423546e18956 0x1ba6057825c8dcf 0x158204ac2c70129)) (q (w 0x1cbe00b800f0026 0x8fa39bc4410319 0x237425f423f88aa 0x153e0a5854e8ebf) (w 0x1d96095820b0799 0x10bc25f834b0ec1 0x220423247658eca 0xd2c38183c68eff)))))) (q (q (q (q (q (w 0xf4c47e845c8f07 0x13243db848507a2 0x227222ec40d0872 0xfec44547978416) (w 0x1f4626f83668f4f 0x17523eac445097d 0x2ec3b147d98a3a 0x9de09282768177)) (q (w 0x8fa04ac4cd0129 0x125c426423f880a 0x14ee258853a8ec7 0x2402108c2110735) (w 0x564399439b881a 0x98412f826882b3 0x6c40c682950452 0x240c88147102e))) (q (q (w 0x123c17c83cf1146 0xdf40de8489097a 0x5d212fc0c70386 0x124c45f4175915a) (w 0x224c23f839a84c3 0xa56159854c84d3 0x1e9c255821d0bcd 0x10e43db823f1122)) (q (w 0xe6e1de84930992 0x16621e7c6a70bbd 0x1a9c2ec45e78d5a 0x12fc25687368e67) (w 0x116423547378976 0x3d23fcc2bd0fb7 0x121425e480180ae 0x207620786e29013)))) (q (q (q (w 0x632411c1290371 0x1c8c2d3445988b2 0x20ee31e8182905f 0x1141324845833a) (w 0x1c9606e87249093 0x63a426c51d0bd1 0x12fc3c584ad0322 0x374079418f8a4e)) (q (w 0x12ea43ec05910ab 0x63e2668379031e 0x1c6c390854f098d 0xa4411348878716) (w 0x2bc3e8425984b2 0x222e3f3818c8523 0x115c46589430c3d 0x121425d4187830e))) (q (q (w 0x224e3b7865a8c3f 0x2276335832d0cc1 0x2272444c8890b25 0xa42ed489d864e) (w 0x16d41be85629147 0x16d600a800d0022 0x10b2452c8ef0b21 0xdee1be836f06f6)) (q (w 0x62a216c1e90a2d 0x374361844b129e 0x1b92455c0dd04fa 0x3743a988c50a9e) (w 0x2274328454f8716 0xe2c3598886913b 0x22960f888a4910f 0x11f4242849f05f9))))) (q (q (q (q (w 0x4c00b81fc85fb 0x89611282210502 0x196c02c87590bd1 0x22be46d85da915b) (w 0x22aa45ac0dd11ad 0x53413148b9880e 0x7343618399035a 0x22e430686c50392)) (q (w 0x3741ed88bd0c66 0xeb4290882684c7 0x98c2f34827923a 0x13fc34a83250bcf) (w 0x22e638885da8d2b 0x1eda34ac0290d2a 0xbc41e848bb890a 0x7ea36bc4390dae))) (q (q (w 0x115417882250956 0x7ee21c88951122 0x12b407080810319 0x2062088439090a) (w 0x3860a982330935 0x1b72178c2810401 0x664284449b81ca 0x131c39088270d4a)) (q (w 0x16dc36280e70d66 0x142617d861d0eda 0x242444581930859 0xabc1a583510a7a) (w 0x1b761d683ab123a 0xd7e159835f075d 0x151a45fc19d0859 0x151e1d688f30a42)))) (q (q (q (w 0xf7c0cc82a10115 0x131c38f81c70e36 0xe2c46b80e70d66 0x205e40b85ee8117) (w 0x142608185090115 0x23c4253855b0ba5 0x24741d583ad11e6 0x1db430e80290962)) (q (w 0xdaa284c50905f6 0x1443e7455b9246 0x14602883ea8edb 0xeb23e7c55b0755) (w 0x18f42a348c591e6 0x1426284891d1066 0x142401484b10f9d 0x2314419891d0e0a))) (q (q (w 0x142417d89128a13 0xe0c1a883aa8a13 0xe0e40483d086a3 0x13ba2a3c2b304dd) (w 0x39c0cc86a51266 0x1b1439084c70d66 0xe2c045850902ce 0x39e28e85928117)) (q (w 0x62a272c41509c9 0x76c32445098466 0x1643ac85de83b7 0x1b1646d85e28d4b) (w 0x22c382c7110bbd 0x164a3e7c3250eb3 0x23163e788098e22 0x1a3606e868d0315)))))))) (q (q (q (q (q (q (q (w 0x2312401c0531005 0xc9433f468d8d1a 0x22e34685a70116 0x22e045868d0d89) (w 0x1a3604587cf0bcd 0x1f3c1ba849903b5 0x76e3468759099a 0x13663f784d909bd)) (q (w 0x1a3626683750975 0x71419285951115 0x101c346847d090a 0xdd448487e7008e) (w 0x22c20388ab099a 0x168a023c1db0eb2 0xdd4162408b8d4a 0x11e023875903b7))) (q (q (w 0x1a3c31087eb0d2d 0x146a346c0470cb6 0x185a352c1a509ba 0xcac2cb408b8116) (w 0x11c42646c58c42 0x168a3acc0470d0a 0x1b143ac832b0e46 0x1d4c30b47cf808e)) (q (w 0x1f3e3e780e10466 0x1a5c19588550b4d 0xcac2d38059008e 0x1f3c30d80470d2e) (w 0xcac45a859c8c37 0x186c32880470cb6 0x186c191868c8c37 0x1a361c586dc8c37)))) (q (q (q (w 0x164215bc2b70b1d 0x1a362ca85a90d1a 0x1a3236ec6f70992 0x1a3626486dd01ba) (w 0x1672362c54f0d89 0x11c362868d0a9e 0x100c19585e702ea 0x227230dc4c90c36)) (q (w 0x11c014861b0116 0xc8c045c7590656 0x16b445686208c37 0x22c023861b064a) (w 0x186e09588968117 0x1dba310c12b101d 0x1884345468d8152 0x108c21083e28c43))) (q (q (w 0x1b1622a87c68847 0x1ea0fdc4c903f5 0x1b760e3807b829a 0x1d161f8874507dd) (w 0x1e923acc20b1049 0x1cf431747a580ae 0x494248473d8e2e 0xa431544918246)) (q (w 0xa42b147c78c52 0x17ec3f5c0470f9f 0x203e00a800d0022 0x222e08d8029118d) (w 0x2276079801b01dd 0x207a456c1eb0f09 0x21ec07780f50066 0xef41fe83ee918b))))) (q (q (q (q (w 0x101c24348d58926 0xcc00f8640890f 0x3bc07a82ef05d2 0xd401b83e491af) (w 0x249241ac83501e6 0x227407981ad006a 0x1f7440881c9039a 0x158c08b801891bb)) (q (w 0x23861a5835906c2 0x1982472c3fd07a9 0x119a473c029008e 0x34c30a44498892) (w 0x1832479c62b11df 0x18a438b86270b66 0x186c23a87c291f3 0x48409283f48c37))) (q (q (w 0x17ec24b82411203 0x18ac02387c6920b 0x8e429a8784920f 0x49409087bc922f) (w 0xa419585628f7b 0x17ec008800d002a 0x246e2ca8609063e 0x21fa491c4390f4d)) (q (w 0x71c2fb889702d6 0x1244239846f05b2 0x8b41f882fd071a 0x494090849707ea) (w 0x15a4491855f0aae 0x3400a811f0fd6 0xb64248416b8022 0x1341d3842a85b3)))) (q (q (q (w 0x82c3b0841d04a2 0x15f416c85f703e2 0x11bc23886bf039e 0x131c17e838d068e) (w 0x47c491855f02d6 0xfd411685610c0a 0x15a424b83f10896 0x54006860b0fd6)) (q (w 0x13609081250022 0xfc40b5c44b0f91 0x1340908125092e 0x1c442eb404d8c06) (w 0x44006804d0bf6 0x1eac2e8404d802a 0x17bc05f81c085b3 0x47c09181f303ea))) (q (q (w 0xd1e145865885fb 0x1fac01482fd0c15 0x4400685fb07eb 0xc4c2b1441d802a) (w 0x12460088015001a 0x1d841d3819d0d61 0x101c2b58557122a 0x94415781690a7a)) (q (w 0x1a741fd855f0416 0x1814008800d002a 0x78e0f1839e8aaf 0x1ae42bec3190bf9) (w 0x19642ab857c8cb3 0x180c3de8491045a 0x342b0804d083a 0x1362e880150022)))))) (q (q (q (q (q (w 0x17f426383930ba1 0x136026844b0632 0x17ec3f582d90c15 0x440068015009a) (w 0x241401482fc809b 0xb660268603080a 0x182c3f584051209 0x44006801505b2)) (q (w 0xfd2026c04d0c06 0x246c00680150022 0x21d443042d98b2a 0x54248856885fb) (w 0x7021fac011001a 0x10762f7811f0246 0x165420e80f9102d 0x49408f853681f3))) (q (q (w 0x2740578006883b 0x1ce448c40078352 0x157c078816905a6 0x22cc27b85ed04ee) (w 0xd9c27081e70d3a 0x182c18c85fd10da 0x6a402683f503e6 0x246c16c85690c0a)) (q (w 0x4400680150b2a 0x2740a740f181f2 0x3c422687ec81f3 0x13418c85fd0bae) (w 0x3400a82d90ad2 0x13648d85950022 0x702078c2d305d1 0xfb20a7c5ef10a6)))) (q (q (q (w 0x186a092c125023e 0x7042f742d98152 0x47c09180930152 0xf8e43983e287db) (w 0x48c0f981f5029d 0x922091c11f0022 0x11d43c1414f8552 0x26405384de8553)) (q (w 0x124644185d687eb 0xd2c1b0885305f1 0x2d406085688a6f 0x1b7c105865e8aaf) (w 0x15a22bec3a5064a 0x1c2a2cac06100ce 0x90c362405f80be 0x6140c882a68bdb))) (q (q (w 0x103421d83d0854f 0xc161c483048bfb 0x1ec21c4c0591029 0xa6c15c46058096) (w 0x239215cc3af0756 0xa241d74659877a 0x22d42cc46bf86b2 0x1b7e17d87c70656)) (q (w 0x1636102858d0e2d 0xc7c2cc88590ba9 0xeb236fc6df0c56 0x24543e1470b8ee6) (w 0xb8418b87c68f07 0x18a23d5c6df0c5a 0x1b7c31687ab0646 0x1eae0d6807a8dbf))))) (q (q (q (q (w 0x1dde11682410eed 0x23541f88043029d 0x124c19683fd077a 0x53e24b85ec8087) (w 0x1da22f6c7fd09ed 0x1f1a3d8c0530096 0x72a3dec319064a 0x1f1e23c82d300f6)) (q (w 0xbba3b9c7730751 0x1f643154815840e 0x85e29782168fb3 0x18b2297c31d0b31) (w 0x2b446b4817862a 0x21ba429c6330b32 0xc54313486189d6 0x241a439c05710df))) (q (q (w 0x205e36f8637102e 0x1dce1ab81690ee5 0x18dc48388590a5d 0x14be2ea88170dbe) (w 0x4d4106802105d5 0x1e7e103879e826b 0x15320a7c3fb029d 0x12c429786270bf2)) (q (w 0x1f7c1e38773102f 0x9441d384c48ee7 0x14d40588005047a 0x16288853f09d2) (w 0xabc26082a104a1 0x8f412944c1871e 0x1429a80010036 0x1f0c1ad84c10a7e)))) (q (q (q (w 0x11d41dc879f0ec2 0x1c5c3ef877308de 0x18bc48382fb0c66 0x1b7c31b852f0c4e) (w 0x94c01d80f28003 0x11bc260882b0096 0x205c39e83c7014e 0x166431787df0c66)) (q (w 0x14bc38b84b10c4e 0xdc11e400586ae 0xea2260c25104ae 0xb9a274c38f055e) (w 0x17b2288c0a70c82 0x17b61c9863d0d3a 0x1c2e186870b0c59 0xacc15785ed0ba9))) (q (q (w 0xc3c31386330e16 0x209a2f6c30d0c5a 0xabc43c470b90a2 0x29400e86ee8e7b) (w 0xa94224477387d6 0x61e423818704e2 0x106409f848d10c9 0x7d42df427183a2)) (q (w 0x182c08f8922854b 0x182e01485a08893 0xa430a479f8b3e 0xa433c48278c26) (w 0x82c39f482b8cd6 0xa402388ae90cb 0x140c47f892290eb 0xd7c27b48798872))))))) (q (q (q (q (q (q (w 0xb4453488383d2 0xb620383bd027a 0x15da288c51105dd 0x7322bbc453100a) (w 0x44405d48d581ba 0x107e1bc841e8177 0x15f2362c3fb0d89 0x9dc040457d8632)) (q (w 0x9de23e84868103 0x23c2117c22f0609 0x24042a14287850e 0x121e3fb88ac860b) (w 0x21222a1c7110bd5 0xa43314849840a 0x1552456c6710cc7 0x239607a80f301b2))) (q (q (w 0xe3c428826f0f62 0x9bc25b88e491e3 0xd5c1a683590a7e 0x138c2aa8964896f) (w 0x12e47280530096 0x1b120eec1dd0391 0xef42fe8013048a 0x96423342458926)) (q (w 0xef424b83ef0286 0x9661fd85030f4e 0xfbe01480470cc9 0x107a2fec4cd0dd5) (w 0x19cc2fe81ab0746 0xe8420f45fd8052 0x17f601486730bfa 0x1b162fe830d0cc9)))) (q (q (q (w 0x11c3d3c3230d2d 0x17f433286c50ce6 0xfbc3d386648bfb 0x6aa362c6730052) (w 0x149c1bc82c30a2a 0xb0e1bc84cd076a 0x51c0d588b70fb5 0x1e2c37584890016)) (q (w 0x1c3c29387e71212 0x24c05486310e6e 0xecc1bc80db1002 0x199418c85a7099a) (w 0x19542fe858b061a 0x2e30186c5062a 0xe8c1d086eb0355 0x1b14266800b0586))) (q (q (w 0x6ae14f84288017 0xa6e14e829b0e85 0x17aa161c6a70bd5 0x7321dac5af11b6) (w 0xed2214c1c90f56 0xc5c33d43b58662 0x14742f543b5876a 0x926124819a8913)) (q (w 0x145604980bd0f45 0x1a1a1b8c37111d1 0xc4c33d8489064a 0x219414a83ae8913) (w 0xa418e867a852b 0x57228ec4890cda 0x216c09380e31016 0x7dc0e1818103ba))))) (q (q (q (q (w 0x173c2868523017a 0x191c2fc835b11ee 0x6d434f86910f96 0x92c0b384890cda) (w 0xbbc1c8853082bb 0xb4c1ad87a90062 0x30428a85cf0aca 0xfdc4538093017a)) (q (w 0x19b434f87d302ba 0x1ea40c140c18912 0x304311819d0c7a 0x122433681b50d3e) (w 0x147432e81cf0726 0x19ec18c86870bd6 0x306244866d0052 0xba416882d30a61))) (q (q (w 0x674441415d85de 0x21120c0c7a9071e 0x1a1c34e818109aa 0x19ec0da869f0632) (w 0x19b406086230052 0x30628e865d0912 0x22fc26f87ef12c9 0x13c0d241dd8eda)) (q (w 0x1fbc28d80f5009f 0x201421684dd09be 0x23740f480d9019e 0x12263b987d083ef) (w 0x237406c81dd03ed 0xf1441c84ee83bb 0x12240c181df10b6 0x1f7440288dd01b2)))) (q (q (q (w 0x15da0fbc3db03ba 0x12843e481eb1072 0x178a0fbc3db03ee 0x7dc244c8dd01aa) (w 0x45e1be811689ab 0xbbc3e1828f0c81 0x13be3ac828f8416 0x1552286c7f30bb9)) (q (w 0xaec02a80f30076 0x25dc3f8829904de 0x16410587711032 0x18ac069867500ab) (w 0x170228ac3bf05b2 0x1dbc04980a3031e 0x19bc0b385150cf6 0xefc16c862b01a6))) (q (q (w 0x146e2aa85488a2b 0x17fc1b184750ec1 0x9bc27c89188a3b 0x13e623c82d105a6) (w 0x4b41db894102e1 0x1d5c0e445238f5e 0x162e1fa85168a93 0x18aa2fec4770fc1)) (q (w 0x1cac31544ff89fe 0x9bc219805a8bff 0xf1427b456d8ada 0x129c19f84c48c07) (w 0xcfc0d182ba867f 0x60629081808d8b 0x8142fc871d0c05 0x67442e87e30a76)))))) (q (q (q (q (q (w 0x189c31483db0c66 0x8f2301c3bf0a5e 0x94c12b85390532 0x214a11ec0ed0aaa) (w 0xde414b80ad102a 0x14bc313834b011e 0x10bc38b8824811f 0x23c16284bf0c5e)) (q (w 0x2b61d2852f0946 0x6540cb83cb0969 0x7ac27b87c10866 0x13fa1e5c53d0ad6) (w 0x65c1f344338bda 0x14642b643e7832a 0xacc10385b28947 0x18a41ac8774840f))) (q (q (w 0x13fe3ee88f0896b 0x189c3198845040e 0x81e34e86390a5e 0x18c40c1815310b5) (w 0x189c0c0819d0c06 0x18cc31486390a5e 0x18cc0c082070002 0x18e429786270c52)) (q (w 0x60631684b50c1a 0x18b40c085ed0fb1 0x18e42f685fe8303 0x18e2103c62d0a5e) (w 0x134423244b58e56 0x112c3a4842f0836 0x81c31483590f92 0x1b7c0c0852f0c72)))) (q (q (q (w 0x20643cd42078c5a 0x101c20886310c5e 0x6040f584d108ca 0x1d2421784b10c52) (w 0x1f242f6844b0dbe 0x18ba29cc62d0d3a 0x10da14ac627052a 0x14e414a83bf10ba)) (q (w 0x18a431384e90d3a 0xa5631682070bda 0x10de04184eb0a61 0x7240ad81af0a61) (w 0xf441db8437039a 0x1b5410284110a76 0x1d8417482e70c5e 0x18e431481810c66))) (q (q (w 0xacc00d8640886f 0x18c2275c25104a6 0x52c11683df0f7e 0x57443284eb0c5e) (w 0x72426180390a62 0x11e423882d3038e 0x13a43148633086e 0x17b434e82070c4e)) (q (w 0xa5614a85390c5a 0x175431983931075 0x18b41ac835b0326 0x10de14a85ed0c52) (w 0x10dc2a986c70979 0x18e41a581810bde 0x17b4314829506b2 0x17e425b44378c5a))))) (q (q (q (q (w 0x18cc21b80010e2e 0x18a41ac86390c4e 0x17b43168207052a 0x40758004886f) (w 0x61ac86390872 0x18bc38b88170eb1 0x10dc20384110c62 0xd341ab86270002)) (q (w 0xa5431483590c72 0x17b43168181040e 0x18ac48384b48003 0x1b7c31b862d0002) (w 0x1d12002c7bd0003 0xfec1de856f0326 0x18bc22582a303d6 0x18cc02a87c90d56))) (q (q (w 0x125c0028599074a 0x18a4014862b0c62 0x156000860d0866 0x36414e86c50a21) (w 0x1f7422585230852 0x1abc261418180b2 0x5a40c082990d8a 0x1c5c3bb88f910fe)) (q (w 0x133404786f10c5e 0x18c424b80550c72 0xa431583a50c66 0x92c21986290002) (w 0x1834002859900b2 0x192c3c3813480ab 0x6b426e878509fa 0x7340ce847708f2)))) (q (q (q (w 0x1540a98389038e 0x183421986290c66 0x18ac43780050b32 0x421986290052) (w 0x4d606a88dc80ab 0xab4165842504ad 0x1c5c3ac842f08d2 0x60631380010c5e)) (q (w 0x1d24103c1eb0d41 0x1f24217844f089a 0x10442768465052b 0x1543198181077e) (w 0x142cc86290c62 0x7ac302858a8303 0x7ac352429d9002 0x18e43e4844f053a))) (q (q (w 0x18cc3138181099a 0x18c402a81670002 0x17b400285990c52 0x18e414a84668303) (w 0x60429782c70836 0x431985ed0c52 0x62a0c0c63100aa 0x37431c87c90d06)) (q (w 0x1b7c31b862b120e 0x1f240568638852b 0x17b40c086290896 0x16640008631052a) (w 0x8f41f440ad800a 0x60636184c301b2 0xb2c12b88730b05 0x604225846b055a)))))))))) (q (q (q (w 0x17b4314808f0b1a 0x21d448384cd0c4e 0x142cc80010a5e 0x154056840707b6) (w 0x15da000c6df0c6e 0x1f2435581eb0546 0xf6c31980010c72 0x1ea42e04001815a)) (q (w 0x12bc0f240058cde 0x23e378864880ab 0x118a056c9130d55 0x15c426f4181899a) (w 0x13dc28b82ef0512 0x14c40f587fb0d42 0xe7425080df01c6 0x13da0f2c6ab072e))) (q (w 0x11e40d68199121a 0x1f240f281c9039a 0x1aac1cb839d0942 0x247428383ac83cb) (w 0x1fb43fe869d0c7a 0x47b 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1474612),(2,8265105201110352314453),(3,25995041306914332415795206),(5,1139537164662710374),(7,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(19,1121497473627766917),(20,712789),(22,69823915646403678127333529),(33,5192913424614001442187910292619424),(35,139102516093015),(36,307041169819187842248950194204),(37,224855832731673),(38,1335320),(39,11215827584390176776197),(40,29139809804293),(42,986392784549593242),(45,68726725238869),(47,8560329682881566875783),(49,1040442027190591623),(50,7674750846159742443653),(56,1787975784061984793),(58,923325895078453384),(61,3910970974947418193924),(64,9445872514449094074537),(66,1153058409308160169),(69,9335079439123485098071),(71,9445872497403643732136),(72,63475284052849770200481939),(74,139103590686921),(86,14362320993),(89,32040297616812779717844998),(93,990878239953133701),(95,689132662241525788),(96,138550613057660),(97,454914145604149284),(102,6510313503),(104,1044962120431878238),(105,8412530502476195242009),(109,139103590686877),(112,463918595274252313),(115,83569393983512),(120,50583239294995),(124,1787975784867209222),(128,1008926177124515936),(130,3910948456947871956996),(132,22542538678277),(139,9335020892328060952733),(140,1842018980395655174),(141,981902380337037398),(142,108312969494662),(145,14295523453),(146,127558718431395),(152,88255311515560969450618884),(153,1315106069458231300),(154,7113793561),(159,9187550532977523703905),(160,9335097462319832539309),(162,810742502202318980),(163,1026915284316102788),(164,1026919682631049348),(167,127008962699471),(170,463893304023654407),(172,843823),(174,32039928803546089866297350),(178,1121514514916573208),(180,55531042119757),(181,1958013),(185,815249400431542409),(186,1153060607123431581),(187,828755251175686183),(192,9335124485567065891024),(193,4575269943729797316636),(195,2810228772413147684908057687065027721643262121),(196,22064593488579493915394057),(197,5839044633),(198,102266259734690),(199,76472970819332340091953300),(205,74357498236005667501834374),(207,12839492374438441771036),(213,8389255239),(226,9076843046387410395302),(237,139103590686933),(238,7113777177),(240,1108009767241474203),(241,262472306053458114634320543774),(242,563008233242435615),(246,3557154857),(251,1040389794548744217),(252,191),(253,9335174024613211054177),(254,887298196832829572),(255,896305396087570564),(256,950348591616016516),(257,124804368744580),(259,4612163451120884760622),(260,454917444944371785),(264,828761848916811924),(266,53332622827593),(267,14942313101453748117508),(268,7181475908),(274,1031444175731146949),(275,954875284611965060),(276,1026932878649892996),(277,1026937276696404100),(279,436896997912944662),(285,981897982156013608),(286,58280626602015),(287,1108012517094449353),(290,9187519006129992007815),(292,4990047236500344315688311944708230),(300,71939794170730649237487797),(301,454917444675936324),(302,454892702778163205),(303,1139527816062607517),(304,139104932913336),(305,127005673316377),(307,46732801286149),(308,9335174023512558469304),(310,136347495620693),(311,1837526928123871308),(312,616566079173741575627246641249),(313,923326993851793540),(315,9335183031808640229538),(316,932334193106534532),(318,1368086),(319,986377388634980484),(320,119860593524899),(323,307041169708493863709477290012),(326,53331481927688),(327,2211045120614873819911350741155844),(328,32039670404996274180997126),(333,8389271631),(338,116558702551124),(339,1153049063392125093),(340,9445872431976594169924),(341,4990064567963310287404148496597126),(347,9150233644883486949449),(348,12396648917279309365264),(349,32040076400018327283007504),(353,1134975281522974745),(354,139103590686940),(358,1153052362330087569),(359,9187523510829667704929),(363,15052948535398095282194),(364,3726625148993387438105),(367,9076816018191838306482),(376,65894242622850078675615876),(378,8560320698775009263765),(382,463924642991120452),(383,262470492295739762519723646982),(386,77380587615850631400227014),(415,761947),(417,441403896880578610),(419,51132458672198),(424,53332421566493),(431,53331481927709),(435,222108462784558),(436,8264952076524132671509),(440,69219083806223987876536468),(445,1139532216055480348),(449,9335115478367811109060),(452,463910896545333273),(454,1958010),(458,1139548711145636009),(461,1139547610426417353),(474,138555177050236),(477,418881500093194260),(480,9335065910730336477337),(481,3726688205987186515988),(482,901179),(485,37782843036622133328986188),(487,1008859098793811993),(497,98531513046213137300832328),(499,6912786479),(501,29138735923205),(502,89615902122005),(503,1139537157682937943),(505,1071984270166769830),(506,1824004580007124998),(507,1031423831812808851),(508,139104999973021),(526,139103590449315),(527,1139534415682314385),(529,7181492262),(531,56630687637529),(533,307041169819187842248950251548),(534,222108462727197),(538,200119438647372),(547,9297861642867715055701),(548,127008962273404),(553,201218077802574),(556,1076474122878681250),(557,4848067889464883355353859535077400),(558,1139547610292060360),(566,130298906443812),(579,217711691661358),(580,126450951569433),(584,5387052824447534465111),(589,56630687899679),(590,1153058409308528824),(593,309517050045296519994201817134),(594,83571273031704),(601,1139548706112372898),(608,98531217821736868141146180),(617,213856219611140),(618,477437642104176665),(619,216055242866692),(620,14942191478422131326982),(621,9999425558),(622,213862125617198),(623,222652312633348),(624,3318039),(625,224851335888900),(626,8449514110451293954184),(627,9335047910074916995096),(628,53332488609865),(631,2150190464163683096357859592552452),(633,3252503),(634,1139548710005153988),(635,3911115110478942519342),(636,262469283369942666991620046872),(637,3318043),(639,262472608284913017741724164121),(640,3252517),(641,129757876101316),(642,88255274414892394825711620),(644,56630687899673),(645,30829305680793252013326340),(646,117653515943961),(647,216061148872750),(649,14361501719),(650,64681257979041852273532953),(651,222108462825518),(652,224857241894958),(653,252565763055637102942576877574),(654,563005484463398985),(656,6510305309),(658,80273342496875),(659,140754468692125),(660,136347495702620),(661,68725986926609),(662,712723),(664,262470492295739760873408970758),(666,3252551),(667,527425932573040667241065750621),(670,1824016129241759820),(671,1783483732595425356),(672,14647120165776485146642),(673,16912449623),(674,224307217989731),(675,123314344747334449559617609),(676,5839044630),(677,3318097),(678,558506283218092108),(679,1044962113653235737),(680,3318109),(681,9335115471767049961634),(683,7896021699202881994838),(685,307041169708493863709275947036),(687,1026900988382969956),(688,900800198816596040),(689,954843394345042004),(690,1134987379439861884),(692,963850593599782998),(694,123315045764147144995487820),(695,499955638966108206),(697,1035908187637710950),(700,684627416702812184),(701,1008886589873487968),(702,1013394035576586309),(704,657604719426961424),(706,98530332314965985013850118),(714,7895967656007152246870),(717,486444289657053225),(725,463922444706086970),(729,360328106927792153),(730,1139532212699037724),(732,88255274419400942389723140),(733,1117012568181407864),(741,47831507476487),(747,80273342496798),(755,127005673848919),(760,5838880799),(762,2751668231),(764,53331616145476),(766,56629546868777),(768,828761848245551251),(770,4899151879),(771,7859141737249454235781),(773,117657945415704),(775,136347495112727),(776,1121514515990118440),(781,3726625148993387438100),(783,140754468757724),(784,125351506649129),(786,14831853662),(794,92364815532057),(797,222108462825513),(798,770107),(799,564567155623429272985993978004),(800,32039670540121858879045636),(801,436895897662758937),(802,46731190542344),(803,6789217026189180969028),(805,218254736023556),(812,1121523316177797284),(817,125358553464919),(820,16912310364),(827,123153691705431),(838,382846104058011673),(842,127005673390167),(846,794715),(848,37782842991582287959113774),(850,477413449425813520),(851,46732801204249),(852,828761848581169285),(853,1024094),(854,83568722616344),(856,3911133131474656133166),(857,770131),(858,8560226109437797523465),(859,56629546762262),(860,8389402655),(861,1134975282328625239),(862,3355828265),(863,68725986992205),(864,5838675988),(865,901142),(868,434198),(869,5838905375),(870,136347495620658),(871,64079746868077093224218708),(872,47834460635167),(873,2515281263158676100723159223992340),(875,76473745614135025456554168),(876,65976335400984),(877,8523404684932469547160),(878,3910970979895354736644),(880,140754468700379),(881,1139538264443338948),(882,60479448473622),(883,1153049063459520719),(884,454910295165779973),(885,140754468577437),(886,135802035544212),(887,3557064724),(888,140754468774108),(889,101167217746067),(890,117110337872019),(891,40134926082070),(892,110511187230806),(893,84120693293128),(894,69219120699707186151235732),(895,9297843613625530097688),(896,9445854497302006636713),(897,140754468700269),(898,15033172055),(899,29138736037907),(900,46733808001044),(901,14610298741269880971293),(902,5838782495),(904,712735),(905,136904701649080),(906,574468863618817452035002777672),(908,1157562003633438744),(909,53332153090118),(910,33551602663466231273193518),(911,770099),(912,770086),(913,56631359103017),(914,10201260055),(915,139104060407987),(916,50583642480708),(917,8389402711),(918,963853891530399768),(919,981897982156275784),(920,50583239688243),(921,900766659550552089),(922,434214),(923,1153060607593136290),(924,6510215199),(925,81919790981188),(926,53331616145439),(927,486444291267928132),(928,436895898602283028),(931,83571273113624),(932,8389492828),(933,1007654),(934,1368117),(935,9297717507337063047193),(936,68725987065941),(937,53332152991769),(938,29139004497928),(940,486445391383535689),(941,139104932700317),(942,116554742792272),(943,9445872497398073016356),(944,454914145604223049),(945,70126220933327874010955926),(946,633901768398830479986183807017),(947,70126147164337935236415580),(948,218254266122244),(949,454914145604149268),(951,40134926082068),(952,328801260268757017),(953,3556974597),(956,563017029805252677),(957,1121523316177813670),(958,1157562007659970644),(959,9445804950000732225604),(960,46732801245209),(961,901257829026790044274975604756),(962,217710416314414),(963,454917444138770437),(964,3726656680789191073817),(965,9445872497403442266260),(966,9194119188),(967,1139538264443338916),(968,382843355278901268),(969,382835108740366361),(970,454910296507842580),(971,3726625153942532038681),(972,2550390809),(973,499956189527375930),(974,1139547611433074872),(975,117661972496408),(976,3726656680789190877209),(978,382846104057880593),(980,53332622876701),(981,3910939449750026600452),(982,47834460635161),(984,1787969185918369801),(985,828761848245624985),(986,77380587336599407157723204),(987,140754468946149),(988,463918596079820822),(989,124806919266468),(991,1040457422433992870),(992,6913040431),(993,454910297112125460),(994,139104060407931),(995,32039670540110861414088708),(996,1024110),(998,68725987065885),(999,954843394345042007),(1000,3910948459696651026436),(1002,1153060608197492909),(1003,117654254485590),(1006,204819),(1007,53332421550148),(1009,6510305365),(1010,414377899526103077),(1012,136347495702623),(1013,9334710100518767632471),(1014,7382769695),(1016,3726625152843020312601),(1017,3355697177),(1018,68725986992208),(1019,8389484636),(1020,1153049061848850607),(1021,999471),(1022,770095),(1023,107),(1024,40133852299281),(1025,454903699236659205),(1026,47),(1027,558506283218116686),(1028,10201260056),(1029,56631627382820),(1030,6912786473),(1031,139102583545977),(1032,385046),(1033,140753327751290),(1036,68726255427661),(1037,46731995848709),(1038,1139536614974365892),(1039,262473817100029646078455365636),(1040,56631426293839),(1041,238718270792957957),(1042,59380540940356),(1043,117661972627496),(1044,55531578957860),(1045,136353804877944),(1046,558506283419517006),(1047,8486186874381906812952),(1048,558506282278404142),(1049,876638),(1050,463926293533237255),(1051,990910129817288852),(1052,8188076111),(1054,68725986992159),(1055,140754468774075),(1056,2751717401),(1057,6510313551),(1059,1108012515215138985),(1060,8560226109437931724809),(1061,963817604156563481),(1062,136347495702615),(1063,1824016129711661132),(1064,1783483733065326668),(1066,5838675976),(1067,109957673115720),(1068,6509813785),(1069,483366),(1070,53332018831433),(1071,8117490718327281189009),(1072,56631425908743),(1073,963826950877814809),(1075,963839046244286549),(1076,117654254436377),(1077,136347495219225),(1078,6912622639),(1080,262474420308403212801984839684),(1083,6789217026189180969033),(1084,9335092958719869878472),(1085,454914145603756037),(1086,47833655091225),(1087,454910296508121096),(1088,130298906689604),(1090,1044961022799421613),(1091,127558851764311),(1092,684600475513389080),(1093,981902380739707084),(1094,83722024154955344087973961),(1095,1153058410315161784),(1096,1121526065091354820),(1097,9150485846458861035540),(1098,1121527164602982497),(1099,454917444139032612),(1100,1153060608667295957),(1101,52232909922324),(1102,1677901829),(1103,382846103252607001),(1104,46731190542358),(1105,14227791902),(1106,77380587633854579246276632),(1107,1031423831812808852),(1108,6577340475),(1109,127558851682329),(1110,125358688600164),(1111,116554071703577),(1112,3557023769),(1113,6912647209),(1114,6510272537),(1116,14227791956),(1117,140754468774115),(1118,5838905369),(1119,222108462686237),(1120,139105000063069),(1121,55528894308372),(1122,32040260876468462656102420),(1123,981901280825409620),(1124,815235655193903188),(1125,1040432680737775752),(1126,887308094182588581),(1127,139104932896988),(1128,117106042126360),(1129,981897982155882520),(1130,5838782489),(1131,32039928803546090067664916),(1132,81918515552281),(1133,5838725145),(1134,7113744406),(1135,1013394038529835144),(1136,4361203391989789400602839052197981),(1137,136351858229289),(1138,224855832338440),(1139,1139533859148005463),(1140,8449599694789079015572),(1141,9187541525228378890453),(1142,1130524467044843668),(1143,68916667739741308687400985),(1144,2150175607070007441340204352479250),(1145,68916667681155480130322457),(1146,14831853648),(1147,15053020599040051159118),(1149,1139547611432681641),(1150,140754468577477),(1153,47833453633555),(1157,5838782483),(1158,563017029335531597),(1159,15717068780756244143063044),(1160,51682885287961),(1161,14362091615),(1163,262469283111638706514286723078),(1164,10256777042040268718098),(1166,6510329933),(1167,136903492550680),(1168,136894969708568),(1169,139103724937380),(1170,3910970977694787878916),(1171,8412679160296561352741),(1172,6912647215),(1173,454892702778335252),(1175,7449518127),(1179,8560329705974398263431),(1186,9076870068535266394247),(1188,56627600547865),(1189,4612235514211876683807),(1190,6912925737),(1198,262472003637495232341699772420),(1199,224857241853998),(1200,32040113307019472607289390),(1201,56631157776457),(1202,1677885459),(1205,55617265986633110162939977),(1206,959367887847833753),(1207,67077122302031),(1211,563005484866117705),(1214,3910970974946008809476)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2675448,get4 s2675448 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2675448 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x46a144c29f07c1 0x1de214ac36d06ee 0x1d2c261428b8516 0x145432f429d82a6) (w 0xfa6067887087c3 0xfca146c28d0e15 0x54c225869907f6 0x2444372822d0296)) (q (w 0x2212212c0dd0ea6 0x1bda214c3bd07f6 0xa343b7809f0c96 0xbd40e1409f80b2) (w 0x11c331428d8f76 0x10ce0d787aa85eb 0x10de33d80290cd9 0x118e1ac887b103d))) (q (q (w 0x119630983110c29 0x7c14280d912b9 0xebc07a82d305a2 0x1d0432187a901de) (w 0x231200fc35b0146 0xa433244679086 0x3042d744698ce6 0x12d648e855a895f)) (q (w 0x19ba25bc3ef0ce5 0xbd433844eb91ce 0x13b643c86f085eb 0x3a1d9c3b308d5) (w 0xed434342238446 0x1446014866e8a0f 0x1702291c379097d 0x193a297c5bf0052)))) (q (q (q (w 0x19c43cf865f05b2 0x34c00042d9904e 0x84422b82708a73 0x3342c94271818e) (w 0xdcc1bf88c68a77 0x155642b83aa86ff 0xfca2b5c5e70c9d 0x14e2121c4550486)) (q (w 0x314367457183e6 0x117c1e945778b7e 0x160e26484ec88bf 0x187c2c5c1610389) (w 0x16663c6817c8b1b 0xe2c3e682710b21 0x1684249879d095e 0xc8c2d184090622))) (q (q (w 0x4f422f42718b3e 0x16ba22fc3bd112a 0x9c42f345d58e56 0x9c62cf83110b42) (w 0x167c24c85e711a1 0x61a2f6c1d503a2 0x2fc108818508ae 0x12c42f6838b0f9a)) (q (w 0x1b64125892105f6 0x167c19886610932 0x102424981f30002 0x1b64125859f005a) (w 0xb624c81f30002 0x17b4016832b04e1 0xcac38c8084805b 0x19b2042c02d0bda))))) (q (q (q (q (w 0x17b4016808504c2 0x21633b866e805b 0xa43cf83310cdd 0x1cac05fc02d05c2) (w 0x2fc01683590fae 0x1e01c8006830b 0x6a436487350372 0x9c601485dc830f)) (q (w 0x7540c28261086d 0x2fa0c2c02d05c2 0x2fe0c285a101ce 0xc5c2d183590a75) (w 0xb601680bf063e 0xc7c01682610b5d 0x1cda073c0bf03a2 0x102424984c90b1a))) (q (q (w 0x1c0e34185809a 0xa42003c1a90392 0x61c36481b901c6 0x52c3b142918352) (w 0x17b636487350196 0x39c000874d0485 0x6122f7c409017e 0x7c42c8418589ce)) (q (w 0x39c00085ef030a 0x2fc18f802d0b5e 0x11ac1d88042805b 0x1444330404387fa) (w 0x168c18b860a817f 0x39e2d183230b3e 0x6160e484330399 0x10ce014808b0bb5)))) (q (q (q (w 0x216073831f0109 0xc7c0e986950cdd 0x141c24984030f3a 0x39c19880e7010a) (w 0x39e3238000810b 0x212273c7110bc1 0x247c2cf40ad815a 0xb4c36e45ef86b2)) (q (w 0x1d840f5802108f2 0x165c2d480c30ed6 0xbec18f85ef005a 0x1672010c085015a) (w 0x2b418f80210636 0x8605682fb1242 0x2252056c31f0159 0x128405685a5071a))) (q (q (w 0x16ba010c021010a 0x116a056c0210f6e 0x13405684ab095a 0x75c0a08085112a) (w 0x842d7802d093a 0x2242056c3bd07fa 0x16bc056844311fa 0xdbc25e40ad8042)) (q (w 0x132405641418956 0x2b601085a50b5e 0xdbe18f832b1159 0x2b40428455112a) (w 0xdbe1b780ac88b7 0x197a24ec31f0159 0x2b424e832b1172 0x224414988ce8bdf)))))) (q (q (q (q (q (w 0x8421b888b0886 0x17bc170836f08b6 0xccc0564443893a 0x89c21c889088b7) (w 0x924004832b086e 0x84016849308b6 0x110c13a827b015a 0xc7c1b783fd077a)) (q (w 0x186c32f4009815a 0xdf42e040ad8c9e 0x4ac0ce82908493 0x74c00080ad013a) (w 0x24490867504c2 0xc7c1958437104e 0x10ca056c02d0042 0xefc05682758e22))) (q (q (w 0xc7c19584370012 0x1cda056c02d0042 0xf1c1a583b7059e 0x82c042804d0e7e) (w 0x100c2ce80090b3e 0x8405685af0992 0x127c1c6813e84f7 0x9ec21784b9090a)) (q (w 0x16bc04284030992 0x247a042c021015a 0x241df80850116 0x2b401085af005a) (w 0x1e7a010c3270013 0x84016c3330636 0x3c17840098012 0x115411282448043)))) (q (q (q (w 0x2b60fa85c0810b 0x4fe33e80d30c31 0x1962122c3e10ce1 0x131a111c1430446) (w 0x1bdc067869d11e2 0x9ee2e985db0bca 0x133c1fe83b30085 0x133c276850702d6)) (q (w 0x10e00480eb066e 0x10e021832d017d 0xb3e0a587990bbd 0xff41de849307e2) (w 0x141c0b58009062e 0x10e021831b0b06 0x149c08082cf0485 0x185c44f85c30eb6))) (q (q (w 0x100c13084c903a2 0xc6c32886610002 0x2492167c009062e 0x6743ee85f51036) (w 0x1a0430b82f183d6 0xdbe2838009062e 0x16240b980931001 0x24dc02f817d091a)) (q (w 0x1bcc354857b02c6 0xdbc0e881f50b86 0x194400080090806 0x17e28383170636) (w 0x17a0b9c4090e01 0x17e18b8661059e 0x8b4225827d07e5 0x9f625087ad0986))))) (q (q (q (q (w 0x9f2167c05f0a21 0x9f600480dd0806 0x18541b7c1d10e25 0x2413e864f0a2a) (w 0x185213ec32d0002 0xa4327851502e6 0x124c13e85070996 0x5ce19680010012)) (q (w 0xb3c0b980290ce1 0x197a021c05f0086 0xcb4326805910aa 0x184a0b9c0090cc2) (w 0x10c330817306de 0x1942021c00100be 0x19bc30b832710fa 0x10c19180090622))) (q (q (w 0x15ec1c6894480bf 0x162c37a82110192 0xc8c20181d10942 0x32624980010086) (w 0x32424684db0379 0x374000805f03a2 0xc8c00483110cde 0x23ac378405f8086)) (q (w 0x13240e8808b0872 0x402f850704c2 0xc8c188866f064e 0x22d400440438086) (w 0x78402a405f8086 0x2140c682db0362 0x10a444a82ab08ae 0xc442fd88ef077a)))) (q (q (q (w 0x10c00080090926 0x1e6413d40558806 0x10c44a844b0012 0x4c3bd82830296) (w 0x6c416f814f048e 0x3ac02f8055066e 0x63412583a50012 0x225422b80010852)) (q (w 0x21624983bd0086 0xc240ff81e10121 0x88c042819b060e 0x124c0c681b105be) (w 0x421483bd0806 0x17c02a8337029e 0x92c1d2800901d6 0x216021889508ae))) (q (q (w 0x47c09282270cb1 0x1542018085001a 0xeaa042c24b00be 0xd6440c869d09fe) (w 0x186430e86230c26 0x10c000808501a6 0x92c02f80550012 0x12c42e826e810b)) (q (w 0x8ec30e869d052e 0x1d6c29380d308ca 0x15404285830992 0x17c12580430002) (w 0x1bcc10140558012 0x162c4658027007e 0x7442498161108e 0x9e02a84090002))))))) (q (q (q (q (q (q (w 0x214201fc1630b31 0x1d4407a80cf0f62 0x15dc292881901de 0x2dc01f855f0aca) (w 0x84404980c7018a 0x124c47d8103004e 0x1024004800103a2 0x10a013c04300aa)) (q (w 0x124c000870108be 0x154013803f8812 0x860098020804f 0x22013c1f9004d) (w 0x21f4004405590aa 0x14b43d88054810b 0xd7c30e853f0012 0x2142db822f06a2))) (q (q (w 0x10c004802701ba 0x7ec3e4867a80ab 0x15447788950896 0x400480eb066e) (w 0x1561258043074a 0x1f242e786450cd9 0x112c004802700b2 0x92c2c18043112a)) (q (w 0x15417d80d30622 0x21602180010012 0x160c22587c90c45 0x1e8409f4091912a) (w 0x92c1d280010122 0x16dc1ad82fb0012 0x2143098043004e 0x145a02ac0550622)))) (q (q (q (w 0xeac42782110326 0x173c2e4881903d6 0x2163b580930146 0x2462e281f50d21) (w 0x2440428359088d 0x246152877c810b 0x153c051c0ad0cf5 0x23ec04280910622)) (q (w 0x10c0048027007e 0x124c000870103a2 0x197a013c0550812 0x10c326831b0a9e) (w 0xfe01384030012 0xc9c188854f0c9d 0x100c0048043007e 0x34c308403f804e))) (q (q (w 0x10c000800911de 0x115c2594055804e 0x225422484290f6e 0x98426481d100aa) (w 0x10c00084b10052 0xc6c32e4055807e 0x5ac44a4085886e 0xfc1708055010a)) (q (w 0x15a2048c0270086 0x28c35486f300c6 0x404888ef03a2 0xc6c004804300aa) (w 0x2141ac805f0aaa 0xfc01382e100aa 0xc4432740278086 0xc6c32f403f864e))))) (q (q (q (q (w 0x1ccc021c03f0c9a 0x9c00481b504c6 0x22c42ee40558636 0x1541cd856a80bf) (w 0x9c0da800901d6 0x2160ca850a80c7 0x1b240e387dd01b2 0x6a41ed892b04ba)) (q (w 0x6d413186710152 0x2ca048c009004e 0x79c07a880502da 0x242051c1a9038e) (w 0x98c021805500c6 0x1560048027036a 0x240da826300bd 0x16340eb4063804e))) (q (q (w 0x100c13084c90e6e 0x6d400480eb0926 0x92c2c14091804e 0x2de031831100aa) (w 0x9a062c1e70165 0xdfc04840c98e6a 0xc442fb81f10b7e 0x3240a58243004e)) (q (w 0x9da048c0630806 0x110421f86db0502 0x12ec25f83050956 0x2a4075876b0696) (w 0xc4418b80550926 0x1324201809100c6 0x98401381b503ae 0x178202ac00901d6)))) (q (q (q (w 0x2405b80550d4e 0xfaa02ac0270122 0x1144263406380a6 0x19b416180088123) (w 0x2de188802700aa 0x9a064c64b0d91 0x2de05b80d383e6 0x2dc02a80d30cf5)) (q (w 0x2445e802680ab 0xcb4326400980aa 0x1560e88000804f 0x193418b80290c9d) (w 0x180205bc32d0646 0x205cc1d10172 0xe3c1d440d38a6e 0xf0c3c9413f8536))) (q (q (w 0x58e054847708ea 0x8f20b5c3e70859 0x14f40b5416d8726 0x31c000416b86be) (w 0x10e41128502818f 0x2f605e800082e7 0xeaa0d9c1b30001 0x11c33341d1869e)) (q (w 0xa445741d78d3e 0x4de09b800083c3 0x20e9c1d30001 0x6fc00041bb8376) (w 0x6f60de8000837f 0x20e0c1c10001 0x2d400041c38386 0x73e0e78000816b)))))) (q (q (q (q (q (w 0x209dc13b0001 0x4f400041b18362 0x50e0a18000827b 0x5120ecc1b503b1) (w 0x6d40a44145836a 0x7e637e80008293 0x20fdc7010001 0x1eec00042118f6a)) (q (w 0x8be3c580008447 0x211dc63f0001 0x2324000423d914e 0x91e30380008487) (w 0x2130c3f70001 0x5d4000426390ee 0x9de0da88cc82eb 0xda213dc96b0001))) (q (q (w 0xf04000427d836a 0xaae37680008503 0x2167c7b30001 0x97c00043058de6) (w 0x63e0c7800084bf 0x2183c1b50d29 0x2384000430989ca 0xda60da85e686a3)) (q (w 0x21b7c96d0001 0x304000425984b2 0x45e08b80008183 0x21bfc4af0001) (w 0xa34000438d8aae 0x23e0478000851b 0x20dac1b50ad5 0x2e4000439b8852)))) (q (q (q (w 0x2e6402842c8003 0xea6109870904b9 0xece33580090cc9 0x130c35582a303c5) (w 0x6ac12a43c18942 0x226c0f142558536 0x103427a87b68537 0xf8605288228787)) (q (w 0xf9e25c842f0eb1 0x176a1f5c0471145 0xa4339427184e2 0x7ac28c43f18766) (w 0xfde250894a87e7 0x19aa1fec8af0cbd 0x4d42ed44038662 0x8e42fe44098cce))) (q (q (w 0x8e60a985f5038e 0xd142a0855d073d 0x6fa1a2c47b098a 0x38c0e5439f8906) (w 0x103c1e841cb82a2 0x19ea10ec21d0876 0x9260f981f10492 0x105620a813d07b1)) (q (w 0x7cc2e085230cf5 0xcc433c442983e2 0xcac433865e885b 0x10ce33c842d0cde) (w 0xf9a221c32b0cbd 0x19cc47d847d0992 0x1be413486710012 0x19e40ea86fb05c2))))) (q (q (q (q (w 0x19e422184330cf6 0x9a6468826887cf 0x110e1f381a30c29 0x74c2648625011d) (w 0x161c08885c103e2 0xe4c1f386790886 0x10cc33d842d0cde 0x22cc339408f8bba)) (q (w 0xf9c30a86790012 0x49c1a580c28887 0x23c16780bd0476 0x19e41f3844303a6) (w 0xd6c073408f8ce2 0x10b4337808f0b82 0x3ac13486710416 0xccc327832b0cbe))) (q (q (w 0x19e422181d30cf6 0x2f40de408f8866 0x9a60b6866e8477 0xf9e33a85dd064a) (w 0x17407d81150669 0x68c0e485870196 0x50c0d381b30ad2 0x8f40e181bd0c2a)) (q (w 0x23c24c83e70496 0x237c03c82948197 0x68c2c384cd0de2 0x69c0bb81c680f3) (w 0xe3409e80610376 0x244c00241158196 0x161c02e80790cde 0x19ec08a86150346)))) (q (q (q (w 0x32c05e838d015a 0x9a2002c3e70cbe 0x15a202ec675012a 0x19407d807f0082) (w 0x2b405e8111060a 0xb24035805d0cf6 0x1432781a30b0e 0x9842ca83088083)) (q (w 0x174020861480bb 0x162ee80050c9e 0x73401d81af01d1 0x13cc0a9880d038e) (w 0x1e5a020c7850ade 0x31c1b8405d8c82 0x1e644485a080cb 0x5141c580c70b81))) (q (q (w 0xd84474802b075a 0x1fe18783af0696 0xd8403c86c10b81 0x23a404980c7075e) (w 0x7cc47a830f0652 0x10e41c14079855a 0x19ea04ac40f043e 0xeb41a580950d76)) (q (w 0xc3c03c82ad075e 0xb7416d802080f3 0x7d403285c28043 0xc3c27586870202) (w 0xb0415e802100f2 0x13ac34381f30642 0xaf40108079061e 0x177a032c3210582)))))))) (q (q (q (q (q (q (q (w 0x168c03cc681026a 0x188a04ac3210652 0xe2c21c872b084a 0xca421c80950baa) (w 0x120411f8020815b 0x19cc38a83bd00fe 0x254207824b077e 0x10e433d843d0876)) (q (w 0x214429a8239061e 0xd7435583a7071e 0x168433d86150e92 0xca412580ad0cea) (w 0x10e42178095061e 0x1fe06381f88043 0x1aac42887730191 0xd841ae85c100fe))) (q (q (w 0x168433d87490696 0x25418783290cea 0x860108439085e 0x1a6203fc0950e56) (w 0x24443a986e507be 0x1fc2d780dd0a9e 0xca421c80210716 0x16ba010c095081e)) (q (w 0x1fe1248047116a 0x22d4339892910e1 0x21c39681a9014a 0x12840f787f708f6) (w 0x24c474834b00fe 0xca420a81a90dde 0x122c2818095061e 0xf6409383d1076e)))) (q (q (q (w 0x1fe207821f0042 0x54c0b886b507c9 0x1752056c6150ce6 0x1fc0568047116a) (w 0x140c1ec83b7024e 0xca410f802107a2 0x254032830f081e 0x1960b685dc8043)) (q (w 0xf7c38d407f8cea 0xc3c4268678812b 0xc9c01083210d0a 0xc9431a8596815b) (w 0x138a063c30d0c2a 0x5b42e940c9806e 0x3ee1c281d08197 0x32a08ac1350ba5))) (q (q (w 0x31c065c6170c3a 0x45630e8114818f 0x184c01483190c29 0x136405c40c7818e) (w 0x5de05480068287 0x69e1cb839d04dd 0x143c237853307c5 0xf4a0ddc3c50986)) (q (w 0xacc3fa41d1823a 0x45608a859683df 0x4520fcc44f0f91 0x55c39a40c7818e) (w 0x1cd401c86c8822b 0xe1c1c883ca8073 0x31c065415783de 0xbbc14288d6818f))))) (q (q (q (q (w 0x7be39d81c08197 0x12f2057c0af0751 0x87e24f846f1102 0x21fa11cc7e50185) (w 0x12fa11ec2570532 0x96c02e423f899a 0x58c09782390432 0x3843cf405d8416)) (q (w 0xa432683b30806 0x8661d085ba82c7 0x17041bc83950975 0x154191865f1142) (w 0xc8c13880d50e22 0x354198879e81ab 0x4ec3f540d58646 0x90c0de81c30366))) (q (q (w 0x2ca09dc029039e 0x126c386881103d2 0x4ec01885db01ca 0x39c15482108063) (w 0x1c4413840e58416 0x197c33380308277 0x73c140852f01ca 0x59c456882b0f3e)) (q (w 0x11c2d6403181aa 0x35401883250b42 0x49c26d822e8063 0x1a3c0e484770792) (w 0x50a072c04701ba 0x17040a1c6050fba 0x5d421780e50cea 0xc406a83751132)))) (q (q (q (w 0x35401880eb0672 0x1c442f440318496 0xc6266803081ab 0xc8c19288bd0b59) (w 0x70e191867881cb 0x1772072c03101ca 0x22f4108c65f0d4e 0x39441583310f3e)) (q (w 0xbf402e40e58062 0xee4430820b0f02 0x12a4438405d8352 0xbf409787dd068a) (w 0xee433a83a51016 0x1740d487f310da 0x19d43ee87d080bb 0x2184436805d041e))) (q (q (w 0x197a02ec1a90772 0x19d4147820f864a 0x202c17e812f036e 0x1742d0857d104a) (w 0xc40d483b910c2 0x21fa02ec0e505ea 0x1cd40428035007a 0x2ca01ac0af013a)) (q (w 0xd4107403d8072 0x10a201ac5a102ce 0x11d41e3842f099a 0xd4192865f0f86) (w 0xbd401885a10afa 0x6a4286805d01ca 0x17c413840358062 0x6a40728035008e)))))) (q (q (q (q (q (w 0x22c0e140318062 0x2407083f0806b 0xd4415879f048a 0xd601880c70496) (w 0xd4216808b02c5 0xd601880c70496 0x63a02ec24b04e9 0xc402e4085817a)) (q (w 0x79c414883080bb 0x249c11c859b0d7a 0x39610580c70352 0x5bc3e3803b10fd) (w 0x22fc061876109be 0x2ac04d81e9020e 0xc406382f50cea 0x5bc11e409b806a))) (q (q (w 0xb4444b83c7105a 0x26c3e182ef08ea 0x82c07280850b82 0xbd4258805d0cbe) (w 0xc9401a8031018e 0x31c42585a080bb 0x1e7a042c03100ba 0x174042808b10fa)) (q (w 0xc61258031018e 0x22a02ec0470275 0xc2a034c06900d6 0x144082406b81ee) (w 0x94400d80c880a3 0xdc487408584ae 0x6e12b82510036 0xde06780d909a5)))) (q (q (q (w 0x233c1a580cd04e1 0xf4c24284b88137 0x32621c840d0992 0xcb432740e591e6) (w 0x126406480f7806a 0x105c01a864e825f 0x3da09dc499081a 0x20fc22c40f78932)) (q (w 0x4bc15f82a70302 0x17ec07b88cf052a 0x3de004813b0992 0x1704097c37d0ebd) (w 0xb6449380590eaa 0x19c429c864f0772 0x24339840d082e 0x59c07b866f0992))) (q (q (w 0x4ee24c808f0b42 0x23c2d0812f0489 0xee41df84c90932 0x4be09580090ce6) (w 0x23c2d080a90085 0x1fe408d41638932 0x17ec25d87370956 0xa5c462416f8dd6)) (q (w 0x5bc1a583730236 0x58c32786eb0cea 0x4bc264813b0086 0x23c2d081f10b82) (w 0xa9c13b40438932 0x132400480c90786 0x4bc0218670825f 0x142021c1670276))))) (q (q (q (q (w 0x3942d0405182aa 0x3dc3378499011e 0x26a072c04302ce 0x23c2d08539015a) (w 0x10c07b866f0932 0x10c1c4864e8087 0x2433980e5024e 0x10e24c808f0b42)) (q (w 0x1c2a04dc0930379 0x3bc1af80530c96 0x170401f809b01ea 0x1540fd81750906) (w 0x3dc33784c90cea 0x168402180c70832 0x23b201fc499011e 0xa9c0a4802b005e))) (q (q (w 0x2412486f10976 0x10c06384190992 0xe7c0fd402b807e 0x1324179824900aa) (w 0xac02180c70832 0x5e40af8568807f 0x439b8483048e 0x13242fd805503f6)) (q (w 0x192c38340018832 0x64c1b3878509be 0x181403181e70e6e 0xfc00083270c9e) (w 0x13242fd86750056 0x23c2d08043018e 0x1fe419b40018932 0x10fc220811b031a)))) (q (q (q (w 0x12ec25f84ab095a 0x132424c808f0bf6 0x10c063841901ee 0x4108402b8002) (w 0xfe24c808f0b42 0x136c06c838f103d 0xaac04983ab10f6 0x19d401f805503f6)) (q (w 0x10c06384190992 0x23c2d080010cbe 0xd2c07b866f0932 0x87408d402b8056) (w 0x117424284ab0102 0x132401586710f6e 0x60008043018e 0xae1ce80770219))) (q (q (w 0x1bc401883210c9d 0x204a01fc4cd06ea 0x1edc14a849f057e 0x10e2668439058a) (w 0xcbc02180310c9d 0x9bc3fd83f280c7 0x206250852b01f6 0x128a04dc17f018d)) (q (w 0x4f406340e5921a 0x2d40d981be81ef 0x20f409f84f8816b 0x1984010865081f7) (w 0x18603080c68043 0x82c30d82e30471 0x6744af410d8eca 0x4be151856e8237))))))) (q (q (q (q (q (q (w 0x11cc38f813b8986 0x10c41458824827b 0xe841d188d2827f 0x52620f84cd0dd6) (w 0x556163840f0301 0x572038c0710f09 0x176a003c0070072 0x57e333815d82da)) (q (w 0x19820b1c16d0bb1 0x1044371415d82ba 0x15ec459853882df 0x31c2b982fb062a) (w 0x9040cd41758af2 0x80c0ba8405092e 0x103c0e8881c82eb 0x5d610181750872))) (q (q (w 0xc540fe8123044d 0x1e3c2b281fd024a 0xaea092c11d0406 0xfb440082eb05a2) (w 0xa0c2d982530532 0x1641868563044e 0x49420880c7009a 0xe940fe82050a4a)) (q (w 0x8aa092c3150ac2 0x49618a8125061a 0x15920bfc0470069 0x15840bf81238246) (w 0x4942b4821b0442 0xc84114417f83fa 0x1e3c091417f82fe 0x7f408e8203081a)))) (q (q (q (w 0x1fac091411d82fe 0x474304412383fa 0x7f409285690246 0x47609285690f9e) (w 0x159c1c2863d09b9 0x1822091c4350a9a 0xa42b44125864e 0x6063c6817a82ff)) (q (w 0x7f4292816d0ba1 0x20da08ec11d0af6 0x1643aa85b511b2 0xc342bd853905c2) (w 0x47420e804d05f6 0x63c0ba85f2831f 0x63e063804d01d6 0x15a440781250115))) (q (q (w 0x22e0c7811d083a 0xfb42b0876f0099 0xa42b48175009a 0x1594063808b0ac6) (w 0x17da045c04d01d6 0x106c0c083ed061e 0x204a092c121023e 0xf1c1658175885e)) (q (w 0x200423884750b02 0x158c1f6820b0f86 0x4942b0830d099a 0x60608e841d0abe) (w 0xeb41c2816b0ab5 0xf1c127824d075e 0x208410484ef0246 0x101c2b983b90f82))))) (q (q (q (q (w 0xcc022805302f6 0x48408f80ef01ea 0x14942b081810af6 0x10742af808b024a) (w 0x14e0268565023a 0x17dc41b81dd0b69 0x1494029809307da 0x14e2b2804d023a)) (q (w 0x22d42bd8035016d 0x14c2b4880f0c12 0x159408e841d009a 0x11c19585ba806b) (w 0x9fc13c83130ad2 0x14e2b2803504e6 0x15e419188b50af5 0x9fc02385bb00a6))) (q (q (w 0x159401a827304f2 0x15e429281dc8117 0x47408b801900a6 0x6604585690aca) (w 0x1dbc2b9809700a1 0xf5c0638503024e 0x80c292816f0872 0xdec17c4051823a)) (q (w 0xeb205bc0930142 0xd9c412884f049e 0x1f0441082090246 0x3bc01980a30772) (w 0x1494028855f01ea 0x22c2b4830d0af6 0x14c2bc8019016e 0x159401a820104f2)))) (q (q (q (w 0xc3c3974019823a 0x9e404585690032 0x6601a827304fe 0xcf2019c41b018d) (w 0x5b42eb405181d6 0x75a029c57b0a4a 0x5401a408b8052 0xb6193802c806b)) (q (w 0x8fa051c4b707e1 0x4741a840b786f2 0x47e210871c822f 0x31a090c3b91069) (w 0x1064063412383aa 0x4de09b80c6824b 0x31a0b5c413018d 0x1004063416f8822))) (q (q (w 0x63e20380c68303 0x31a0cdc40b018d 0x1bc063406d80da 0x19e03380c680df) (w 0x31a0b0c161018d 0x73c06341398272 0x15602a80c68367 0x31a0bcc179018d)) (q (w 0x5ec063417d82fa 0x51e0b38146818f 0x222a0a2c1670289 0x9e413f81678632) (w 0x14c00c803504e6 0x149409a85d68033 0x6600c80358af2 0x71c06f81ad12f9)))))) (q (q (q (q (q (w 0x1e642bc4053839a 0x55c3a8417b8bae 0x5ec18c810106b2 0x9cc29285d702a6) (w 0x15cc00c827904fe 0x5bc1fd85630ac2 0xc4c0bd4157881e 0xfec2b9815702a6)) (q (w 0x3dc1ea415782de 0x45c06685d682f7 0x7942b141178032 0x149408b857b061a) (w 0x51208bc5d70032 0x45c1e883d50322 0x45e0ab811d0406 0x15ec45883190af1))) (q (q (w 0x55c0bd85d70d72 0x45c00c8203023a 0x158c41e8100822f 0x45c2b080ad062a) (w 0x9fc13980190bae 0xbfc231411784f2 0xad407980d90fc6 0xc3c2c085630562)) (q (w 0xab4132804500da 0x45c2af8525075e 0x9fc18a81010032 0xc742bc827304f2) (w 0x4740ff85610066 0xd6418785628067 0x158418a81010066 0x9e413f82730032)))) (q (q (q (w 0x1b6075804c8067 0x15a2080c1f30031 0x40406983130922 0x34e00c8201023a) (w 0x1b406983250af5 0x34e0b7817a80db 0x158c44582630065 0x9e413f827300da)) (q (w 0x157c0d980eb009a 0xce08e820301a6 0xcc1ac81670af5 0x9cc00c806d0ac6) (w 0x3ac026827904fe 0x1f3c18c85688067 0x223400d411d80da 0x4b404381f50162))) (q (q (w 0x30c4bb876b0ec2 0x6e40c83590416 0x15ec00d831d0ac1 0x14943e78569023a) (w 0x3ac00c806d0ac6 0x45c0bf40198066 0x3ac02680190abe 0x66080806d0ac6)) (q (w 0xd2019c7fb0d49 0x66409e40198032 0xd60e481cd035a 0x4843e08769090d) (w 0x128401a84c2809b 0x1b617d805c806b 0xebc1d6838f11ed 0x2c639c85e8810f))))) (q (q (q (q (w 0x166c1ab854d055e 0x1a1406181f30fbe 0x4ca080c12b0416 0x137407484fd0006) (w 0x6e41b381e709c2 0x71c0bb81c902b6 0xe8c10c40e98352 0x476136866a822f)) (q (w 0x4862d780470b3d 0xbec1b480470145 0x4f6023864c8267 0x1f42059c1990165) (w 0x8cc368415781be 0x1984004867f0ca2 0x59e19985df0656 0x6e434381270191))) (q (q (w 0x1a1a064c1a903e6 0x1a1417d84eb0cee 0x8c377416782ce 0xa7c1804023804a) (w 0x216c31d40258606 0x496092879c82f7 0x71209bc1370135 0x620bfc18f02c2)) (q (w 0x3e0078013002e 0x1dfa009c37706da 0x63c22b817f076e 0x64645d878e802f) (w 0x5120dcc16f01ee 0x9620a2c7d5005e 0x3dc1ec41bd8872 0x7412b41bf82de)))) (q (q (q (w 0x111409c83d28387 0x73e0b3866e8273 0x21604e82e50109 0x620e8c3410685) (w 0xb3a033c09b00ce 0x171a0eac0f70366 0x17aa0ebc6990016 0x6cc00241e5826a)) (q (w 0x7f6021803083f7 0x5400680110031 0x463498488801b 0x8dc071815b0d6d) (w 0x6636585da802b 0xf4c102848d03dd 0x7be217815b87b2 0x1cd40ca80390189))) (q (q (w 0x6560e785a2818b 0x23920ffc1350bc1 0xad4158826f00fa 0x63c0b0817c80fb) (w 0x5f60ff85a482c3 0x16ba0ffc09d01e1 0x7c40eb420183ca 0x44442f41d783e6)) (q (w 0x5340ab86c88407 0x55e0d481cb0e6a 0x11ea104c1b105bd 0x14120d7c1af05a6) (w 0x42401b80ed09fa 0x3b63ac859c806f 0xebc15c82af0ad9 0x145c28c854b0d7e))))))))) (q (q (q (q (q (q (q (q (w 0xae2107c35903d6 0xfd44b2401b8036 0x15c400d421189be 0x83c2a583bf1032) (w 0x68c0ce81eb0c76 0xd6425886690052 0x83e18a859c8037 0x3ba10cc1350bb1)) (q (w 0x3be0d4886d07d2 0x168a02bc0570311 0x79c07741898626 0x5bc06340ef8ee6) (w 0xa5c00740c781ee 0x17d406781048437 0x6a41f086f7019f 0x80634f8200820b))) (q (q (w 0x3fa10cc6570431 0x5644af40898112 0x16e4239803281ff 0xd9c106820b0342) (w 0x21407f84c103ce 0xebc42e87e304de 0x214442785010a6a 0x1ffc1c7885d05f6)) (q (w 0xe4c17d8006810b 0x1ffc04283a7071e 0xabc3fe86b0810b 0x3fe42e87e3075a) (w 0xca042c0851066 0x16e2040c1eb0102 0x57a10ec7690106 0xe9424c8051010a)))) (q (q (q (w 0x14432b816280a3 0x21649784c680a3 0x13c4177802309ad 0x6a401c891902ee) (w 0x4e42a9416383fe 0xe3c08d88f68273 0x1443ff80ff0237 0x5b4274800681ff)) (q (w 0x3fc17d868d0ffe 0x85c175400780a2 0x5dc35983671186 0x7b413381570236) (w 0x3fe32b82fb06ae 0x46e0f680390fa1 0x99c32b80ff03fe 0x46a003c051000e))) (q (q (w 0x22408740ff8ffe 0x1bac10d84f68113 0x12ec25587ff021f 0x132439b819303ce) (w 0x1b84087411b801a 0x3439b819303ce 0x55e1c78090821f 0xd5c08d86a70bd1)) (q (w 0x21a0ffc34b069a 0x79c4af84f7055e 0x10e41de8138810f 0x17a209cc00d031e) (w 0x97408a876901be 0x85e0d481c90352 0x1a5c10b81390d1d 0x64c0ab853f1252))))) (q (q (q (q (w 0xd5c08d869b010e 0x462043c34b069a 0xa440ab88f7022a 0xbec043809d036e) (w 0xd341ab811b0d36 0x16b437d81ff0696 0xd5c08d82fb03fe 0x131a043c34b069a)) (q (w 0x17a204ec38f089a 0x2c208ac1a90fe6 0x2444af40b18566 0x156c1b5838f0ab2) (w 0xadc32d40918d36 0x46e0cb856e8233 0x196c34e80b10121 0xc3c04381030962))) (q (q (w 0x1d72048c0870cd6 0x199c04e869d050e 0x40c25883110766 0x1732043c091010e) (w 0x2c6043809183e2 0xd6c2c886a70b61 0x55c0f885be82af 0x2c424a81250246)) (q (w 0x21e0588311010e 0x2c633582fb11a1 0x21c3518359022a 0xc4445885da822b) (w 0x45417d892106b2 0xb0c336412386b2 0xc7c2d741258622 0x1e6c3f64125824a)))) (q (q (q (w 0x48c092415783ce 0x156a043c087022a 0xacc1d641158e7a 0x9ac08d87ec8247) (w 0xe4c0f38123022a 0x196c170869b03e6 0x12d208ac5e9061e 0x17a41c9809d0d3a)) (q (w 0x45417081f30d36 0xc3c0508892822b 0x224a050c087022a 0x212407a41158152) (w 0xb2405486b305d6 0x101412081a30b1e 0x19ac3f48697022a 0x17a208ac0870142))) (q (q (w 0x4541a6835702ae 0x2c4050c0a10cd6 0x196c1d281008163 0x80c0d1858e8203) (w 0x10e4281802f044e 0x1a8c080868f1246 0xd2c18e809305c2 0x2842d681f3010e)) (q (w 0xbe058835b0b9a 0x140c09382050f21 0x186c34789230872 0x7cc35180870cb6) (w 0x16b418e802f0162 0x21a017c6970142 0xbe01780879166 0xd341ad810f0b8d)))))) (q (q (q (q (q (w 0xd2c34984c906ae 0x1a6418883b30012 0x21c017800903e6 0xc4418b8660805f) (w 0x24e005867e810f 0x168a043c02f010d 0xbc18b83cf063e 0x7cc3514087810e)) (q (w 0x1a14186866a8143 0x1d2058c02f010e 0x107c08981170f1a 0x16b405487a50b1e) (w 0x1a1418a865b00eb 0x28404380b1005e 0xbc3428319010e 0xbe0438091010e))) (q (q (w 0x14a2043c6ff0b3d 0x632058c685005e 0x3439b4101801a 0xc3403a866a801b) (w 0x196c04880a10162 0x1da203ac0b1062a 0x2c2048c0e301be 0x9ba03ac0750632)) (q (w 0x1daa050c04b0d3a 0x1a62058c66104fa 0x38e00481f308ba 0x1a7404e804b0a8d) (w 0x7cc336869f075e 0x12e18880e308ba 0x7cc071c45d0cb9 0x322025c3110096)))) (q (q (q (w 0x12c330827d062e 0x168a025c3170622 0x12e18b804b0a76 0x1992064c0a90bb5) (w 0x176a087c6890f12 0xacc0504113819a 0x43c04e8113075e 0x199c3c4868a821f)) (q (w 0x119a087c009021e 0x195c329864d0152 0x43e0258311021e 0xc5c33e80b10ca1) (w 0x12e08783110096 0x1d4025853b02c9 0xc7c03a831b005e 0x1b3433c402f80ea))) (q (q (w 0x1682025c1a9005e 0x433d4075811e 0x2c606b85e28003 0x17e45e802f00bd) (w 0x35e19183270ca1 0xa406b8027017d 0x2c605886f6804f 0x2433283270ca9)) (q (w 0x223c23f86d6817f 0x24391866481af 0x17c3568074821f 0x64025832b005e) (w 0x66017805f00ea 0x12e2ce80ad0b49 0x1d2089c3310b3d 0x64017805f0052))))) (q (q (q (q (w 0xbe39287b88033 0x17e2d4816d0b25 0x1b2203ac4b70d31 0xa409040cf819e) (w 0x22c426a85de822b 0x1984028865e822f 0x7f433d41238032 0x5e2092c117061a)) (q (w 0x63c0d481c70296 0x76406486ef024e 0x1264458812503ae 0x22f43ff81170032) (w 0x45e34981050193 0x1dc40a5822d0f7d 0x140c093820502e2 0x49602c84391246))) (q (q (w 0x49406486210209 0x41208bc1170192 0x45e06481170cea 0x55e0d483e1019d) (w 0x45c064869f0209 0x414099874e820b 0x3260f980190192 0x3ba082c16f0321)) (q (w 0x1f42077c0c90ffe 0x56404b80a50c0a 0x25e06480ef0ffe 0x2960d4886d07d1) (w 0x148442782150a79 0x16a406240c986be 0x25c02f40ef812e 0x11840bc41178b46)))) (q (q (q (w 0x11ec24f88a5097a 0x87437783b9024e 0x24640018083011a 0x143c3c284f10a02) (w 0x76436481a910da 0x1cd40a580390932 0x16441be85a902da 0x25c00c80ef03e2)) (q (w 0x168418685a303ce 0x1c0c3ac4003812e 0x13341bc80db0b4a 0x1440f885a30b22) (w 0x168412580030b3e 0x16bc00c80ef012e 0x482001c1f3012e 0x20e04b802903e6))) (q (q (w 0x5ca001c0190006 0x4c0a2408d829e 0x53c49184390a06 0xc342cf40ef899a) (w 0x133407785a5021a 0x16bc08b8003012e 0x25c2d381f3012e 0x25c2d080031166)) (q (w 0x171a001c0190106 0x1cd2041c6990126 0x1ffc062403d807a 0x52c1c080d08127) (w 0x199204bc7350bda 0x33a054c0a9061e 0x195405486ef0252 0x195c0ab40a98d26))))))) (q (q (q (q (q (q (w 0x1882067c0030126 0x90404b815707fe 0x33c00180930152 0x17740ce80708153) (w 0x19bc190865f03ce 0xc0da809300fe 0x2a403a83690cea 0x79c05240718032)) (q (w 0x1c43b987ff0d92 0x1d60b6827080e3 0xa22045c08b0ce9 0x130c0dd84c708de) (w 0x36c32940938ffe 0x4f432740a58b7a 0x1c60f980708153 0xe0388003041d))) (q (q (w 0xc2d185a902d9 0x1c42d0859300e2 0x66c12080968007 0xa42528120819f) (w 0xc03886ac81a3 0x73c031867a8007 0x3be18c800280e3 0x43600181f300e1)) (q (w 0x69c04240ef81de 0x177c06f850b09c6 0x82c12880af02d2 0x90418986510246) (w 0x1b2404b8039045a 0x19fc0c786810e6a 0x434077867d0006 0x71443c8138810b)))) (q (q (q (w 0x1cd4343814b0626 0xc741de818103e6 0xc0e7867f092e 0x150a042c0ef010a) (w 0x25e00c804703e6 0x11a2077c3070109 0x3bc0018167064a 0x244a077c08505f6)) (q (w 0xf40cc84c70626 0xc0e387ff03ce 0xf60d483db01de 0x312086c18f110d) (w 0x641ed81f30116 0x3140678050818b 0x641ed80ef007a 0x1c404b807e807b))) (q (q (w 0x25e04b800303e6 0x7cc00c806d086d 0x1acc04a40c5812e 0x2561c58721098e) (w 0x25c062867500e9 0x31400181f300e2 0x1d4189800280eb 0x3163ff816c812f)) (q (w 0x11342ed896102c5 0xc07581590126 0xbec3ff80510496 0x3142f1801900ea) (w 0xa01ec03d012e 0x130a028c075063a 0xbac129847107be 0x6dc26f8023003a))))) (q (q (q (q (w 0x1974148801d86ce 0x1ffc00180eb0cda 0xbec04281590e6a 0x1d436480df0072) (w 0xc18c86608047 0x194405780a48127 0x7c41b3801d09be 0x3ac14880390e6a)) (q (w 0x1ffc36480df0006 0x1d417d808502b2 0x25c02880230126 0x1b4a00ec075007a) (w 0x6bc2538163033e 0xd9c26f855105a6 0x5dc07483b90dd2 0x56401c801d0126))) (q (q (w 0xc07581a903e2 0x1ffc01e8085012e 0x760f9807505f6 0x8e1b183530781) (w 0xbac0cf81d10091 0x230c16980f10a8a 0x156413380f901fe 0xc4c4af87850cc2)) (q (w 0x7cc0f8815103ce 0x6a439a81ed1166 0xe600e80030d02 0xc4c18e800702bd) (w 0xc6400c80030072 0xc940e740078006 0xc0b681ce8073 0xf600c80070116)))) (q (q (q (w 0x61c05181271245 0x7400180eb1166 0x1c21b80070cbe 0xbd409581868093) (w 0xc075865f0092 0x1c21b8019003a 0xa8438d4019812e 0x18f426386b30ade)) (q (w 0xf400c838b1166 0xc0e7801d03da 0xa00cc1f3000e 0x28c183800700e2) (w 0xe9400e84371166 0x7cc00380970032 0x71c0d680408007 0xa742268153089e))) (q (q (w 0x1c40458064800f 0xc18980c1008e 0x23c195884c8033 0x6618980190072) (w 0x40400ec0030411 0x53c0bf80d3044a 0xc24b83bd0736 0xf600c82008073)) (q (w 0xc25e82f70381 0x5bc3c78485091a 0xc07b8439037e 0x12a028c03d0093) (w 0x232025c019077e 0x16f203ac4390282 0x12640ee88e304be 0x12c05680030cae)))))) (q (q (q (q (q (w 0x12e028803d0032 0x17a042c16d000d 0xc342d1408b8032 0x22e00c808b011b) (w 0x97c01b81530b8d 0x238c3b786f7013e 0xefc00184990ffe 0x22c01e8019024a)) (q (w 0x170a047c0510096 0x12640a188e304be 0x1ffc00c830d0006 0x144025808b011e) (w 0x144c37b404b807a 0x14417080ad0152 0xf4023804b0b42 0xc44351404b8032))) (q (q (w 0x126024808b8096 0x23e17d804b11a1 0x1a5c047815310d5 0x124025808b00ea) (w 0xe9419d40498622 0x1d60248019015a 0x1a8c03a81db0d09 0x132406b404b8096)) (q (w 0x1d6001816b00aa 0x169c19187230329 0x6400080750012 0x66024803d0096) (w 0x2c201ec8b50ca1 0x24056803d01c2 0x400c80510646 0x17a00cc04b0092)))) (q (q (q (w 0x7ec2d0403d8626 0xc4c04640498006 0x12e024803d0092 0x12c028c72b0031) (w 0x654192880880eb 0x12e02582fb00ea 0x1d6217822307a5 0x19ba045c31300fd)) (q (w 0x22e0458313064a 0x2534047c1eb0235 0xc940b340938f92 0x232028c08b00a2) (w 0x22e2d080190e8e 0x6435583990125 0x12e02580510116 0x1ffc00c84a10101))) (q (q (w 0x14600c84a112de 0x14602880790095 0x12c01c869309a9 0xe433f408b80a2) (w 0x19ba01cc0510116 0x14401c867509aa 0x20e404040398096 0x22ac33f40518942)) (q (w 0x1cac0b780210a12 0xe4025801905c2 0x4d418685dc8043 0x8602580210ffe) (w 0x2ca01cc0ad0431 0x73421081ad046a 0x142426181c90a92 0x6401c80dd0942))))) (q (q (q (q (w 0x12a010c04b0042 0x21aa01cc0210c1e 0x86010804b0296 0x2060018045018d) (w 0x84040803901e5 0x6ac48b40218096 0x1954406819d03d6 0x9542b740398cae)) (q (w 0x54c0a687c903d6 0x1643b780f3006e 0xe600185f50072 0x6740f5813b0d55) (w 0x22e1ed80818942 0x641df80ad0072 0x161201cc04b0042 0xb544858903004a))) (q (q (w 0x9606e85350ed2 0x943c280ad0cad 0x7ac44e85cb00b2 0x6406e80f31022) (w 0x66010804b0072 0xd741a781eb0b55 0x62010c393019a 0xc4400c4025923e)) (q (w 0x1540b5828c8073 0x236001801901ee 0x2401c867310c6 0x12a012c0250032) (w 0xe6012808d084e 0xb8401c86f7017d 0x12c06e808d0032 0x23040ad4019804a)))) (q (q (q (w 0x963c784850006 0x7bc3a440398872 0xe41bf80870097 0x3dc00c81b30b3e) (w 0x1e3a046c00302de 0xc0b780f70446 0x186030809a8127 0x19c001816f01ee)) (q (w 0xc0b780f7016a 0x21c03a8748812f 0x5bc07b8019012e 0xc046809306fe) (w 0x12e001804a80eb 0x6c33380850cc9 0x22c001801906fe 0x6e03a800306fe))) (q (q (w 0x6f422587c50985 0x1ffc042408b90f2 0x1ffc0b685e3010b 0xc00c84390116) (w 0x10e400c808a811b 0xc74046408b8006 0x17c03f80750036 0x253444383ee8037)) (q (w 0x10dc39183ef07f6 0x1d417d80190e56 0x1cac08a405f8036 0x6402f811c80eb) (w 0x64204401b8036 0xebc47288f680bf 0x11ac06382ad008a 0x216c41c844b0296)))))))) (q (q (q (q (q (q (w 0x13440c181df078a 0xe4402801f00a2 0x5bc07b83a50ffe 0xe600d800300be) (w 0x64022c8590bb5 0x20e4229405f8036 0x5ec0ef83c502a6 0x8442ba87ff0c76)) (q (w 0xe402f85f51036 0x13c472401b8036 0x213c47b87690a3e 0x77c31e883910a2) (w 0xc1ac83570306 0xfd428f81a48073 0xebc1c780cb00fa 0x201406c80390756))) (q (q (w 0x1f8c46e87dd003e 0x88c3b3401f8ffe 0x217405040398006 0xdfc00c845c809f) (w 0xb6001801b005a 0xe2c0ea87cd0b7d 0xc7c0028019021e 0xb4014800303a6)) (q (w 0x6c0e9831f000a 0x21c29d40058006 0xb400c80050962 0xc6c45a8000800b) (w 0x19b2016c0050036 0x38a02fc01908ba 0x274027407d8032 0x2422e86990d3e)))) (q (q (q (w 0xb402f807d0032 0xbc2016c01b000a 0x176a027c3590fee 0x12641d980190042) (w 0x128401c40218032 0xd6420680f700aa 0x8402780030042 0x1600d8005005a)) (q (w 0x197a000c0290001 0x167c0ea894d0632 0xdfa00dc0030032 0x167c0d98093054a) (w 0x6400286610036 0xc640fe40218006 0xdfc0aa864d00da 0x8414e844b03ea))) (q (q (w 0x14330801b0b7e 0x6e00180190b3e 0x18a010c0190225 0x40422b81bd00ba) (w 0x641bf84cd107e 0x23a016c0030736 0xb43e486ab0546 0x84335801b0cca)) (q (w 0x1400c859f0cc2 0xc0d980928037 0x168c26681b88043 0x8600180050042) (w 0x6c2016c0030381 0xc07340398006 0x1560018182809f 0x243a02ec0030a71))))) (q (q (q (q (w 0xc131405f8006 0x1b6001827a80c7 0xdba03ec003059d 0xc09840878006) (w 0x23e0018258811b 0xe6a049c00306fd 0xc05e40978006 0x276001823a8137)) (q (w 0x6ca04fc00301ed 0xc05a40a18006 0x29600181368147 0x24a001c003006d) (w 0x6b402a40218042 0x1a0414e844f038e 0x24c002810301b6 0xbb201bc02102a6))) (q (q (w 0x834055847906ca 0x14c0f481c709ee 0x1c841188397089e 0x20340038237053a) (w 0x54c34085c30ca2 0x1c401b831d0632 0x84002801b0052 0x68c166857e806f)) (q (w 0x168c266829d0896 0x24c0028439006e 0x18403340218042 0x5bc04f80a10146) (w 0x1dc044802a806f 0x145c35081a709f6 0xd8c0f581a107e6 0x81c025402b86a6)))) (q (q (q (w 0x16a43e4844f089a 0x8401b816f013e 0x1a8439840378036 0x37c0f581c70a62) (w 0x113400a81cd072e 0xa7400386ab089e 0x424176400782a6 0x1e141fb87690516)) (q (w 0x6b401d80410d42 0x71c0e681af08f2 0x2034227844d07ba 0x108c01484a1053a) (w 0x6c010803702a6 0x11e40d680e4802b 0x20340e381f90356 0x402010c4a102a6))) (q (q (w 0x15bc01bc01d0326 0x23c21d81eb001e 0x1f24355844b0546 0x125c18e808b0126) (w 0x6541de8097029e 0x1400c867f0b46 0x115c080403b802a 0x10600c8097011e)) (q (w 0x20fc02083190b4d 0xa421c84cd0086 0x7ac09740538126 0xea030c6ab0f92) (w 0x20402440678632 0xec029802900ce 0x13da024c01b002a 0x7ac0078363006e)))))) (q (q (q (q (q (w 0x10ec151874900b6 0x112c04786ab085e 0x25c1de80190f92 0x168401bc497029e) (w 0x1242d485a70052 0xec00a801b00a6 0x6e0488184802b 0x198404f816f0049)) (q (w 0xba2012c0190872 0xc01dc29b0776 0x1c840e6829f08f2 0x940a9880d038e) (w 0x198434083bf026a 0x78a012c019000a 0xa8c025836306a6 0x1aac261809f02de))) (q (q (w 0x1a041df81350042 0x9434384a10cc2 0x1400c801505f6 0x6400286610a22) (w 0x12f4149800e804b 0x140c02084ad003a 0x19bc21c814f092e 0x1433080290d0e)) (q (w 0xda007c3bd0032 0x19fc00786610d02 0x3e0028019004a 0xfec00788ab0cdd) (w 0x1400a80250cfe 0x7942668104801f 0x3c00a809f0ffe 0x4d4011804a803b)))) (q (q (q (w 0x6420487c90842 0x5bc00e8023800a 0x7600a82fb013e 0xc23c803b0bb5) (w 0x1c844a481cd038e 0xefc14e8421089a 0x54c17d80050032 0xee06d85ea804b)) (q (w 0x10604181430ca9 0x19740a1803b0b9d 0x1ffc09a80410116 0x160128315000a) (w 0x4d401b80210bc5 0xefc20487c90842 0x3c00e80050032 0x7ac03d4005802a))) (q (q (w 0x3cc40d80990006 0x10a001c05901ea 0x27a00ec01903c2 0xa4207802305e2) (w 0x10dc3e4842107fa 0x8a010c019003a 0x193c001809f02de 0x1f2401484210042)) (q (w 0xefc00e843707fa 0x1400a800f0032 0x160f584f68007 0x3e2ce83310cb5) (w 0xd5416880fd0691 0x1fa00ac4a7072e 0x6243374019807a 0x199c0ae40198032))))) (q (q (q (q (w 0x1ffc02840198032 0x176440184e2803b 0xf1418782d707be 0x77402a885b1152) (w 0x20143ee80110772 0x179446e80d90d3a 0x17940fb80030bc2 0xc02e801d10b2)) (q (w 0x1e400c8869008a 0x32405c40118032 0x76032866e8033 0xd2c093846d0e4d) (w 0x86027807d013a 0x176400c820b0b62 0x2840b685e1063a 0xc742ec40238006))) (q (q (w 0x284011809300da 0xc0b685e10b26 0x15408f83c48047 0x82c42e85f9033a) (w 0x96001816d0bc2 0x14741ac80fb0ec1 0xc742ec8019004a 0x178434e8023010a)) (q (w 0xc3ff816d0b26 0xac01940198022 0x7d403184a103d6 0xd9408387828047) (w 0x7a426e804f0ace 0x24c01085c3100a 0xc74328820b0046 0x168c340867d0142)))) (q (q (q (w 0x202011c0030bbe 0x8b40354007800e 0xb41a38483091e 0xe041ce81470856) (w 0x2ec08584c500e6 0x26c1a5833f043e 0x17a012c0030222 0x11e4169812d0396)) (q (w 0x9417382ef0186 0x168c34085c30042 0x19f410581a30b12 0x1e52010c0030126) (w 0x1e1400d80ab025a 0x1c010880503d2 0x19f4011831d0ca2 0xc2ef85a30d02))) (q (w 0x7a003c0110032 0x146a00cc00300ba 0x8f442d83c507be 0x15c02a887f01ea) (w 0x50c3ee8605100a 0xfc20b0ffe 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136903559970901),(1,229),(2,4612163449471147540526),(3,123159731421208),(4,2040039),(5,1139537164662710374),(6,140754468700334),(7,1013419875374792728),(8,15033090132),(9,139103322218702),(10,50033483571229),(11,77380329293848260249157672),(12,53332086005785),(13,1787987328934076420),(14,123159664476246),(15,37480427037712695842635801),(19,1121513961402589256),(20,712789),(23,684603774048313417),(24,1139536065151549513),(26,8389443606),(28,1532083),(31,1139534415145902166),(35,139102516093015),(38,37782732347150487454367748),(48,8389443630),(52,76472970765273749857050711),(55,110511187370024),(56,963854441219096662),(58,684613670324068376),(60,15033171993),(67,117110337847449),(70,10773353456489376055300),(73,16912449560),(74,6913007703),(80,12416393256),(82,1044936280230658088),(91,139104060448925),(104,83571004596248),(106,16643981399),(118,60451899277375257822535704),(128,12483674284),(134,127000103280680),(135,9187433365160512356393),(140,9150485859658302759006),(154,7113793561),(159,563017030543646797),(164,76472860093818706347565080),(175,14227873876),(176,1040432680737505320),(180,55531042119757),(186,140751447998573),(190,125354526982244),(191,1108012517094187048),(197,5839044633),(199,15638257704),(225,360328106927759365),(286,3726625152293264719880),(310,136347495620693),(312,14363033630),(333,2150173131189781296628164590813204),(349,32040076400018327283007504),(382,463924642991120452),(415,761947),(473,116556286443604),(474,138555177050236),(501,139096341798942),(508,139104999973021),(516,14227767321),(627,15301640279),(635,3911115110478942519342),(640,3252517),(676,5839044630),(783,140754468757724),(853,1024094),(865,901142),(876,65976335400984),(883,1153049063459520719),(898,15033172055),(904,712735),(916,50583642480708),(917,8389402711),(962,217710416314414),(963,454917444138770437),(996,1024110),(1006,204819),(1016,3726625152843020312601),(1021,999471),(1023,107),(1026,47),(1027,558506283218116686),(1029,56631627382820),(1036,68726255427661),(1042,59380540940356),(1047,8486186874381906812952),(1056,2751717401),(1114,6510272537),(1116,14227791956),(1130,5838782489),(1133,5838725145),(1201,56631157776457)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2675448 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x44003801900f1 0x1c33a801c800f 0x28403a85ac800f 0x6604a80068023) (w 0x21a00ec72b000d 0x58405281010072 0x1bc08c4021831e 0x11c34b802100d2)) (q (w 0x1c00880190716 0x43433240118006 0x442d64021800e 0x24c00c8021008e) (w 0x1c39580070052 0x169a008c007116a 0xe2c19586d912c6 0x400384990012))) (q (q (w 0x22d400382fb0022 0x258c36c4019800e 0xe2c00c83b3116a 0xbec00880010932) (w 0x352008c01d000e 0x22d40498007008e 0x1c014815f000e 0xcac4174019803a)) (q (w 0x640048011000e 0x43a010c007116a 0x1c00e82fb0002 0x601080190022) (w 0x60008705000d 0x1a2c0be80078632 0xc27380030ce2 0xc3419285a08023)))) (q (q (q (w 0x1c42d040198002 0xc54076800a803b 0x187c23e842f02fe 0xde41fc80b7001a) (w 0x201c0e1400b899a 0x209417e880b011a 0xec437340218772 0x63c00b800d0026)) (q (w 0x82c01085a7092e 0x1e1428083150b3a 0x133400a880503d2 0x44049800b0b22) (w 0x1c2cf85930002 0x1e12005c0190ffe 0x360f4819d0036 0x4b41e6846f02e9))) (q (q (w 0x164400682130f0e 0x68c2bf81490596 0x167c2c98001099a 0x4400587ff000e) (w 0xe9400e80930032 0x4fc27b400b8002 0x1fec151839700c2 0x12840f587c90d56)) (q (w 0x19d42ee800d8022 0x1e00580070027 0x1c2d4800d0b25 0x1ffc09a40078016) (w 0x5618a80008017 0x176200bc30d0001 0x5c00a85db003e 0x2e00380110016))))) (q (q (q (q (w 0x5a415d833f0e51 0x1643f8820b047a 0x5c2ed81a30bb2 0x2c3ff80151082) (w 0x440038001074a 0xcfc053804c8017 0x206400280610536 0xa8c00083a5100a)) (q (w 0x1f24210800d0d56 0x1600380110fba 0x1c002830d0811 0x9c2002c00b0002) (w 0x433d803f026a 0x4c0028675000e 0xc9445c4005800a 0x34400280010052))) (q (q (w 0xc940004007800a 0x9b4002400b8b5a 0x1e003800b0cd6 0x235401a83df0315) (w 0x2e00280dd0d86 0x236c00583eb0bd5 0x1f22005c007000a 0x3742a481cd07be)) (q (w 0x236c2f4400d800a 0x1e00280070016 0x169c2cf802f001d 0xcc424c8009000a) (w 0x1c0008323065a 0xed401880268017 0xe00182fb074a 0x14388800d0bc5)))) (q (w 0x1c001800b0012 0x1000a 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h27 h28 h32 h33 h44 h52 h56 h58 h59 h63 h64 h79 h91 h108 h120 h122 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u63 (R u32 (R u27 Z1560 27) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have u30 := (R (R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64) u160 160)
  have u24 := (R (R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64) u160 160)
  have u22 := (R u30 (R u24 (R u21 Z1078 21) 24) 30)
  have u88 := (R u24 Z1182 24)
  have u94 := (R u30 Z1500 30)
  have good : Claims4 f s2675448 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u101 (R u65 Z1703 65) 101),Z2677,Z4002⟩,⟨(R Z405 u88 88),(R u101 (R Z1904 u69 69) 101),(R u121 Z2937 121),Z4135⟩,⟨(R (R Z670 u69 69) u79 79),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3491,(R (R Z670 u69 69) u79 79)⟩,⟨(R u21 Z1050 21),Z2382,Z3899,(R u21 Z1050 21)⟩⟩,⟨⟨(R u1 Z43 1),Z1755,(R u37 (R u21 Z2716 21) 37),Z4031⟩,⟨Z471,(R u37 Z1970 37),(R u63 (R u57 Z3106 57) 63),Z4159⟩,⟨(R u85 (R u65 Z868 65) 85),(R u108 Z2260 108),Z3602,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u32 (R u24 Z1190 24) 32),Z2409,Z3930,(R u32 (R u24 Z1190 24) 32)⟩⟩,⟨⟨(R u65 Z125 65),Z1799,(R u120 Z2794 120),Z4086⟩,⟨Z499,(R u120 Z2049 120),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z499⟩,⟨Z927,(R u37 Z2281 37),Z3666,Z927⟩,⟨(R (R Z1339 u94 94) u122 122),Z2547,Z3951,(R (R Z1339 u94 94) u122 122)⟩⟩,⟨⟨Z175,(R u108 Z1859 108),(R u120 Z2896 120),Z4115⟩,⟨(R u27 Z528 27),Z2117,Z3326,(R u27 Z528 27)⟩,⟨Z969,Z2345,Z3769,Z969⟩,⟨(R u85 Z1490 85),(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z3973 u79 79),(R u85 Z1490 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1724,Z2682,Z4012⟩,⟨(R u1 Z417 1),(R u37 Z1908 37),(R u121 Z2941 121),Z4141⟩,⟨(R Z722 u94 94),(R u108 Z2205 108),Z3501,(R Z722 u94 94)⟩,⟨(R u85 Z1068 85),Z2387,Z3909,(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z67 65),Z1761,(R u101 (R u85 Z2742 85) 101),Z4039⟩,⟨Z475,(R u101 Z1995 101),(R u63 (R u57 Z3118 57) 63),Z475⟩,⟨Z897,(R u108 Z2264 108),Z3633,Z897⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3934,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z149,Z1813,Z2804,Z4098⟩,⟨Z505,(R u120 Z2056 120),(R u120 Z3301 120),Z505⟩,⟨Z934,(R Z2299 u173 173),Z3690,Z934⟩,⟨(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3955,(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155)⟩⟩,⟨⟨Z184,(R u37 Z1876 37),(R u120 (R Z2909 u88 88) 120),Z4119⟩,⟨Z534,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3412,Z534⟩,⟨(R u24 Z990 24),Z2353,Z3811,(R u24 Z990 24)⟩,⟨(R u32 (R u30 Z1503 30) 32),Z2630,(R Z3978 u79 79),(R u32 (R u30 Z1503 30) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1729,(R u120 Z2686 120),Z4022⟩,⟨Z455,(R u101 Z1932 101),(R (R u121 Z2945 121) u122 122),Z4146⟩,⟨Z814,(R u108 Z2252 108),Z3519,Z814⟩,⟨(R u85 Z1109 85),Z2391,Z3918,(R u85 Z1109 85)⟩⟩,⟨⟨Z88,Z1771,Z2770,Z4043⟩,⟨Z480,Z2020,Z3158,Z480⟩,⟨(R Z904 u22 22),(R u108 Z2268 108),Z3641,(R Z904 u22 22)⟩,⟨(R u121 Z1268 121),(R u108 Z2472 108),(R Z3940 u79 79),(R u121 Z1268 121)⟩⟩,⟨⟨Z155,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u63 Z2826 63),Z4105⟩,⟨Z516,(R u57 Z2070 57),(R (R Z3313 u96 96) u127 127),Z516⟩,⟨(R u27 Z944 27),Z2333,Z3706,(R u27 Z944 27)⟩,⟨Z1435,(R Z2588 u122 122),(R Z3962 u79 79),Z1435⟩⟩,⟨⟨Z284,(R u101 Z1889 101),(R u57 Z2924 57),Z4125⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u108 Z2154 108),Z3424,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2362,Z3821,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R u32 (R u30 Z1512 30) 32),Z2642,Z3992,(R u32 (R u30 Z1512 30) 32)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1737 u33 33),(R u120 Z2691 120),Z4026⟩,⟨Z463,(R u37 Z1959 37),Z3052,Z4152⟩,⟨(R u21 (R u1 Z842 1) 21),(R u108 Z2256 108),Z3525,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1142 21),(R u63 Z2399 63),Z3923,(R u21 Z1142 21)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1787 u33 33),(R u120 Z2790 120),Z4048⟩,⟨Z495,(R Z2034 u56 56),(R (R Z3206 u94 94) u122 122),Z495⟩,⟨Z922,(R u108 Z2273 108),Z3651,Z922⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u57 Z2490 57),Z3944,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z161,Z1845,(R u120 Z2842 120),Z4109⟩,⟨(R u27 Z520 27),(R u121 Z2093 121),Z3321,(R u27 Z520 27)⟩,⟨(R u27 Z954 27),Z2341,Z3749,(R u27 Z954 27)⟩,⟨(R (R Z1443 u91 91) u96 96),(R Z2593 u122 122),(R Z3969 u79 79),(R (R Z1443 u91 91) u96 96)⟩⟩,⟨⟨Z333,(R u101 Z1894 101),(R u57 Z2928 57),Z4130⟩,⟨(R u108 Z607 108),(R Z2168 u122 122),Z3430,(R u108 Z607 108)⟩,⟨(R Z1037 u88 88),Z2371,Z3854,(R Z1037 u88 88)⟩,⟨(R (R (R (R Z1602 u79 79) u91 91) u96 96) u127 127),Z2646,Z3997,(R (R (R (R Z1602 u79 79) u91 91) u96 96) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u101 (R u65 Z1704 65) 101),(R u120 Z2678 120),Z4004⟩,⟨(R u1 Z408 1),Z1905,(R u121 Z2938 121),Z4136⟩,⟨Z671,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3495,Z671⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u22 22),Z2383,Z3901,(R (R u21 (R Z1059 u5 5) 21) u22 22)⟩⟩,⟨⟨(R u1 Z44 1),Z1757,(R u37 (R u21 Z2719 21) 37),Z4032⟩,⟨Z472,(R u37 Z1972 37),(R u57 Z3111 57),Z4165⟩,⟨(R u85 (R u65 Z873 65) 85),(R u108 Z2261 108),Z3604,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u32 (R u24 Z1199 24) 32),Z2413,Z3931,(R u32 (R u24 Z1199 24) 32)⟩⟩,⟨⟨(R u65 Z130 65),Z1808,Z2796,Z4088⟩,⟨Z501,(R u120 Z2051 120),(R (R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64) u191 191),Z501⟩,⟨Z929,(R u37 Z2284 37),Z3668,Z929⟩,⟨(R (R Z1340 u94 94) u122 122),Z2551,Z3952,(R (R Z1340 u94 94) u122 122)⟩⟩,⟨⟨Z177,(R u108 Z1861 108),(R u120 Z2906 120),Z4116⟩,⟨(R u27 Z529 27),Z2124,Z3327,(R u27 Z529 27)⟩,⟨Z972,Z2346,Z3773,Z972⟩,⟨(R u85 Z1493 85),(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3974 u79 79),(R u85 Z1493 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1726,Z2683,Z4014⟩,⟨(R u1 Z420 1),(R u37 Z1910 37),(R u121 Z2942 121),Z4142⟩,⟨(R Z723 u94 94),Z2222,Z3505,(R Z723 u94 94)⟩,⟨(R u85 Z1073 85),(R u63 Z2388 63),Z3911,(R u85 Z1073 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1762,(R u101 (R u85 Z2745 85) 101),Z4040⟩,⟨Z477,(R u101 Z1996 101),(R u121 Z3137 121),Z477⟩,⟨Z898,(R u108 Z2265 108),Z3635,Z898⟩,⟨(R u57 Z1245 57),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3935,(R u57 Z1245 57)⟩⟩,⟨⟨Z150,Z1818,Z2806,Z4100⟩,⟨Z512,(R u120 Z2057 120),Z3302,Z512⟩,⟨Z936,Z2329,Z3694,Z936⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3956,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z185,(R u37 Z1879 37),(R u120 (R Z2910 u88 88) 120),Z4121⟩,⟨Z565,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3417,Z565⟩,⟨Z992,Z2354,Z3816,Z992⟩,⟨(R u32 (R u30 Z1504 30) 32),Z2636,(R Z3979 u79 79),(R u32 (R u30 Z1504 30) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1732,Z2688,Z4023⟩,⟨Z459,(R u101 Z1936 101),(R u121 Z3027 121),Z4148⟩,⟨Z818,(R u108 Z2253 108),Z3521,Z818⟩,⟨Z1129,(R u63 Z2392 63),(R Z3919 u79 79),Z1129⟩⟩,⟨⟨(R u1 Z90 1),Z1773,(R (R Z2776 u22 22) u56 56),Z4044⟩,⟨Z484,Z2022,(R u30 Z3178 30),Z484⟩,⟨(R Z906 u22 22),(R u108 Z2269 108),Z3644,(R Z906 u22 22)⟩,⟨(R u121 Z1271 121),(R u108 Z2479 108),Z3941,(R u121 Z1271 121)⟩⟩,⟨⟨Z156,(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z2829 u56 56),Z4106⟩,⟨Z517,(R u57 Z2074 57),Z3317,Z517⟩,⟨(R u27 Z945 27),Z2335,Z3742,(R u27 Z945 27)⟩,⟨Z1436,(R Z2589 u122 122),(R Z3963 u79 79),Z1436⟩⟩,⟨⟨Z287,(R u101 Z1890 101),(R u57 Z2925 57),Z4126⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R u108 Z2156 108),Z3425,(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140)⟩,⟨Z1029,Z2365,Z3823,Z1029⟩,⟨(R u32 (R u30 Z1513 30) 32),Z2643,Z3994,(R u32 (R u30 Z1513 30) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1749,(R u120 Z2692 120),Z4027⟩,⟨Z466,(R u37 Z1960 37),(R u108 Z3097 108),Z4156⟩,⟨(R u21 (R u1 Z847 1) 21),(R u108 Z2257 108),Z3545,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1168 85),(R u63 Z2401 63),Z3927,(R u85 Z1168 85)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1788 u33 33),(R u120 Z2791 120),Z4080⟩,⟨Z496,(R Z2035 u56 56),(R (R Z3207 u94 94) u122 122),Z496⟩,⟨Z923,(R u108 Z2274 108),Z3661,Z923⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z2511 u33 33),Z3948,(R (R Z1336 u94 94) u122 122)⟩⟩,⟨⟨Z163,(R u108 Z1849 108),Z2851,Z4111⟩,⟨Z521,(R u121 Z2096 121),Z3322,Z521⟩,⟨(R u27 Z956 27),Z2342,Z3752,(R u27 Z956 27)⟩,⟨(R (R Z1445 u91 91) u96 96),Z2594,(R Z3970 u79 79),(R (R Z1445 u91 91) u96 96)⟩⟩,⟨⟨Z353,(R u101 Z1895 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4131⟩,⟨Z612,Z2170,Z3447,Z612⟩,⟨(R Z1038 u88 88),Z2372,Z3866,(R Z1038 u88 88)⟩,⟨(R (R (R (R Z1604 u79 79) u91 91) u96 96) u127 127),(R u120 Z2674 120),Z3998,(R (R (R (R Z1604 u79 79) u91 91) u96 96) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1712,(R u120 Z2679 120),Z4007⟩,⟨(R u1 Z414 1),(R u37 Z1906 37),(R u121 Z2939 121),Z4138⟩,⟨(R u30 Z681 30),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3496,(R u30 Z681 30)⟩,⟨(R u85 Z1060 85),(R u63 Z2385 63),Z3905,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z45 1),Z1758,(R u37 (R u21 Z2720 21) 37),Z4037⟩,⟨Z473,(R u101 Z1985 101),(R u57 Z3112 57),Z473⟩,⟨(R u85 (R u65 Z875 65) 85),(R u108 Z2262 108),Z3613,(R u85 (R u65 Z875 65) 85)⟩,⟨(R (R u24 (R Z1205 u22 22) 24) u56 56),Z2435,Z3932,(R (R u24 (R Z1205 u22 22) 24) u56 56)⟩⟩,⟨⟨Z141,Z1810,Z2797,Z4090⟩,⟨Z502,(R u120 Z2053 120),(R (R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64) u191 191),Z502⟩,⟨Z930,(R u37 Z2287 37),Z3670,Z930⟩,⟨(R u27 Z1355 27),Z2560,Z3953,(R u27 Z1355 27)⟩⟩,⟨⟨Z180,Z1867,(R u120 (R Z2907 u88 88) 120),Z4117⟩,⟨(R u27 Z531 27),Z2135,Z3328,(R u27 Z531 27)⟩,⟨(R Z983 u91 91),Z2347,Z3774,(R Z983 u91 91)⟩,⟨(R Z1496 u94 94),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3975 u79 79),(R Z1496 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1727,(R u120 Z2684 120),Z4017⟩,⟨(R u1 Z421 1),(R u37 Z1911 37),(R u121 Z2943 121),Z4143⟩,⟨(R (R (R Z748 u16 16) u31 31) u143 143),(R u108 Z2250 108),Z3506,(R (R (R Z748 u16 16) u31 31) u143 143)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2389,Z3913,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1765,(R u101 (R u85 Z2746 85) 101),Z4041⟩,⟨Z478,Z2011,(R u121 Z3138 121),Z478⟩,⟨Z899,(R u108 Z2266 108),Z3637,Z899⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3937,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨Z151,Z1822,(R u63 Z2823 63),Z4103⟩,⟨Z513,Z2059,(R u120 Z3304 120),Z513⟩,⟨(R u27 Z941 27),Z2330,Z3696,(R u27 Z941 27)⟩,⟨(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3958,(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155)⟩⟩,⟨⟨Z186,(R u37 Z1880 37),(R u120 (R Z2911 u88 88) 120),Z4122⟩,⟨Z567,(R (R Z2142 u58 58) u170 170),Z3418,Z567⟩,⟨(R u24 Z995 24),Z2358,Z3817,(R u24 Z995 24)⟩,⟨(R u30 Z1506 30),Z2639,Z3982,(R u30 Z1506 30)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1734 u33 33),Z2689,Z4024⟩,⟨Z460,(R u101 Z1937 101),(R u121 Z3028 121),Z4149⟩,⟨Z821,(R u108 Z2254 108),Z3522,Z821⟩,⟨(R u24 (R u21 Z1130 21) 24),(R u63 Z2394 63),Z3921,(R u24 (R u21 Z1130 21) 24)⟩⟩,⟨⟨(R u1 Z91 1),Z1774,(R (R Z2777 u22 22) u56 56),Z4045⟩,⟨Z488,Z2026,(R (R (R Z3179 u58 58) u64 64) u190 190),Z488⟩,⟨(R Z908 u22 22),(R u108 Z2270 108),Z3645,(R Z908 u22 22)⟩,⟨Z1288,Z2485,Z3942,Z1288⟩⟩,⟨⟨Z158,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u120 Z2838 120),Z4107⟩,⟨(R u27 Z518 27),(R u57 Z2080 57),Z3318,(R u27 Z518 27)⟩,⟨Z946,Z2336,Z3746,Z946⟩,⟨Z1440,(R Z2591 u122 122),(R Z3964 u79 79),Z1440⟩⟩,⟨⟨Z288,(R u101 Z1891 101),(R u57 Z2926 57),Z4127⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),(R u108 Z2158 108),Z3427,(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140)⟩,⟨Z1030,Z2367,Z3824,Z1030⟩,⟨(R u32 (R u30 Z1516 30) 32),Z2644,Z3995,(R u32 (R u30 Z1516 30) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1750,Z2700,Z4028⟩,⟨Z469,(R u37 Z1961 37),(R Z3100 u122 122),Z4157⟩,⟨(R u21 (R u1 Z849 1) 21),(R u108 Z2258 108),Z3546,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u32 (R u24 Z1187 24) 32),(R u63 Z2402 63),Z3928,(R u32 (R u24 Z1187 24) 32)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1791 u33 33),(R u120 Z2792 120),Z4082⟩,⟨Z497,(R u120 Z2043 120),(R (R Z3209 u94 94) u122 122),Z497⟩,⟨Z924,(R u108 Z2275 108),Z3663,Z924⟩,⟨(R (R Z1337 u94 94) u122 122),(R u121 Z2516 121),Z3949,(R (R Z1337 u94 94) u122 122)⟩⟩,⟨⟨Z172,(R u108 Z1855 108),(R Z2858 u127 127),Z4112⟩,⟨(R u27 Z522 27),(R u121 Z2100 121),Z3323,(R u27 Z522 27)⟩,⟨Z959,Z2343,Z3753,Z959⟩,⟨(R u30 (R u21 Z1452 21) 30),Z2606,(R Z3971 u79 79),(R u30 (R u21 Z1452 21) 30)⟩⟩,⟨⟨(R u24 Z372 24),(R u101 Z1896 101),(R u121 Z2935 121),Z4133⟩,⟨Z622,Z2188,Z3488,Z622⟩,⟨(R Z1040 u88 88),Z2374,Z3868,(R Z1040 u88 88)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z2675,Z4000,(R u101 (R u65 Z1692 65) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z1723,(R u120 Z2680 120),Z4008⟩,⟨(R u1 Z415 1),(R u37 Z1907 37),(R u121 Z2940 121),Z4139⟩,⟨(R u30 Z690 30),(R u108 Z2198 108),Z3500,(R u30 Z690 30)⟩,⟨(R u85 Z1066 85),Z2386,Z3908,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z64 65),Z1760,(R u101 (R u85 Z2736 85) 101),Z4038⟩,⟨Z474,(R u101 Z1987 101),(R u63 (R u57 Z3117 57) 63),Z474⟩,⟨Z883,(R u108 Z2263 108),Z3632,Z883⟩,⟨Z1235,Z2437,Z3933,Z1235⟩⟩,⟨⟨Z146,Z1811,Z2799,Z4093⟩,⟨Z504,(R u120 Z2054 120),(R (R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64) u191 191),Z504⟩,⟨Z932,(R u37 Z2290 37),Z3689,Z932⟩,⟨(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3954,(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155)⟩⟩,⟨⟨Z181,(R u37 Z1873 37),(R u120 (R Z2908 u88 88) 120),Z4118⟩,⟨(R u27 Z532 27),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3351,(R u27 Z532 27)⟩,⟨Z989,Z2348,Z3810,Z989⟩,⟨(R u32 (R u30 Z1501 30) 32),(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3976 u79 79),(R u32 (R u30 Z1501 30) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1728,(R u120 Z2685 120),Z4021⟩,⟨(R Z429 u137 137),(R u37 Z1913 37),(R u121 Z2944 121),Z4145⟩,⟨(R (R (R Z749 u16 16) u31 31) u143 143),(R u108 Z2251 108),Z3517,(R (R (R Z749 u16 16) u31 31) u143 143)⟩,⟨(R u85 Z1108 85),(R u63 Z2390 63),Z3915,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1770,Z2753,Z4042⟩,⟨Z479,Z2016,(R u121 Z3150 121),Z479⟩,⟨Z903,(R u108 Z2267 108),Z3639,Z903⟩,⟨(R u57 (R u27 Z1251 27) 57),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3938,(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨Z152,Z1831,(R u63 Z2824 63),Z4104⟩,⟨(R u27 Z515 27),(R u57 Z2067 57),(R u120 Z3307 120),(R u27 Z515 27)⟩,⟨Z943,Z2332,Z3701,Z943⟩,⟨Z1434,Z2586,Z3959,Z1434⟩⟩,⟨⟨Z187,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u57 Z2923 57),Z4124⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3420,(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u24 Z1001 24),Z2361,Z3820,(R u24 Z1001 24)⟩,⟨(R u30 Z1507 30),Z2641,Z3984,(R u30 Z1507 30)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1735 u33 33),(R u120 Z2690 120),Z4025⟩,⟨Z462,Z1958,(R u121 Z3039 121),Z4151⟩,⟨(R u21 (R u1 Z836 1) 21),(R u108 Z2255 108),Z3524,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u24 (R u21 Z1133 21) 24),(R u63 Z2398 63),Z3922,(R u24 (R u21 Z1133 21) 24)⟩⟩,⟨⟨(R u1 Z92 1),Z1775,(R Z2778 u22 22),Z4047⟩,⟨Z491,Z2029,(R Z3205 u122 122),Z491⟩,⟨Z920,(R u108 Z2271 108),Z3649,Z920⟩,⟨(R u30 Z1305 30),Z2488,Z3943,(R u30 Z1305 30)⟩⟩,⟨⟨Z159,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u120 Z2839 120),Z4108⟩,⟨Z519,(R Z2086 u33 33),Z3319,Z519⟩,⟨(R u27 Z953 27),Z2340,Z3747,(R u27 Z953 27)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z2592 u122 122),(R Z3968 u79 79),(R (R Z1441 u91 91) u96 96)⟩⟩,⟨⟨Z309,(R u101 Z1892 101),(R u57 Z2927 57),Z4128⟩,⟨(R u108 Z601 108),Z2161,Z3428,(R u108 Z601 108)⟩,⟨(R Z1036 u88 88),Z2369,Z3825,(R Z1036 u88 88)⟩,⟨(R u30 (R Z1525 u22 22) 30),Z2645,Z3996,(R u30 (R Z1525 u22 22) 30)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1752,(R u37 (R u21 Z2710 21) 37),Z4029⟩,⟨Z470,(R u37 Z1969 37),Z3105,Z4158⟩,⟨(R u85 (R u65 Z862 65) 85),(R u108 Z2259 108),Z3550,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u24 Z1188 24),Z2404,Z3929,(R u24 Z1188 24)⟩⟩,⟨⟨(R u65 Z118 65),Z1797,(R u120 Z2793 120),Z4084⟩,⟨Z498,(R u120 Z2045 120),(R (R Z3210 u94 94) u122 122),Z498⟩,⟨Z926,(R u37 Z2278 37),Z3665,Z926⟩,⟨(R Z1338 u122 122),Z2541,Z3950,(R Z1338 u122 122)⟩⟩,⟨⟨Z173,(R u108 Z1858 108),(R u120 Z2887 120),Z4114⟩,⟨(R u27 Z524 27),(R u121 Z2102 121),Z3325,(R u27 Z524 27)⟩,⟨Z968,Z2344,Z3756,Z968⟩,⟨(R u30 (R u21 Z1456 21) 30),Z2613,(R Z3972 u79 79),(R u30 (R u21 Z1456 21) 30)⟩⟩,⟨⟨(R Z404 u88 88),(R u101 Z1898 101),(R u121 Z2936 121),Z4134⟩,⟨(R Z643 u5 5),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3489,(R Z643 u5 5)⟩,⟨(R Z1041 u88 88),Z2375,Z3895,(R Z1041 u88 88)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z2676,Z4001,(R u101 (R u65 Z1698 65) 101)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
