import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2753257 : Store4 := (node (node (node (node (node (lf 57349) (lf 7583703081) (lf 123709622509781) (lf 3326211)) (node (lf 7674566190327676371080) (lf 136351858475176) (lf 17114587351) (lf 3309933)) (node (lf 14966841499) (lf 5839118407) (lf 62129722662957) (lf 125358553464916)) (node (lf 26940786663461) (lf 8781650092566125265038) (lf 811059) (lf 26940786663461))) (node (node (lf 10000343173) (lf 3959873587) (lf 1794203) (lf 3244321)) (node (lf 1220629) (lf 139100906021021) (lf 15436906723) (lf 138548129792016)) (node (lf 123705863938193) (lf 5436399685) (lf 130307497500845) (lf 126459138850916)) (node (lf 1433773) (lf 132505178595473) (lf 136904768684216) (lf 1433773))) (node (node (lf 10134560903) (lf 101716973625493) (lf 14295867549) (lf 3260715)) (node (lf 117110136283269) (lf 69823216672815) (lf 61029808136231) (lf 98966515908636)) (node (lf 125905424130181) (lf 1679437) (lf 140203907735783) (lf 125905424130181)) (node (lf 15906349229) (lf 14698602707) (lf 2072701) (lf 15906349229))) (node (node (lf 92918464454789) (lf 101717107957927) (lf 12913288357932669026382) (lf 3293515)) (node (lf 10537361555) (lf 1613893) (lf 132506789404901) (lf 100067638165556)) (node (lf 10846928735012546469894) (lf 7449747535) (lf 62129789829200) (lf 10846928735012546469894)) (node (lf 16040468655) (lf 52232641372183) (lf 140204578824415) (lf 16040468655)))) (node (node (node (lf 1106053) (lf 97318524493969) (lf 123159866687700) (lf 3178773)) (node (lf 7674638256168252833928) (lf 8254906427) (lf 6510329936) (lf 3342703)) (node (lf 999903581619568790) (lf 5839052807) (lf 68726792429613) (lf 138552693194836)) (node (lf 22542538801160) (lf 62128917192783) (lf 2056403) (lf 22542538801160))) (node (node (lf 11074117765) (lf 12148170899) (lf 16980386011) (lf 3195173)) (node (lf 29139004465157) (lf 139100905906333) (lf 59380406698020) (lf 1474612)) (node (lf 29139809902597) (lf 5369282628) (lf 1957999) (lf 131956831289446)) (node (lf 1417261) (lf 132506252353681) (lf 8389615675) (lf 1417261))) (node (node (lf 13355835527) (lf 846776247694688404) (lf 1008926177527169180) (lf 3244337)) (node (lf 47832446984211) (lf 17114325179) (lf 60480052314150) (lf 123155772080156)) (node (lf 125906229436549) (lf 14027432133) (lf 140203907735727) (lf 125906229436549)) (node (lf 3288719399) (lf 5704925252) (lf 1024108) (lf 3288719399))) (node (node (lf 95118293082253) (lf 101717107859607) (lf 15101321435) (lf 3211615)) (node (lf 981886983818403986) (lf 5704818693) (lf 132506789404841) (lf 138550545711156)) (node (lf 127005338443943) (lf 7449862223) (lf 132507192107241) (lf 127005338443943)) (node (lf 16040583343) (lf 51682885550102) (lf 140204511707326) (lf 16040583343)))) (node (node (node (lf 1089541) (lf 132503030833321) (lf 1794139) (lf 3326229)) (node (lf 3422724115) (lf 12819325107) (lf 15101321433) (lf 3309947)) (node (lf 1318945) (lf 56630687883271) (lf 139104396091621) (lf 126458199326806)) (node (lf 8560118009301034123428) (lf 53331750395921) (lf 1728691) (lf 8560118009301034123428))) (node (node (lf 13221798021) (lf 29140480991253) (lf 16980336797) (lf 3326245)) (node (lf 10182836931262867980292) (lf 1135011022027194524) (lf 128108474179749) (lf 1835104)) (node (lf 10773132750418941878276) (lf 647245) (lf 69826572574799) (lf 136355548954736)) (node (lf 11879686309) (lf 5839167571) (lf 13946306041455445753914) (lf 11879686309))) (node (node (lf 7305658333200028598407) (lf 34638307680279) (lf 53332690034775) (lf 3227973)) (node (lf 12282159251) (lf 17114325167) (lf 128108608413863) (lf 138548935098396)) (node (lf 30239724216359) (lf 1679557) (lf 131407143362735) (lf 30239724216359)) (node (lf 3154436111) (lf 119311307530437) (lf 16980484285) (lf 3154436111))) (node (node (lf 9731956871) (lf 828762948696850582) (lf 140202833862863) (lf 3318163)) (node (lf 10537361557) (lf 55531042021381) (lf 136904835899561) (lf 123157516910646)) (node (lf 127005875364007) (lf 14966989007) (lf 8892402629997261095088) (lf 127005875364007)) (node (lf 3288719401) (lf 119311441649815) (lf 3162371) (lf 3288719401)))) (node (node (node (lf 2483200005) (lf 1466419) (lf 549490837693284378) (lf 3277079)) (node (lf 14161191059) (lf 16845856923) (lf 1859683) (lf 92368640737296)) (node (lf 1297089471455658000) (lf 127007486173319) (lf 139104396091565) (lf 126458870415456)) (node (lf 385069) (lf 62128917192721) (lf 16712007896) (lf 385069))) (node (node (lf 4764803079) (lf 3557064724) (lf 16980385997) (lf 3326247)) (node (lf 117110136283283) (lf 4228309039) (lf 1062975421309026468) (lf 2031736)) (node (lf 95119098552453) (lf 1695949) (lf 13503584177088541540430) (lf 139654889193596)) (node (lf 12684992677) (lf 5839151123) (lf 17114816731) (lf 12684992677))) (node (node (lf 2751537157) (lf 34088551858198) (lf 69825498701903) (lf 3342663)) (node (lf 14429642887) (lf 507936) (lf 1071984270166999206) (lf 125355600674856)) (node (lf 56628540153895) (lf 15906480269) (lf 1144045712428351662) (lf 56628540153895)) (node (lf 4058562945784431820814) (lf 119311307415701) (lf 69827176546398) (lf 4058562945784431820814))) (node (node (lf 13892968591) (lf 136901614297269) (lf 14967070935) (lf 3309923)) (node (lf 14966841505) (lf 125908377182341) (lf 1117024664621465768) (lf 138550679928886)) (node (lf 1035927981531660455) (lf 16040714439) (lf 1007715) (lf 1035927981531660455)) (node (lf 62125695672361) (lf 999917878962176150) (lf 3227907) (lf 62125695672361))))) (node (node (node (node (lf 155653) (lf 62125695639569) (lf 136903762043093) (lf 3350935)) (node (lf 7674638247921714299016) (lf 136351858458792) (lf 17114587343) (lf 3342701)) (node (lf 12819030159) (lf 6912860231) (lf 68727060930637) (lf 126458065109076)) (node (lf 22542605918217) (lf 1712209) (lf 679987) (lf 22542605918217))) (node (node (lf 11074084997) (lf 3691405331) (lf 14698569883) (lf 3293473)) (node (lf 29139004465171) (lf 103915996946589) (lf 1876069) (lf 139647641436176)) (node (lf 1351717) (lf 4765294601) (lf 1080994217999302828) (lf 131956697071716)) (node (lf 1532077) (lf 132506252353741) (lf 2056315) (lf 1532077))) (node (node (lf 11208302727) (lf 846777897163571364) (lf 16980287645) (lf 3309867)) (node (lf 810733704834072708) (lf 11732696719070832541742) (lf 60480052543558) (lf 100066027552796)) (node (lf 99517413499013) (lf 5436448837) (lf 132507192058063) (lf 99517413499013)) (node (lf 15906218125) (lf 14430134419) (lf 8389607532) (lf 15906218125))) (node (node (lf 92368171745412) (lf 101717107957911) (lf 12913288357382577635406) (lf 3342667)) (node (lf 12550643867) (lf 5704884293) (lf 136904835916005) (lf 123157382692916)) (node (lf 10847144907794660253702) (lf 6375989319) (lf 62129789829168) (lf 10847144907794660253702)) (node (lf 12819226791) (lf 51682885648454) (lf 140204578824383) (lf 12819226791)))) (node (node (node (lf 1204357) (lf 132503030849705) (lf 136354006221012) (lf 3227925)) (node (lf 1204243) (lf 549473243359494170) (lf 6510329888) (lf 3252619)) (node (lf 999903581619568782) (lf 6912794631) (lf 13429734148748914294828) (lf 139652204838996)) (node (lf 26391030841352) (lf 6510223437) (lf 2056371) (lf 26391030841352))) (node (node (lf 13221601413) (lf 12550856883) (lf 15101288605) (lf 3227941)) (node (lf 46731190509573) (lf 851282596235411612) (lf 55531914428452) (lf 1490998)) (node (lf 55528894308389) (lf 4698177544) (lf 69826572574823) (lf 136354877866086)) (node (lf 3288703013) (lf 1080987069898670284) (lf 8523833435) (lf 3288703013))) (node (node (lf 11208417415) (lf 846777897163456660) (lf 1135030266031079580) (lf 3277119)) (node (lf 47832446984199) (lf 12819292335) (lf 128108608643271) (lf 125354795368476)) (node (lf 810742502202318980) (lf 1712333) (lf 132507191861423) (lf 810742502202318980)) (node (lf 4228259887) (lf 5704925204) (lf 16980599021) (lf 4228259887))) (node (node (lf 112710479126669) (lf 105015642742935) (lf 123710025162959) (lf 3244383)) (node (lf 1286173) (lf 6778560517) (lf 136904835915945) (lf 139650057355316)) (node (lf 100616656707719) (lf 7449731087) (lf 132507192107185) (lf 100616656707719)) (node (lf 16040452239) (lf 122610110882003) (lf 140204511576254) (lf 16040452239)))) (node (node (node (lf 1409359877) (lf 132503030833297) (lf 6376087635) (lf 3162391)) (node (lf 5570207763) (lf 12819325083) (lf 15101272273) (lf 3342715)) (node (lf 2214830097) (lf 12027736550504854511622) (lf 132507057823949) (lf 131955757547606)) (node (lf 8560081976655523119240) (lf 7584096337) (lf 137454121795762) (lf 8560081976655523119240))) (node (node (lf 7231862348606289805445) (lf 3557179428) (lf 15101239501) (lf 3211559)) (node (lf 10182981046450943836164) (lf 1564735) (lf 1062977070778040516) (lf 1867876)) (node (lf 10773348923201055662084) (lf 745549) (lf 69826572574767) (lf 138554572243056)) (node (lf 12685025453) (lf 6107603027) (lf 17114833147) (lf 12685025453))) (node (node (lf 1122313) (lf 30239992635415) (lf 69825498701915) (lf 3293509)) (node (lf 14429642899) (lf 1144019321196298414) (lf 127008828350631) (lf 139648446742556)) (node (lf 25841275035655) (lf 15906480325) (lf 140203773255855) (lf 25841275035655)) (node (lf 7449468967) (lf 117112149942421) (lf 139105000063164) (lf 7449468967))) (node (node (lf 11745239183) (lf 855785096552431766) (lf 15101321423) (lf 3342687)) (node (lf 12684861595) (lf 11953940565911115702276) (lf 136905372803241) (lf 125356540198966)) (node (lf 127005338427527) (lf 16040730831) (lf 1085498367919390896) (lf 127005338427527)) (node (lf 62125695688745) (lf 118211661586583) (lf 3187075) (lf 62125695688745)))) (node (node (node (lf 4630683653) (lf 3691421747) (lf 1827035) (lf 3195163)) (node (lf 14161207443) (lf 9224227824150620029082) (lf 6913040483) (lf 117657408552976)) (node (lf 10805813393) (lf 127008023044231) (lf 132507057627309) (lf 131956428636256)) (node (lf 483373) (lf 101553901350691461298487312) (lf 16712007864) (lf 483373))) (node (node (lf 2617434119) (lf 103916265447603) (lf 15101173917) (lf 3162411)) (node (lf 99516339626117) (lf 8523341879) (lf 1062977070777794724) (lf 2064508)) (node (lf 125905692598437) (lf 1794253) (lf 13503521126143398363182) (lf 125905692598437)) (node (lf 11611185293) (lf 14430150867) (lf 17114816699) (lf 11611185293))) (node (node (lf 2751602697) (lf 30239925518358) (lf 69825364451415) (lf 3162443)) (node (lf 14429905047) (lf 4161142816) (lf 1044962122311188646) (lf 126455112319016)) (node (lf 56627600613383) (lf 1695823) (lf 1974385) (lf 56627600613383)) (node (lf 11879702695) (lf 14295802005) (lf 69827176546366) (lf 11879702695))) (node (node (lf 927837190414786694) (lf 136901614297257) (lf 17114587355) (lf 3342691)) (node (lf 10403111055) (lf 116561924366468) (lf 1941613) (lf 139650191573046)) (node (lf 1035923583082487942) (lf 13893165199) (lf 1007699) (lf 1035923583082487942)) (node (lf 3288702993) (lf 972895731106496662) (lf 3252619) (lf 3288702993))))) (node (node (node (node (lf 155655) (lf 7583703057) (lf 136904298930391) (lf 3178761)) (node (lf 7674638256168252850316) (lf 1531963) (lf 1843297) (lf 3211631)) (node (lf 14966841495) (lf 5302181895) (lf 68727060930605) (lf 131955623329876)) (node (lf 26940786663433) (lf 6510223439) (lf 67076786634802) (lf 26940786663433))) (node (node (lf 13221568645) (lf 12282405043) (lf 16846119067) (lf 3326241)) (node (lf 46731190509587) (lf 139100905971885) (lf 59930162274341) (lf 1277980)) (node (lf 29140078370853) (lf 5436399625) (lf 1135039063399170220) (lf 138553766936676)) (node (lf 1532079) (lf 123709085556881) (lf 8523849851) (lf 1532079))) (node (node (lf 13355786375) (lf 846777897163571348) (lf 16980222109) (lf 3326251)) (node (lf 954848892909928580) (lf 12819325111) (lf 60480052543526) (lf 116558702215196)) (node (lf 125906229502117) (lf 7315529805) (lf 132507192058031) (lf 125906229502117)) (node (lf 8707709976289488437388) (lf 981902380739747986) (lf 8389607532) (lf 8707709976289488437388))) (node (node (lf 86321394720901) (lf 105015777091751) (lf 123710025195735) (lf 3178833)) (node (lf 14698127515) (lf 6778626117) (lf 128108608659625) (lf 125356405981236)) (node (lf 10847144912193109417990) (lf 7449731143) (lf 62129789599792) (lf 10847144912193109417990)) (node (lf 11745419407) (lf 51682885648406) (lf 140203773386943) (lf 11745419407)))) (node (node (node (lf 1204359) (lf 132503030849681) (lf 136354476007638) (lf 3277077)) (node (lf 1543675923) (lf 12819341499) (lf 53332622835744) (lf 3187075)) (node (lf 999903581619536014) (lf 56630687948871) (lf 13429788193594314162220) (lf 123159664394326)) (node (lf 26391030824968) (lf 7583965261) (lf 1859795) (lf 26391030824968))) (node (node (lf 11074183301) (lf 12282388627) (lf 16980336853) (lf 3260709)) (node (lf 46732801187861) (lf 1135011022429913244) (lf 59380406452260) (lf 1736788)) (node (lf 55528894341157) (lf 5369282568) (lf 62129856897103) (lf 138553901154406)) (node (lf 7315267629) (lf 1008921229322190992) (lf 8523833403) (lf 7315267629))) (node (node (lf 13355901063) (lf 1499191) (lf 1135026967093543068) (lf 3350935)) (node (lf 1252030384766599174) (lf 140200551833775) (lf 131407277777095) (lf 126454307012636)) (node (lf 1026915284316102788) (lf 15906513101) (lf 140203773452495) (lf 1026915284316102788)) (node (lf 7449485359) (lf 46734747664404) (lf 139105067180221) (lf 7449485359))) (node (node (lf 95118293049477) (lf 855785096552530086) (lf 140202833862871) (lf 3277151)) (node (lf 18143888236565) (lf 55531042086981) (lf 136905372803301) (lf 116560447045686)) (node (lf 127005875314855) (lf 4058707078566841466894) (lf 1085498367919587536) (lf 127005875314855)) (node (lf 8781505959783715618958) (lf 119311441748167) (lf 140203706269886) (lf 8781505959783715618958)))) (node (node (node (lf 2483101701) (lf 132503030800529) (lf 8255168603) (lf 3211543)) (node (lf 3422740499) (lf 16845889723) (lf 15101272225) (lf 1179664)) (node (lf 6509830173) (lf 127008023109831) (lf 132507057823917) (lf 139652339056726)) (node (lf 8560118005452542083208) (lf 6510223377) (lf 2039929) (lf 8560118005452542083208))) (node (node (lf 1105927) (lf 3557179412) (lf 16980386005) (lf 3227943)) (node (lf 99516339626131) (lf 4228341815) (lf 1062977070778040484) (lf 1884262)) (node (lf 10773348927599370608644) (lf 745551) (lf 69826438291535) (lf 139654083887216)) (node (lf 11879686285) (lf 5704933395) (lf 16980599003) (lf 11879686285))) (node (node (lf 1140924423) (lf 34638307581975) (lf 53332690001999) (lf 3342661)) (node (lf 118209782145171) (lf 4228259873) (lf 131407143297191) (lf 100066832859176)) (node (lf 56628003282983) (lf 13758931085) (lf 1080995317645164718) (lf 56628003282983)) (node (lf 4228243471) (lf 14564368581) (lf 2089087) (lf 4228243471))) (node (node (lf 13892722831) (lf 855784546461073558) (lf 17114603743) (lf 3162467)) (node (lf 6936696433977169445004) (lf 125908377247941) (lf 1080992019110461608) (lf 126456051843126)) (node (lf 127005875298439) (lf 14027448463) (lf 1085498367650955440) (lf 127005875298439)) (node (lf 7583703087) (lf 122609976533143) (lf 3195139) (lf 7583703087)))) (node (node (node (lf 4630814725) (lf 3959857203) (lf 1794259) (lf 3178785)) (node (lf 14161240211) (lf 103916399665309) (lf 194620404039779) (lf 125353990062096)) (node (lf 15100813469) (lf 117661570228358) (lf 139104127590605) (lf 138553498501216)) (node (lf 483375) (lf 132506252353743) (lf 16711876792) (lf 483375))) (node (node (lf 4764917767) (lf 103916265447589) (lf 16980385949) (lf 3195179)) (node (lf 117108525670533) (lf 8523341871) (lf 1892455) (lf 2080894)) (node (lf 99517145063557) (lf 1794255) (lf 13503584177088541343790) (lf 99517145063557)) (node (lf 15906218149) (lf 14698586323) (lf 16846119099) (lf 15906218149))) (node (node (lf 9740061023700435124228) (lf 34088551759894) (lf 69825364418639) (lf 3195211)) (node (lf 118209782145159) (lf 4161142816) (lf 1071984270166769830) (lf 131952670539816)) (node (lf 56628540203047) (lf 5436465223) (lf 62129856946257) (lf 56628540203047)) (node (lf 12819243183) (lf 972894631594852500) (lf 69827176415294) (lf 12819243183))) (node (node (lf 26940249612297) (lf 136901614280873) (lf 140202699579599) (lf 3178861)) (node (lf 12819062935) (lf 125358017388676) (lf 68727060930661) (lf 117661971955796)) (node (lf 1035927981531652230) (lf 16040845519) (lf 1007667) (lf 1035927981531652230)) (node (lf 7583703085) (lf 999917878962077846) (lf 3260675) (lf 7583703085))))) (node (node (node (node (lf 141838207991812) (lf 91882494582086001678942224) (lf 136904298930389) (lf 3211529)) (node (lf 7674638256168252850312) (lf 4228341787) (lf 53332689952801) (lf 3285391)) (node (lf 999887088542466190) (lf 6912925767) (lf 68726792429645) (lf 136353669906516)) (node (lf 26391030841380) (lf 7583965263) (lf 2056419) (lf 26391030841380))) (node (node (lf 10000375941) (lf 12550840499) (lf 15101288661) (lf 3178789)) (node (lf 46732801122323) (lf 139100905971869) (lf 59380406698052) (lf 1376296)) (node (lf 55528357437477) (lf 5436383241) (lf 1135037413527748780) (lf 139653278580836)) (node (lf 12483674284) (lf 132505178579089) (lf 8389615707) (lf 12483674284))) (node (node (lf 11208351879) (lf 828761849185206420) (lf 1135030266031145164) (lf 3178801)) (node (lf 1237015) (lf 140200551866551) (lf 56631426072614) (lf 117658213859356)) (node (lf 125905692565637) (lf 7315497029) (lf 140203907735759) (lf 125905692565637)) (node (lf 1433647) (lf 1744981) (lf 1024122) (lf 1433647))) (node (node (lf 95117487743109) (lf 105015777091735) (lf 140202833862875) (lf 3211601)) (node (lf 14698111123) (lf 6778691653) (lf 136905372803303) (lf 126455917625396)) (node (lf 100617059377319) (lf 5302181903) (lf 62129655382064) (lf 100617059377319)) (node (lf 16040452263) (lf 47834259308566) (lf 140204511707358) (lf 16040452263)))) (node (node (node (lf 9798992004) (lf 97318390276241) (lf 136354476007636) (lf 3293461)) (node (lf 1812111379) (lf 16845873339) (lf 6510215200) (lf 3219847)) (node (lf 999903581216882830) (lf 56630151012359) (lf 13429788191944442740780) (lf 125358687682646)) (node (lf 101716705222823) (lf 62128917192781) (lf 1859763) (lf 101716705222823))) (node (node (lf 13221666949) (lf 1482805) (lf 14698586269) (lf 3309861)) (node (lf 46732801122309) (lf 1135011022429847708) (lf 130307766132901) (lf 1753174)) (node (lf 55528894275589) (lf 5369266184) (lf 62129856897071) (lf 139653412798566)) (node (lf 7315234853) (lf 1728595) (lf 8255135803) (lf 7315234853))) (node (node (lf 13356032135) (lf 34638307680295) (lf 1826911) (lf 3178821)) (node (lf 1252047976952643590) (lf 17114325175) (lf 131407277777063) (lf 131951865233436)) (node (lf 1368103) (lf 14027432077) (lf 140203773452463) (lf 1368103)) (node (lf 4228243495) (lf 5704810516) (lf 16980598973) (lf 4228243495))) (node (node (lf 918828892453707908) (lf 855785096552530070) (lf 15101321431) (lf 3293535)) (node (lf 103914386186389) (lf 46734412128261) (lf 132506789388457) (lf 117659958689846)) (node (lf 127004935774343) (lf 14027448519) (lf 1085498367919587504) (lf 127004935774343)) (node (lf 1450033) (lf 122610110881991) (lf 1148555359906676926) (lf 1450033)))) (node (node (node (lf 4630585349) (lf 1080961229026328744) (lf 6376087579) (lf 3227927)) (node (lf 10134659219) (lf 12550824091) (lf 1013431976446263456) (lf 85771570872336)) (node (lf 6509830161) (lf 118211393151111) (lf 139104396091597) (lf 125359358771296)) (node (lf 8560118009301034107016) (lf 7583965201) (lf 136904835801273) (lf 8560118009301034107016))) (node (node (lf 1543577607) (lf 29140413874196) (lf 15101239453) (lf 3309863)) (node (lf 117108525670547) (lf 8523341883) (lf 1044961022799544484) (lf 1966192)) (node (lf 99517413531813) (lf 181425459019852) (lf 69826438291503) (lf 139654620758136)) (node (lf 15906250925) (lf 6107619411) (lf 16980598971) (lf 15906250925))) (node (node (lf 2751537159) (lf 34088551858214) (lf 69825498701911) (lf 3211591)) (node (lf 12282159239) (lf 507952) (lf 1071984270166999238) (lf 123156577386536)) (node (lf 30239321546759) (lf 1941709) (lf 1144046262788145326) (lf 30239321546759)) (node (lf 7449600047) (lf 14564368533) (lf 69826438225983) (lf 7449600047))) (node (node (lf 11745222791) (lf 101717107974313) (lf 140202699612375) (lf 3228003)) (node (lf 12819112087) (lf 125907840311429) (lf 1117020816129425576) (lf 131953610063926)) (node (lf 819750800968704134) (lf 14966972615) (lf 1085497268139327664) (lf 819750800968704134)) (node (lf 3288703017) (lf 999917878962176198) (lf 3219847) (lf 3288703017)))) (node (node (node (lf 9463472261) (lf 3557187603) (lf 2056411) (lf 3211553)) (node (lf 7748434236364146507923) (lf 139100906021045) (lf 15504023779) (lf 131951059927056)) (node (lf 15100813457) (lf 126457663250566) (lf 139104127590573) (lf 139653010145376)) (node (lf 163831125229612) (lf 123709085573265) (lf 136904768684216) (lf 163831125229612))) (node (node (lf 4765048839) (lf 103916265447573) (lf 16980287693) (lf 3244331)) (node (lf 117110136348821) (lf 69823216705591) (lf 56631493189671) (lf 92369446043676)) (node (lf 125906229469349) (lf 14631420108) (lf 13503584176538181550126) (lf 125906229469349)) (node (lf 12684992653) (lf 14295916691) (lf 1144052860663316666) (lf 12684992653))) (node (node (lf 92918464454791) (lf 105015777091763) (lf 12913153249393756520526) (lf 3244363)) (node (lf 1270064574820999186) (lf 393248) (lf 1071983720075411622) (lf 139649252048936)) (node (lf 56628540137479) (lf 6376005711) (lf 62129722499121) (lf 56628540137479)) (node (lf 11879702671) (lf 1761367) (lf 69826371108926) (lf 11879702671))) (node (node (lf 6493974569610265067656) (lf 101717040857256) (lf 14967038159) (lf 3244397)) (node (lf 12819062927) (lf 1630279) (lf 62129722662989) (lf 123159530176596)) (node (lf 1384489) (lf 16040714383) (lf 811091) (lf 1384489)) (node (lf 3288670225) (lf 999917328870719638) (lf 3293443) (lf 3288670225))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x92a39dc30707c5 0x1cf605d81430546 0x92a39fc22504dd 0x17723a0c0bb027a) (w 0xec41f247438b4a 0x1d1e2bd83c88e8b 0xb9c25647498b86 0x15ec2ee474b89fa)) (q (w 0x1d3e23e83f68e9b 0x1d46263858104b5 0x176a3a9c58f09b1 0x16242f347558a56) (w 0x1d662be82588eaf 0xf2a3adc21b04b1 0x2d407a475d8762 0x126c261475f81c2))) (q (q (w 0x1d8e1d883e28ec3 0x19723b2c54903d9 0xb440d347678d1e 0x1dae16782728ed3) (w 0x9ba3b6c57f0955 0x1aac35e876f859e 0x1dce23783f88ee3 0x1dd61f1857b0bb1)) (q (w 0x17723bbc5b30ba5 0x5bc02847798576 0x186e347861a8ef7 0x95a066c6150199) (w 0x8da0e8c1d503a2 0x12041fe41d58436 0x190c33886608efb 0x9c23bfc19f066e)))) (q (q (q (w 0x8a4122478182d6 0x3a3c2c0b90f07 0xdac3ba47878172 0x180c322436786ce) (w 0x1604255436b833e 0x185e34586168c8b 0x10bc3bac441067d 0x1e2e0d881a68f13)) (q (w 0x9123c6c16d09b9 0x59c139478f854e 0xb1e16381a68f23 0x17723c9c27d0b35) (w 0x164413847958b56 0x1e66218833e8f2f 0x67a3cdc5830799 0xd4419f46438c86))) (q (q (w 0x1e3e112878e8f3b 0x8e23c3c0c10f0d 0x44416f479f8256 0x1e8e2d285c68f43) (w 0x1e9635482790d55 0xb723d3c5a30b8d 0xaec12b47a98576 0x1eb609582328f57)) (q (w 0x164a3d7c201030d 0x160c11a47b18b7a 0x1ed622b83e28f67 0x115c3dbc3930919) (w 0x1eee04b800e8f73 0x1ef619b87670d09 0x95a3dfc123030d 0x1f0e2f787c18566))))) (q (q (q (q (w 0x115c3d5857d0ef1 0x1f1e26885988f8b 0x7bc3d0c7a10219 0x8043d047c98aea) (w 0x99435387c90d6e 0x1f14355826904f6 0x86c12b47a1829e 0x9f43e5c6a90f93)) (q (w 0x9940f186ab02ee 0x1e8435e85ed0566 0x16cc2f347a1829e 0x1f3e02d86948f9b) (w 0x18fc3e8c68b0bf1 0x6f429247d3800e 0x69a3eac4b3096e 0x4ac0c347d7854a))) (q (q (w 0x1f5e14f87d68fb3 0x197a3edc2e10651 0x1f4619b80070fa2 0x1c2fa85f70199) (w 0x17de12186a8819b 0x3a3eec4fd0acd 0x86c11947df81a2 0x1f8e345865e8fc3)) (q (w 0x1f9625385790b89 0x91a3f3c5790951 0x8042b347e9844a 0xddc3d0859a8fd7) (w 0x1abc18e837b06de 0x134402787c70806 0xb9c1e447a189aa 0x12ca3f6c6b30f8f)))) (q (q (q (w 0xb8417386b30a3a 0x1fc628e84b48fdf 0x96a3f9c2bb0f91 0x160412b47f58436) (w 0xa8415481a68fef 0x1e6622287988543 0xe4c3fcc115091d 0x1ff609584aa8ff7)) (q (w 0x434083829305a5 0x1806301860085a7 0x129a301c229013d 0x20061e487ff8afe) (w 0x69a401c4fb0b85 0x91c12282c50372 0x3a402c2250e7e 0x164a403c0bb016a))) (q (q (w 0x2d43c148098456 0x202e11581a68f07 0x1aea406c0bb0f1d 0x16942e1480f8f46) (w 0x204e1c984889023 0x164a40ac14f0fe5 0x2b41e548178b6a 0x206e20485989033)) (q (w 0x1e841ef84d1090a 0x207e10082d6903b 0x13ec2b788218d6e 0x208e15d85a50b86) (w 0xf22087c421021d 0xcfc3f787ab0b06 0x15f412b47ef821e 0x208c3f786ba904b)))))) (q (q (q (q (q (w 0x5dc0f281e303b6 0x1e9413c827d0d4e 0x1354027814f0d52 0xc543d086ad09a6) (w 0x1abc2cc83ef07e2 0x2054268859b103a 0x80416f47ef8d7a 0x209e2e186ba9047)) (q (w 0xd3427d833f0b6a 0x20a62d185750ade 0x1adc41481ef05bd 0x5b435384d51046) (w 0x166c1308593062a 0x1abc268859907da 0x16fa414c4d3103a 0x4243cc80e501c6))) (q (q (w 0x20a408881150d4a 0x1aac13282610b26 0xfb41f883ef0fde 0x134c26885990b36) (w 0xfb640e86af062a 0x179a269c57b0b8d 0x121420483ef0f4e 0x166426a87a107da)) (q (w 0x9f435447ef89a2 0x113c3b186ae903b 0x16cc2cc85e707de 0x1fbc35d482985fe) (w 0x1e8435683ed1052 0x123a1f6c4d509a2 0x146c19f47a18726 0x1fbe2ba856f06de)))) (q (q (q (w 0x20a62ba81b70ad9 0x20ae2f683ef0b31 0x149a416c4030b31 0xc72293c56d1052) (w 0x69a417c5ed06ee 0x8040c548318b76 0x20d61c9832c9067 0xfe241bc5050b89)) (q (w 0xb9c1e7483988f2 0x20f61c1848e9077 0x17e62fd85f9000d 0x10222fdc0e30211) (w 0x1ec241fc3c7090a 0xdac34447b18782 0x210e17386f29083 0x9ba422c3470b85))) (q (q (w 0x211e0b8880b9016 0x90a424c0a1079d 0x5a40d3484b844a 0x1f4e3e9819e909b) (w 0x1fa2427c1451095 0x18fc0cf485184f2 0x197e32f83368c7f 0x214e151829d034d)) (q (w 0xca242ac4d30791 0x148425a485785ce 0x216e016824490b3 0x91242ec02300c5) (w 0x1a40e2485f8372 0x218e13c884a90c3 0x1cfa432c0e30535 0x147c25a486784f2))))) (q (q (q (q (w 0x21ae17083cc90d3 0x21b63d5857d0bb9 0x17c62f985f1000d 0x17ba2f9c0c707d1) (w 0x113c245486f859e 0x21ce2d985e890e3 0x75c29d82b71081 0x12da43ac5d90bba)) (q (w 0xa3c157487785f2 0x4ac0c448798382 0x21f6034808490f7 0x8d443fc57d0b8d) (w 0x220e10c826e9103 0x164a442c2130109 0x27a443c3bf045a 0x2de05b888981c2))) (q (q (w 0xc72445c2c90bdd 0xec440c488d905a 0x22460568234911f 0xfe2449c4fd0b85) (w 0xa5c2c948958776 0x7fc16f42978532 0xcdc3b386688533 0x222a231c4630ecf)) (q (w 0x79403d488b8b76 0xb6e10282da80f7 0xac244bc1b9055d 0x1de2156c2ad0346) (w 0x226622b82b18b4a 0x78c415c82b105d 0x1aaa417c04f02ee 0xddc2f682b30f96)))) (q (q (q (w 0x1f2e027814f063a 0x1f2a44dc4750bcd 0x1354268882f0f26 0x20be20285988f97) (w 0xfb426887cb0d62 0x1f2c132882a8f97 0x166c26a84d1009e 0x9e42cd47cb89a2)) (q (w 0x1f2e3e586bc9057 0x15ba44ec3bb07b9 0x167a44fc575069a 0x15fc26148a18806) (w 0x1672452c3e71147 0x6c412148a7880a 0x22a60db85d30b16 0x1762455c073010d))) (q (q (w 0x101c2ce48ad8a56 0x22c6273859a915f 0x138c459c49f09b5 0x22de2a781a6916b) (w 0x218a45cc46b07ed 0xfda42dc22510b6 0xfea45dc3c108ca 0xf3245ec0d50786)) (q (w 0x17aa45fc2e70eda 0x126c26248c188ea 0x13402782709187 0x231e1bc8556918b) (w 0x232629a85370efd 0x1362465c57f098d 0x78c0bd48cd893e 0x233e2c8879704de))))))) (q (q (q (q (q (q (w 0x130a468c52b1185 0x16942ec48d38af2 0x235e1ce849691ab 0x23661ce846b092d) (w 0x12b246dc2ff09bd 0x31c13848dd89fa 0xa3444b48df829e 0x9b244bc247048a)) (q (w 0x232c1f348e182e2 0x239618383e891c7 0x92a44ac4011129 0x5da473c0210046) (w 0x9ae0f1826b0096 0xf9a474c5110ba5 0x7743c548eb860e 0x23b629588d48f17))) (q (q (w 0x90a477c5870bd1 0x163c12348f18b1e 0x1806300800691e7 0x9c247ac05b065d) (w 0xc1c26448f782ea 0x23ee039810c91f3 0xaba163c2cd058d 0x52412348fd834a)) (q (w 0x24060f3826c91ff 0x240e2d982cd0bd2 0x89439f81e304e1 0x241e2db81a7120b) (w 0x9ca42fc85f048d 0x158a484c14f0566 0x14a42f7490b8a56 0x8040ff869e921b)))) (q (q (q (w 0x243e14785928d3f 0x131a488c3970acd 0x245618389138936 0x201248bc1b1042d) (w 0x240c3eb4805920a 0x11c03f4903844a 0x2406249198086 0x12c136491b801a)) (q (w 0x247e24f84d6923b 0x20c2490c5a50bb5 0x248e2f685eb0a92 0x1f8e19b87e30ca1) (w 0x150444587691245 0x249e2c384b8924b 0x20c40d382c90bd5 0x24ae17387249253))) (q (q (w 0x24b601481bb0299 0x21e203dc04700f5 0x9e442d48798b9a 0x22a615288a890b7) (w 0x1a1b3c45d06cd 0x17d400345ff8bfe 0x1e2fe80068beb 0x67a2fec63b033d)) (q (w 0x19040cf463b8c7a 0x18f632d8336833f 0xcda320c65d066d 0x198c19b465b8cc2) (w 0x197633b849c866f 0x1272330c67b0939 0x19d424e46638cf2 0x19d634985b0893b))))) (q (q (q (q (w 0x184a2d8c6910b61 0x1a342fe46138d1a 0x18f6346863c8bfb 0x18a224ec68d0939) (w 0x1a3c2fa46298d1e 0x18ee347863a8beb 0x182a320c68f0c81 0x1a2c315460b8d16)) (q (w 0x18d634586348c57 0x1972328c68b0ca1 0x1a1c316465d8d16 0x1e34380068c5b) (w 0x183a0cfc687033d 0x19c4311460f8ce2 0x194e33886528c47 0x17fa337c6710cdd))) (q (q (w 0x19c432d45ff8ce2 0x18c632686308cb7 0x184231cc64d0c71 0x193431246118c9a) (w 0x193642382728c4b 0x19c62e484fb0971 0x191609586450465 0x19de10f821d0fa5)) (q (w 0x91c42f80230299 0x19ee0b684da8cf3 0x1a1e28983a30ad9 0x16ec42f82af0489) (w 0x86c11a468b8b16 0x1a3e18386e68d1b 0x894348c13d048d 0x1e5c0b5800e8d27)))) (q (q (q (w 0x224c2be87ac908f 0x37448c8270925f 0x24ce29485da9263 0x90a49ac4810f99) (w 0xecc3e84243805a 0xe4c1974937876a 0x92c09184aa9273 0xf3c1e480a10afe)) (q (w 0x24f63cd82349277 0x1f4a49fc4030b39 0x17aa4a0c15502b6 0x53c0c349438b66) (w 0x1e562298794928b 0xe261c4838f066d 0x21924a3c1591185 0x9540c54865844e))) (q (q (w 0xf0c069809e9293 0x2d407082291297 0x196c340850e929b 0x25461118258929f) (w 0x250a4a9c4530915 0xd5c29149558902 0x256623b833e92af 0x256e29484810bdd)) (q (w 0x131a4aec1b10299 0x14ac261495f82b2 0x55c12d49618936 0x2596034807e92c7) (w 0xe3c247496780e2 0x25ae2d2889292d3 0x3a4b6c5a90b8d 0x176a4b7c0d301b2)))))) (q (q (q (q (q (w 0xa024b8c1cb039a 0x25ce1258249044a 0x143631e867d0a19 0x20944b84975835a) (w 0x1992412c1cb0392 0xb3c4a146658c7a 0x25e62c084c692ef 0x3744bdc0d5001d)) (q (w 0x72c0e4825c92fb 0x141c176880092ff 0x260e01e84c69303 0x230e0e681c91185) (w 0x26161b183690985 0x17aa4c1c03b1305 0x16cc16789878902 0x15d62a085749313))) (q (q (w 0x17724c5c36b0d05 0x260a2eec2b70b5a 0x1424256498d8936 0x12341b085d8931f) (w 0x14242e2499188b2 0x265615b82d89327 0x37a4cbc031001d 0x1f9c4c940df8c36)) (q (w 0x640c4461b8a12 0x266e0d685c89333 0xff24cec0db04e9 0x176a4cfc2ff089e) (w 0x151c3e649a18b5a 0x269628c87769347 0xe8404249a7854a 0xc541c049a980ea)))) (q (q (q (w 0x11fc03a83a10a86 0x1a5c22186a09357 0xd0c1a287488d2f 0x196c340850a8d43) (w 0x26b6344853a8d03 0x9ae2f7826b07fd 0x26be0f881f70c85 0x26c62a2817109b1)) (q (w 0x17ba161c64b0585 0xb1c2f5464b8b0e 0xffa4d9c5b3134e 0x17743bf49b58776) (w 0x26e61d983c8936f 0x131a4ddc49b0955 0x56424d894706ca 0x26fe17f83fc937b))) (q (q (w 0xd4417e49c1818e 0x2c05c89c387ba 0x271e2db85d2938b 0x250c3e681e91251) (w 0x216c0a649c9934e 0x174a0a6c2791096 0x272e0d387d70a32 0x27361ee82e10655)) (q (w 0xf224c7c127131d 0x49c256476d8eda 0x54e0a9818a895b 0x13623cec79d07b9) (w 0x139c2a085e70b0e 0x179c2c384d6939f 0x273c2a083ed13a3 0xb4449149cf89ce))))) (q (q (q (q (w 0x2756151885313a7 0x275e22c84530cb5 0x276622c84530cbd 0x158a4edc0db0edd) (w 0x13ec40049dd8a7e 0xde42f749df8eee 0x278e1b783aa93c3 0x91a1c8c391091d)) (q (w 0xbfc1ff49e58b16 0x163426d49e7818e 0x24b407a49e987fe 0x90c122492d8492) (w 0x27ae0f485548487 0x1dda4f6c9430f9a 0xf0c00749ef86ae 0x149e2a3852693e3))) (q (q (w 0x27ce10680730109 0x27d62a482d10bd1 0x53613c89030299 0x912470c2cb11c1) (w 0x1fa4fbc0bf10a6 0x6f443149f980e2 0x16cc481814d0ba6 0xf6c124414d84f2)) (q (w 0x27ee46182dc87b7 0x27f61728507094d 0x27fe108820b034d 0x1232500c49b1309) (w 0x5f40c94a03930a 0xae40ae8256940b 0x28260af825a940f 0x282e1b0835d0985)))) (q (q (q (w 0x1a1429e4a039406 0x21c00f8084941b 0x7ee0fd82de941f 0xfda508c4fb0b91) (w 0x6bc0984a1388ee 0x17bc29484c4942b 0x285e2e385a30af2 0x135c3e5c7cb09b1)) (q (w 0xde418f4a198baa 0x1232266c4cd1437 0x7c0374a1d872a 0x122a00fc085010e) (w 0x14ac2b04a1f822a 0x288e22783e29443 0xcaa266c4cd0bcd 0x13f42e44a2585ce))) (q (q (w 0x28a627d84a6944f 0x130a515c3990acd 0x177a516c52d0606 0x1a40444a2f8a56) (w 0x232e465873a9463 0x28ce28a81450969 0xfb626b83ed09b1 0x166a51ac49f0969)) (q (w 0x127c2594a3789da 0x28ee27d8a3989c6 0x28f603981db00fd 0x3a480c1e91201) (w 0x29060688a3f81ae 0x219a521c3bb07f5 0x5ea48ec225123a 0x53c1394a458096)))))))) (q (q (q (q (q (q (q (w 0x138c24f83ec948f 0x292e271859a9493 0xdb2526c5310bb1 0x14c4180836786ce) (w 0x4c4315865e86db 0x294619c8448949f 0x126c529c2e70955 0x295e0ed817a94ab)) (q (w 0x23fa427c2a3109d 0x3745214a598176 0x297606b827094b7 0x12a23ffc7ff0799) (w 0x266c16f4a5f8936 0x104e20983ca94c3 0x2922531c49f0b25 0x15242f64a658a52))) (q (q (w 0x17b40f5810c94cf 0x29ae2a085e694d3 0x151c536c4710bd9 0x29c60de814a94df) (w 0x17b2539c4750bd9 0x29de2a38a758906 0x230253cc5b313e9 0xfea53dc5b305a2)) (q (w 0xfe21fdc3f906ee 0x10143b94a7d8806 0x2a061a883dc94ff 0xb72541c5290985) (w 0x139c2cc4a8583fe 0x2a2615d85da950f 0x125a545c4e30b31 0x1341fc4a8d823e)))) (q (q (q (w 0xc5c1fe4a8f87ee 0x100c5474a9181b2 0x3641ff4a938776 0x2a5e28884b4952b) (w 0x2a6610d82bb04b1 0x12d254dc5871431 0x27ac2f54a9d847a 0x5643e24a9f8bce)) (q (w 0x2a8618b83fe8f8b 0x271a551c589151d 0x7742b949c78a22 0x2a9e0e18524954b) (w 0xb5a554c49f096d 0xdcc2f64aab8576 0x11d45464aad86e2 0x8141cb8564951b))) (q (q (w 0x2ac60e08524955f 0x167a559c3c1151d 0x8042b24ab589d6 0x22255cc529156f) (w 0x23a255dc3a700d6 0xb6255ec5b3054e 0xc7c1fb4abf822a 0x2b0e55685729583)) (q (w 0x20e2562c13f1469 0xb3c13a48398782 0x2b2615982d6958f 0xc7a565c1d30a79) (w 0x5b41384acd809e 0x2b462948872959f 0x52a4d1c4711345 0x9dc1224ad38376))))) (q (q (q (q (w 0x9dc09f87e895ab 0x2b661ec84b695af 0x149e19c839d0a4d 0x20c442982c910c9) (w 0x84c1068865834e 0xfe418d89f095b7 0x1c43bd49f187fa 0x2343e9477b8636)) (q (w 0x95c503825b056a 0x2b7e1d883e695bb 0x1dfa570c54109b9 0x1662571c2bf0582) (w 0xc40a54ae5880e 0x2ba625981b915cf 0x130c26381d302c1 0x19ee24f867a95d7))) (q (q (w 0x170a576c4fd094d 0x2bc3004aef8a06 0xb444c34af1814e 0x70c0424af38b66) (w 0xefc05c86028387 0xa4e14980e895eb 0x8d257bc2c710e5 0xf0450946778cee)) (q (w 0x2be619084889427 0x19ea57dc5210971 0x258c099467b89ca 0x18fc2ff862b0196) (w 0x6bc2e44afd8c86 0x7ac1bf855495ff 0x2bfe57f82329603 0x32c12d803f07cd)))) (q (q (q (w 0x2c161d888ea9607 0x1e02348c0c10d21 0x5c4466478181ba 0x2c1e0a28868919b) (w 0x2552140c17f0501 0x15044394b098566 0x1dee02f877a9617 0x17b2586c3470651)) (q (w 0x1592587c529089e 0xd4c17d4b118726 0x2c562c483fe9627 0x16241fc4b178bde) (w 0x169422b85d89633 0x2c761ca848e9637 0xc723dec7bd0a79 0x150450c4b1f86f2))) (q (q (w 0x2c8e13d859e9643 0x2c82592c3d51471 0xdcc2ac4b2189ce 0xbea593c56f0aee) (w 0x168c2f54b298062 0x2a9e1ac8aa69657 0x29f248ec2791239 0x9dc3494a7d8776)) (q (w 0x1dee06c877a965b 0x186a345c5b30d15 0x11741b6461b8356 0x27161df89c486db) (w 0x7521b6c38706d9 0x126c3fe4b2f8256 0x2cc609782368ffb 0x166a599c3b10f8d)))))) (q (q (q (q (q (w 0x13cc2cd4b3584f6 0x2ce62508592966f 0x2ca259dc2790b39 0x2cf625a8b2986a2) (w 0x131259fc4f31669 0x12c417e47f78fee 0xc1c26142fd8062 0x164a5a0c49b0963)) (q (w 0x10e419f4b438b66 0xf2a5a3c429168b 0x19a42304b498afe 0x13fc2534b4b8c82) (w 0xffa5a6c57f05ca 0x88c12d4b4f8782 0x21141e44b518192 0x17c430480b096a7))) (q (q (w 0x1d8c1af832c96ab 0x6ac09a47638602 0x2d66313813496af 0x224a5adc54f0bdd) (w 0x22dc26f47e78fce 0x3240658b54916f 0x2d7e23683fe96bb 0x2d860e481d30ac9)) (q (w 0x253a526c57b1499 0x2d8e2b08565035a 0x33a56ac22515a9 0x2d9612c82570076) (w 0x176a5b3c11f020d 0x11743bf47598eb2 0xe7c19f4b6988b6 0x13c459143a5874a)))) (q (q (q (w 0x1ae420186ae9647 0x17fc31b816296d7 0x16545b586ac96db 0x5b427284d896df) (w 0x2bc419b4b71893e 0x2dd62ac857096e7 0x2dde09985ff0c5d 0x58631f863502c1)) (q (w 0x2de61c283010651 0x2dee12d85810989 0x2df61e180d507f1 0x8cc11a801916ed) (w 0xc24578866096ef 0x67c1614b7f860e 0x2e0609682328587 0x136a5c1c2771095))) (q (q (w 0x2d525c2c16f0636 0x114432f4b87811a 0x73429d4b8988aa 0x2e3616385ee9717) (w 0x2945c7c2e30fa1 0xec43ae83c90156 0x1a425c8c3090602 0x4ac3a5469184ee)) (q (w 0x236e0a788da8e97 0x13625c9c0450639 0xc6c54a4b9589c2 0x2e5e0ac87c8952b) (w 0x2b025ccc5a50ea9 0x13225cdca930776 0x14143bf49bf937e 0x2e7e0ac818a973b))))) (q (q (q (q (w 0x29161368a4504dd 0x17ca5d0c3070651 0x17ce26f827505fe 0x158a5d1c02f05f5) (w 0x2b9c2594ba589fa 0x3241f24ae7896a 0x2ea6202831c974f 0x12c25d5c79707f1)) (q (w 0x8941364bad8af2 0x2ec61f0825c975f 0x2c425d9c0190261 0x1d3439d4bb58a56) (w 0x87410f8940976f 0x5644bc87aa9283 0x1966300865892f3 0x232a5dcc2e70ff9))) (q (q (w 0x32c47148cb860e 0x18ac31f4bbb8622 0x2efe2d385c2977b 0x21b25e0c2cf1181) (w 0x29c0664bc3889e 0x25e45d8886c978b 0x8ca5d8c1590576 0x14bc3bf4bc78246)) (q (w 0x2f2e15d8b989793 0x2f3639d857f0961 0xf32024c049063d 0x48c25c4bcf85ce) (w 0x12ac50a84a697a3 0x2f4e10e8232942b 0x176622c85350bb1 0xf8a5eac2e71371)))) (q (q (q (w 0x2f5e18383b708b6 0xe6a5ecc5ff135d 0x34405b46658cca 0x244a05bc3bf045a) (w 0x123a5edc15b0622 0xadc4d04bdd8716 0x2f860e9836a97bf 0x17e25f1c14f04d9)) (q (w 0x17125f2c63f02ae 0x12941194be78b52 0x2fae13b873e97d3 0x2bb25f6c04d0639) (w 0xb5a5f7c49b05ce 0x6b42b04bf183fa 0x18ec3194bf38aca 0x2fde15982d897eb))) (q (q (w 0x22525facbf502c5 0xadc3214bf981b6 0x2ff64eb8bfb857a 0x2d4a5ffc8d30ea9) (w 0x2c17d4c018762 0x6340928bfa9807 0x30160ff805b05ae 0x22b4603c5790989)) (q (w 0x5644654c098a56 0x3036228877e9817 0x17e2607c2b50efd 0xad431f4c118196) (w 0xb5c0c087c89827 0x57e0af8bba982b 0x2eee0e781d70989 0x1e5b280070c31))))))) (q (q (q (q (q (q (w 0x222230cc02505f5 0x4ac3f04c17845a 0x24ee173893a9833 0x206260dc1171509) (w 0xffa60ec8910b06 0x2bc2fc4c1f808a 0xda41af85649843 0xf8c01e8b869847)) (q (w 0x25da612c3b10e8a 0x30a635d8c2788ea 0x2b7a615c36307cd 0x56c188818b006e) (w 0x11c0f2817a8623 0xd9446a4047821a 0x30b61d88bce95bf 0x2c2a617c2cf0bd9))) (q (q (w 0x2e2c4d04c31859e 0x2e2e31f8bfb08ba 0x592619c5a70b8d 0x30d60c4818d0392) (w 0x1bea61bc03f0311 0x1bcc36186f7157a 0x62c0cc81649873 0x59661a8b57026a)) (q (w 0x5920ccc5b10b09 0x17d42ff86330c5e 0x30ee17183368b63 0xec41f3836308b6) (w 0x6245ab818a987b 0x31061028566987f 0x1baa621c9af05bd 0x1b8437486e3184e)))) (q (q (q (w 0x16946008336988b 0x8e2600c45b08ba 0x10f435d4c47825a 0x1ac4625c6a51893) (w 0x313e61386aa989b 0x31462a782d110e5 0x1984313863902c9 0xc043e8449d893a)) (q (w 0x24245174c5385d2 0x5d426d49099812 0x266600989989813 0x315600980190319) (w 0x315e1ae83650ac1 0x31661f1803d0199 0x177415d89af05ad 0x6c04685ff18b2))) (q (q (w 0xec41f1803d0792 0x8e262cc75d0e8a 0x2bc5e24c5b824a 0x31760d6818c978b) (w 0x16c600d82e70b61 0x1a3e25c849f0d1d 0x30d619183071869 0x1d7462fc03d1789)) (q (w 0x31863a283b107c6 0xf22631c07100a1 0x30966128c658036 0x1384633c541123d) (w 0xc1c32d866298d3 0x196c0cc4c6b8602 0x1b320ccc30118d6 0x23a425c849f0542))))) (q (q (q (q (w 0x10f43674c6b8a22 0xc8c2d84c6d8e36 0xec41e485b1860e 0x31c604680cc98df) (w 0xf43ae808d18dd 0x31843a283b107c6 0x5440e881d898c3 0x16bc57e89af0572)) (q (w 0xf242c282e318a6 0xc1c29c875d16fe 0x1a242ff83b10602 0x494095821b0c02) (w 0x31be0ac8adc8a73 0x752639c5d10971 0x252263ac0af0252 0x8041e482d70646))) (q (q (w 0x32c63a83b10a72 0x1f2229cc7e10192 0xd1c2e441838306 0x1c8423a89249293) (w 0x1f5a63bc7270e46 0x23a4288868f14f2 0x31e624f8c728d1f 0xc8c61f825505ad)) (q (w 0x31ee2ff862f0792 0x16144d785af18a5 0xc8c1718c3f04a6 0x198c63d862f0792) (w 0x316429c85ff060e 0x1d1406480cb07c6 0x2e4229cc3b118c2 0x2ccc29c45af9866)))) (q (q (q (w 0x2e462be85c28a73 0xec43ae8c650a71 0xec457c83e28a73 0x309257cc3b10792) (w 0x25dc3794c258762 0x318601b832c98b3 0x314e171830918a5 0x14a42a484c318d5)) (q (w 0xe0c25c85730932 0x62419681ef0246 0x33401d80370316 0x319628885b307c2) (w 0x161431982311869 0x2dfc18484150bea 0xec463283e718a6 0x2b417080a7015e))) (q (q (w 0x2dfe05686b318da 0xec46328c5307cd 0x114462c86b705c2 0x113c1d883c916fe) (w 0x1aec05380af015a 0x2dfe35e85390eba 0x30da62cc9770de1 0xb9c3224c378072)) (q (w 0xec01b818898cb 0x2dfa61bcc3707ce 0x30141cd4b7f98ca 0x199c6298057065a) (w 0xcdc32d864115e2 0x7fc08c439b814e 0x4945fd82d705b2 0xf24171839a8ccf)))))) (q (q (q (q (q (w 0x115c22d845d0796 0xe6e1d88b7f0a72 0x2dfe0f881f71715 0x159a33fc5f90cfd) (w 0x313c35e4b8b868e 0x301462c871e980b 0x2b4e0148ad28e3f 0x1c7e35d844f0e3d)) (q (w 0x2e2e1c48b8b066d 0x121c2b38347129d 0x2bc461b812505be 0xf2c1008c231716) (w 0xec41e484510762 0x2adc2eb82d69717 0x199c61b45d78402 0xcdc32d862515e2))) (q (q (w 0xf2422d85d70686 0xf2c0568b8b0e3e 0x14e41d882011846 0xe6e1d887c70736) (w 0xcb22ebc0c907cd 0xd8c1af82b50306 0x105433984610cea 0x31bc33085850cce)) (q (w 0x2bc405687e1024a 0x29c2f8861d0bfe 0xec410d8b030d1a 0xa2433a418398ea) (w 0x1f2426486610b0a 0x60c29c42898436 0xb8c1e441838736 0x29c2fc8b890c3b)))) (q (q (q (w 0x86c5818c750d1a 0x15042f446258762 0x14e431281828ccf 0x60e1cd8c190736) (w 0xe6e19b8c230a15 0x1dfc02b89af02a5 0x7c42fe41538cb6 0xec285818b0cfa)) (q (w 0xda41f38ab7006e 0x54e0a9836306be 0x18cc0668c3507cd 0xec41188c370bea) (w 0xec41e480a7015e 0xd1c1cd42318eba 0x26bc6198aff0b92 0x2e521cdc68312da))) (q (q (w 0xe6a312c49f0a82 0x29c0578af10bfe 0x54a118c75d0462 0x25b461985c9068e) (w 0x30dc09281538762 0x14e40c183b10462 0xc2402b832a8463 0xec411883c88ceb)) (q (w 0x1322118c3b10f8e 0xe6c1e4471f82b2 0x1a340538af10bfe 0x2c0c63a81830a72) (w 0x1eb411883b10436 0x5920c1c2310436 0x5961f388eb0646 0x7fc118c11305bd))))) (q (q (q (q (w 0xd7c63083e68737 0xec1f34b8b86c6 0x18bc1848057187e 0x2e560008b8b0cb6) (w 0x234317863702c9 0x3342d883e682cb 0x1bda2d8c01b0762 0x1aec62289771392)) (q (w 0xacc4604c358d7a 0x16cc35882d7188b 0x113c61a82010d7a 0x5942d84c358d76) (w 0x6c1718b950cb6 0x117422d81658762 0x31661d883c8989f 0x60c29c8c35189e))) (q (q (w 0x11540b24c358eba 0x30d41d883c908a2 0x30d60c185390eba 0x12ca627c54f0f99) (w 0x31b62888c6b89c2 0xcba4a8c0c912a1 0xe461f4c6f8026 0x17d4065815707ce)) (q (w 0x147c0a54c7b8c52 0x31fe0c186a898fb 0x1a3c1248c790e51 0x6340d48c770246) (w 0x5444d78643103e 0x30fc10c8221049e 0x17fc33086270b0a 0xb8405086010be2)))) (q (q (q (w 0x2542347c5b30036 0xc242d9868f188a 0x1a3e19183b111d6 0x159c0c684fb17a1) (w 0x31b439a4bd18402 0x1cbc393849f17a2 0x1c6c4d38924987f 0x1c5c38c849f17a2)) (q (w 0x23ac1918c3f0d1e 0x113c1d883e10642 0x17b2190c41505c2 0x131c29485810f82) (w 0x24a2347c1590e3e 0x12ec24f84f913ea 0x6a42e88c770972 0x61c09181350492))) (q (q (w 0x94c12889af103e 0x19842c282190442 0xb8405085950d1e 0x17c431385ff0c02) (w 0x9462d9801b011a 0x14744d787bf0971 0x112424f822104a6 0x1a3c33087190b0a)) (q (w 0x113c1e382510e2e 0x17fc30082e10a72 0x2340c18b5d01d6 0x6c1d883e70196) (w 0x104420a83210d7a 0x2d2a128c1830a72 0x94629c825105c6 0x9441ad8b470d61))))))))) (q (q (q (q (q (q (q (q (w 0x94663f8c350eba 0xf22129c35f0651 0x1802128c3b104a2 0x254461e825d02ae) (w 0x2dfc16b43218576 0x32c40f85f90bfe 0x6c63d86850642 0x2ec415d89510762)) (q (w 0x1d741d883218792 0x1efc12886ba8f7f 0x94629c8183186a 0x1c7a3dfc49f18d5) (w 0xd0c24747c1860e 0x2d543008115066e 0x6bc09a4b7f8036 0x30d46198164826b))) (q (q (w 0xec429c81831716 0x1614191849c9717 0x16c4046809107ce 0x105400d81830762) (w 0x2e2c0c1853902ca 0x12746388c2a893b 0xec400d85391716 0x2e2e31286b4893b)) (q (w 0x1844475808d0161 0x2d5a5e8c01b066e 0x183461b83110c5a 0x60c1d880b116aa) (w 0x183606b82728623 0x114422a818302c9 0x5961d883c90a72 0x4545bf8a6102a5)))) (q (q (q (w 0x114422a8183014a 0x54e1d883c90a72 0x254412e815716fd 0x63409a85c882af) (w 0x196c31589af0646 0x25b422884551712 0x54c5ae83e71292 0xec41e4801b02ca)) (q (w 0x16c20a9c1830a72 0x30cc2e48347172a 0x14e41d880a50792 0x23447541658306) (w 0x6c0b2849d0622 0x61a0b2c3b10792 0x26bc09a82d704aa 0x17c42ff83e70c4e))) (q (q (w 0x15f42308b0306c6 0x30cc2e385c90cd2 0x294055896d18f6 0x54c0c185390762) (w 0xd1c5a5431182ca 0xd8c0a98c330b92 0xf2400d8b5d07ce 0xec40b283110306)) (q (w 0xc840b241538a72 0x60c29c83b102a6 0x190a0a9c3b10796 0x2e545bf41658572) (w 0xf2c1e48343014a 0x60c1d88115091e 0x94429c845108aa 0x662188c17f02a6))))) (q (q (q (q (w 0xf9c22b8c530122 0x6c5ae8157056a 0xec41e583c90622 0x94429c845108aa) (w 0x5fc0a98c350306 0x2ccc1d883c905c6 0x55e01b818a82a7 0x60e5c689010fad)) (q (w 0x1a9a0ccc19f0cd9 0x2c0c5b9419f82a6 0xf243ae821b05da 0xcfa128c3b10d52) (w 0x86c58143118856 0x94e1b182528643 0x12d2191c32115e1 0xd0e277813b0a2a))) (q (q (w 0x19c202ac0550659 0x2bfc5bb449d85c2 0x4ec28a84ba8a73 0x284425d45b189de) (w 0xcc419984608c5b 0x19a61688a668667 0x25fa191c3b10645 0x254416e85f90196)) (q (w 0x2984321466d8572 0x29c10d85388ce3 0x1aec12886a90642 0x114422a81530d56) (w 0x19c2128c3b10eba 0x2f1c25d467192da 0x17242e384fb0afa 0x19b633686709423)))) (q (q (q (w 0x2d4415c8bd102c5 0x18d4058800512a2 0x114422a8b890c16 0xca058c1150036) (w 0x72c16c460b80ca 0x1be2338c67105be 0x2c43364b038b92 0x2e2432d86bb0d56)) (q (w 0xf2400d845108aa 0x25241e4466d8762 0x15f41194b558762 0x2dce2e386ba96af) (w 0x8bc3368b550d75 0x946128875d02a6 0x2caa336c277033d 0x113c35e8b73059e))) (q (q (w 0x1743b1425184a2 0x17fc30286710226 0x2345ae80cb0be2 0x54c302c36307ce) (w 0x1d8e6198b4a8ce3 0xec41e4801b0ce1 0x94435587630eba 0xec41e482e3045e)) (q (w 0x2aa62728aa88ce3 0x1bd2338c6710d75 0xda425d84c309ca 0x12945a586f306c6) (w 0x15f42bc82330246 0x2c0c27d85c71866 0x9440a986d50dc2 0xec433883c905c2)))))) (q (q (q (q (q (w 0x8cc2528b769607 0xc8410d85c915fe 0xec41e483cb014e 0x54c1d886049657) (w 0x54c5818b2b0ec6 0xf2c1e4801b04a2 0xb5a302cb550762 0x1d8e1198b770356)) (q (w 0x24ac251828904aa 0x2d2c1b1836907ce 0x86c19981530762 0x12fc0b142898ce6) (w 0xf8412c825b0572 0x464488853c8667 0x6bc12a82df0992 0x8cc5bb87630356))) (q (q (w 0x128c3318a070436 0x161419983e71256 0x18dc1448335082a 0x1a242fc85ff0c42) (w 0x29c19183210436 0x181437c86e9015a 0xf2400d825102a6 0xa261d886710796)) (q (w 0x2840cf8ad70fd9 0xa2614483b10eba 0x1aa42be8be90b91 0xec414483c916e6) (w 0x12ec27286b48667 0xd8c1b481230986 0x17245a584fb0466 0x1aa4359857d0af2)))) (q (q (q (w 0xf24170825116e6 0xccc0cf82890762 0x9461d883c91292 0x946128841516e5) (w 0x1aea144cb570b8d 0x15345a2425184a2 0xb542b343338f9a 0x2c410c834704b2)) (q (w 0x1a945ae82a70492 0x54c3d08115090e 0x1acc09f8251045e 0x6c050819f1666) (w 0xec435583c90796 0x13bc28884ba8163 0xec462983c8866b 0x12fe47586b4882b))) (q (q (w 0xf8420a84110666 0xec435e8251089e 0x154c49446058d62 0x10e428f833f0f9a) (w 0x250a310c5b30ba6 0x188431bc7d705a2 0x17e433584610822 0x113c30283e70196)) (q (w 0x29435e86b10036 0xcd435b80b1189a 0x1acc09f83c905c2 0x9442e0819f1666) (w 0x10461d886ab0796 0x7f4065867f0a1d 0xda461183e70ac2 0x1044198836306be))))) (q (q (q (q (w 0x1adc0588c4d014a 0xf2400d82e1066a 0x1aac359813f0796 0x67c12885c10762) (w 0x217c0c140b19666 0x16cc3ae80a115aa 0x19b4112819f0d7a 0x2c6128844f0162)) (q (w 0x60e065830907cd 0x30ea184c2d114d1 0x115422886a90646 0xec41e586ab0792) (w 0x1a9405686a88647 0x1ac4208c43d066b 0x2c41e5832308c3 0x2d6a058c2510762))) (q (q (w 0xc24494432385a2 0x188622789768c0b 0x1c6c36485470f31 0x2c431082508cc7) (w 0xad416c40b18d7a 0x19ae063876e84a3 0x1fa338c11d0669 0x189c099467380e6)) (q (w 0x1ba660286ba8cff 0x69a38dc13f1705 0x2baa488c2cb058a 0x2c457c492b8936) (w 0x2bae1bc85e694d3 0x230257ccc5f07c5 0x201c3524b038b16 0xf2c2d78c249657)))) (q (q (q (w 0x16be05883b107c6 0x10a419983070d69 0xf8c2d786bb08ea 0x29a405886b10762) (w 0x11ec241833e8667 0x29a653486b08b5f 0x8d41e6821f18a5 0x10525a2cc330762)) (q (w 0x2f145a244159866 0x1ba45344b45807a 0x2c43a283e3168a 0xf8a374c3330762) (w 0x1ba406483b1082a 0x1a9462480b10e8a 0xccc534821b1122 0x8442b740b18dd2))) (q (q (w 0x1592199c4e90a82 0x2c435e44158a5e 0x1ba61128ace8163 0x2544534c1cf02c5) (w 0xa6c0d34acf96a2 0x1f5c4888790968b 0x2d560e981628f23 0x19042fa82ef0791)) (q (w 0x74c01f81630c66 0xf9c3ac825d0982 0xba45c74b5b8762 0xf341c68c6e96bb) (w 0x17d434482ef0a76 0x58c31986390c82 0x16ac1b284c103a6 0x1de406485df10da))))))) (q (q (q (q (q (q (w 0xf8c01e81530576 0xbbe05887450762 0x2b5442f8a410f21 0x1a4c007453b965a) (w 0x1aac06b80d1033e 0x12fa349c6ab0cda 0x1a4c355866d0dd2 0x1aea25fc3b1033e)) (q (w 0x24aa29dc2250a76 0x18e435986b5131a 0xf8405881531802 0x12fc06386e915ae) (w 0x14ec0cf86ab0cda 0x12fe0cf86ab0cda 0x117422d815316b5 0x54e05882bb12a2))) (q (q (w 0x116c1d88b5d0791 0x32c15d895108ba 0x54e25f81530162 0x54e0a980a10eb9) (w 0x1ba225fc5330bb5 0xc1c35586b50cda 0xec41f180c7033e 0x54c17781530e8a)) (q (w 0x6bc11941538d52 0x24442fd81a6833f 0x1a4e3d180b08cdb 0x1aec208c4110eb9) (w 0x54c11786930d62 0x1d12058c0b108ae 0xec41e580b115f2 0x2d542ef415382a6)))) (q (q (q (w 0x2c417746938f92 0x231c26c40b182a6 0xbbe278859e82a7 0x1de625d8aa70065) (w 0x24323c8c0b10d71 0x1f5c44b492b889e 0xb3c35e4897848a 0x1b603680f4931b)) (q (w 0x21a2553c4eb0b35 0x151426c4af98276 0x2c7608b8b1c96ab 0x259a5adc473067d) (w 0xd4417d496780be 0x2e0e0648b5c96ff 0x168231bc6370495 0x153c50c45a189e6))) (q (q (w 0x2c4c25a4b8d89d6 0x148c3bb4b8f896e 0x289c3944b9593de 0x126c57686b6978b) (w 0x2cdc35d82e7178a 0x2bb63c886b3154e 0x25825e2caa70d69 0x124431b4961860e)) (q (w 0x2cdc35b89610d7a 0xf345e280a10b3a 0xb9c1d88a550246 0x2e8231bc791178a) (w 0xb9c35886b70726 0x10242d08ab50d6a 0x1e441ef83c70c6e 0x2c4a31bc6b315da))))) (q (q (q (q (w 0x295625b84b5005e 0x1e4431b84f10f25 0x2bb615e87428c6f 0x2e724b3c20f12cd) (w 0x18dc3544b138a06 0x10ac21d833e8c6f 0x18dc13e86b8966f 0xd842b146378162)) (q (w 0x154c2f74b9d8ace 0x2f1e17d87d4978b 0x24a231bc6370d51 0x15343e649d393a6) (w 0x224c2bc84a697a3 0x1af25f4c4fd05ce 0x300635b88930b4a 0xc72602c52909b9))) (q (q (w 0x2c042f74c258a9a 0x32c3b14c2b821a 0x29c355821b0576 0x30ee00e893c986b) (w 0x1acc61ec2e710a9 0x3116462800e987f 0x142a1f0c3e1098d 0xb8451d498b9316)) (q (w 0x312622b873a9477 0x17ea629c3a305f5 0xb2c13a45fb8592 0x31ae3d186bc98bf) (w 0x149e21d85270621 0xf9c35a82ff18cd 0x945024c6791d6 0x145417d83330012)))) (q (q (q (w 0x24a44ff85b10276 0x319a199c3090bf6 0xf1c2938333018e 0x2064352843b09e6) (w 0x1e441d88637167e 0x1a92199cc6b08ea 0x18dc1d88819023a 0x2cd2199c6bb0666)) (q (w 0x300435945b189e2 0x17ee3c885b10666 0x1adc35985a31125 0x1e442d882cf1182) (w 0x30d22d8c3330bf6 0x1af43558a9912d6 0x1a3431b817f0d6e 0x14e22fdc6370d56))) (q (q (w 0x86c0bf8b050196 0xc4229cc637014e 0x153409d84b50a42 0x127c5c68a191252) (w 0x13c423a85390d6a 0x1adc3c88be90d66 0xec431b88190d4a 0x17ec355821b046a)) (q (w 0x1aec19985b10c6e 0xcce13d8aa68623 0x1acc20484f10b31 0x30f41ef83c70a73) (w 0xc4635d83110f22 0x15922d8c2ff1809 0x45c16d45fb8732 0x18cc15d869285b7)))))) (q (q (q (q (q (w 0x32c0bf80af0bea 0x1cec31b87450192 0x2ef409946938762 0x281631486068e8b) (w 0x2a9e15a82b90fa5 0x592515c2051455 0x147c3bb4165856a 0x8ac5aa81a6966b)) (q (w 0x2e3648882750b1e 0x1ac4600c43d0d49 0xc4461ac0ad180b 0x1ad2633c63708ae) (w 0x1a4c39d86ab0666 0x1d7463387910762 0x319e05686d28d27 0x147c09d886b0975))) (q (q (w 0x29ec23a892909e2 0x2ccc61a86b10d66 0x14e2435c3b10d7a 0x12141ef83c71666) (w 0x1e4431b869310d6 0x120c49443118622 0x174c3cc85190a73 0x1a4e2d989f50542)) (q (w 0x174c3cc851f0a71 0xbea29cc5b30542 0x292c38b486b8012 0x154419f4a7b8e32) (w 0x2e5a636c1a7186b 0xdfc1694c6f8576 0x130a169c55106fa 0xdf44a14c778b02)))) (q (q (q (w 0x24a263cc5b30bd2 0x250c16887d7166a 0x31ee03b81a6966b 0x31f62598c7d096d) (w 0x136a63fc54f09b1 0x213463f415382a6 0x15140d34c7f834e 0x320e16481a69903)) (q (w 0x321628c81b30add 0x15ba455c20d1155 0x152457b4c8783b6 0x15b2644c2a10552) (w 0x79c6434c8b8a96 0x323615d82d8990f 0x2bda647c5af12ed 0x244452345698ad2))) (q (q (w 0x6c42bb4a47830e 0x12d2648cae7096a 0x16c2649cae70362 0x14642b445b1829e) (w 0x1c9c5dc872e8ad3 0x1da616487688e4f 0x1aa464acc650d65 0x161c59e84b2992f)) (q (w 0x2cf6276851111d2 0x206c21e83350795 0xf1c27683b107be 0x326e488810c9933) (w 0x325a64ec24d0f49 0x325e35c86a71932 0x85a64cc4e11469 0x77e044808103be))))) (q (q (q (q (w 0x2e5a326c9110c99 0x204c35b4c9f8566 0x1ddc28f87229943 0x24a436782a90f8e) (w 0x1cd44a182d11032 0x1f32651c44f0762 0x328c1c986bd1572 0x1b62650cca1089e)) (q (w 0xa843bb851f1666 0x1f344a181e91252 0x223c35f8813089e 0x328665086dd0dbe) (w 0xaaa651c21b1121 0x11843ae42ab851a 0x312435a44619942 0x317e0b88c5e9943))) (q (q (w 0x1aca63ec2fb18f9 0x10245458b339666 0x1ac2652c3df078e 0x118465283b11942) (w 0x15c41a44118822 0x325c20886a888c3 0x325e2a788cc8823 0x8ca5e4c52d1791)) (q (w 0x104435c4ca1824a 0x27421183c4994b 0x8ac404829b013b 0x108e02b818a8537) (w 0x1a425a7c477169d 0x9dc3744691844a 0x272624089c88dd3 0x14ea5cdc4031735)))) (q (q (q (w 0x1534169453b84ee 0x2b3e0028ace85a7 0x259a653c2a70f05 0x5d452e49678236) (w 0xcfc3eb89ee94bb 0x32ae16489ca9953 0x2442656c4751669 0x2a744744caf828a)) (q (w 0xdbc26b4a9d8a22 0xe3402c87d09963 0x115c53285de8fa3 0x32ce15d882094cb) (w 0x1bda65ac2fb0975 0x162c13a4cb7946e 0x244447d866c9973 0xca43e8832a91f7))) (q (q (w 0x31446558b0a8fa3 0x210429f4c518b66 0x210607281088a7f 0x1af465dc4570915) (w 0x32fe08a86a4997b 0x9e43c786b1197a 0x29943f64cbd8142 0x1aac3e282bb0d6a)) (q (w 0x32f41d886a70d7a 0x1ae43ae84110d62 0xf1c276881a94cb 0xcfc2418b349037) (w 0x208a59ac431088a 0x2cd435286b7022a 0x32941ef8b331036 0x206e35c86a714ca)))))))) (q (q (q (q (q (q (q (w 0x299624182d11789 0x286240dc81b0d61 0x2cd624f84e30a9a 0x1adc183852b1149) (w 0x28dc27180c70d6a 0x1aac13c882b100a 0xcfa5e2c0a10d7a 0x10a421c84931916)) (q (w 0x2cf427687d70b32 0x1a9c15d88210a22 0x1d741e38bc50d7a 0x208659984111036) (w 0x10444108cad1665 0x2b436644119036 0x208605686ca9037 0x1d52208c4110d71))) (q (q (w 0xc442084b33980e 0x7f40fa836a8823 0x32962a8831c978b 0x32f64d382c71615) (w 0x1ed443685b10bbd 0xd2417d45b188ae 0x104605884109983 0x3262661c58f04dd)) (q (w 0x2dda574c49f15d2 0x194c0b24cc58336 0x33260638a98998f 0xcfa444c3bf1111) (w 0x33362168ccb887e 0x333e1c985290ac9 0xacc4414cd18402 0x16cc4388a6a9107)))) (q (q (q (w 0x335641186b699a7 0x335e08a84430d49 0x12fa66cc171034d 0xe9404044bf857a) (w 0x43266dc0e501f6 0x11ce2398cdd80ea 0x337e28e82f50971 0xb5a670c4350d61)) (q (w 0x220e10082351106 0x10d43564ce38d6e 0x1ac4673c41119cb 0x7760ee81a699d3) (w 0x336a675c1fd17f5 0xb7a66dc065023a 0x9d2675c2d919d6 0x8d2676c2c70456))) (q (q (w 0x6ac16f4cef843a 0xe4c3f54cf18472 0x115c3a685b099e7 0x33d617a833e8b63) (w 0xbca652cca509b5 0x49457e464f8c9e 0x33d267bc21b0256 0x120c3e64cf98a9a)) (q (w 0x11ec2418cca99f7 0x33fe2d98cfd94d6 0x15608c839700a9 0x34062f886090165) (w 0x1a9420884430d59 0x1af46748457143e 0x2e9e1dc8ba699d3 0x340463883b907c9))))) (q (q (q (q (w 0x340e3fc86a487cb 0xe4c20886ad0886 0x341635b8ce70d62 0xacc683cabf0d49) (w 0x1ac46828b0b0d26 0x1a62349cce919ce 0x14234cc201040a 0x14618c84df06fe)) (q (w 0x258a673c0710101 0xdac4d649638196 0x1d960398764935b 0x1444574c4e115d1) (w 0xf6e1ed84b89a0b 0x69c684c2c914ed 0x269c2d78669199a 0x34361de85929a17))) (q (q (w 0xdc428c81b30ae5 0xcfc2a38cfa86e3 0x245267dc43f085a 0x23a2687c26d029e) (w 0xf542594d118b0e 0x2a1c2888b249a27 0x3456216833e964b 0x15ca68bccfb0d79)) (q (w 0xdc43e64d1986fa 0x29aa1b8c54715ee 0x314438c4d1b88ce 0x347e0ac89149a3b) (w 0x151c57b86f11a3a 0xcfc36b8717134e 0x19a236bc43f085a 0x237c48a4af78906)))) (q (q (q (w 0x1cea46fc30707d2 0x2c3c4524d1d876e 0x1a7c3e7818c9a43 0x34962768ae49a47) (w 0xb1a693c47117a1 0x1b5c3714d299052 0x33341558aac8daf 0x32142e8856d0886)) (q (w 0x2bdc64142ab845e 0x146466686e394ee 0x2d0429482ab0eee 0x232c1598b0e8557) (w 0xc1c0ac8b970e3e 0x165427b82ab0db2 0x261429e42ab897a 0x2d0439d868502aa))) (q (q (w 0x24400d85f5122a 0x1ff43d682390b06 0x126c2ea812b17b6 0xb3c5688b408123) (w 0x156c04886d50db3 0x24464786f28123 0x1b6a048c43f0556 0x16cc67e82ab8f5a)) (q (w 0x1c842d78a6a930b 0x10fc2d9821b130a 0xcfc1b88776930b 0x2d0c25483bd09f6) (w 0x1bd409582190b02 0x10fc25086db0556 0x26bc61b85fe8557 0x160c10e821f0036)))))) (q (q (q (q (q (w 0x4ac3d686450472 0xdc461886d486e3 0xaac58582b305ae 0x1b2a155c091130a) (w 0x1c846698443022a 0x24604882ab0e2e 0x1a1432084511a39 0x4545018bdd0a7a)) (q (w 0x2d04221815d0d7e 0x32aa155c49b122a 0xaaa1b8c5ed0cd2 0xaae2ea855b1a3e) (w 0x10b44e58d09067d 0x16cc37385af0cd2 0xaac365ccff087e 0xaac68586e48557))) (q (q (w 0x1b6437042ab887e 0x16cc2d783708db3 0xdc42948b4086e3 0x1b5c155843f0db2) (w 0xdc604886cb0122 0xb1c2168c79067d 0xdc437986e5134e 0x10fc04886d70556)) (q (w 0x1cec12a874c8123 0x33a2155c8cb11ca 0x4a411940918122 0x83400f4371819a) (w 0x7c416e45af8342 0x32ea36bc2b90d97 0x25dc36146d9997e 0x333436984830da6)))) (q (q (q (w 0x2bdc65546db8886 0x14f2370c5b314ee 0x1b963428947137a 0x1b2a370c6e11999) (w 0x6fc00f46cb857a 0x2fdc53b401f810a 0x1b7c66686bf022a 0x151c35e40858886)) (q (w 0x7bc1c18573067e 0x29da0dfc2df091e 0x333436686db193e 0x6fa35fc4430da6) (w 0x341404286bf022a 0x8bc21f842d0a22 0x2143bb86bc810b 0x21622186d90a22))) (q (q (w 0xb640f782b31585 0x1bac19f854705be 0x152c3eb41bf8a22 0x7bc41e85728d7f) (w 0xcfc35f86d985be 0x10fc2168511037e 0x1b8436041bf810a 0x1afe22181150da6)) (q (w 0x5140d3854b0db1 0x162c19f86eb07b6 0x23a44e387770b0e 0x10b428886bf037e) (w 0x7a0dfc085087e 0x1f5c03c83a1041a 0x45c3608ccd0d2e 0x170465d8111022a))))) (q (q (q (q (w 0x69a00fc43f0886 0xe8403a81450b5e 0x1b04666869707b6 0x32ec0888115022e) (w 0x23a44e385870b16 0x10fc04281bf003e 0x24428885c10886 0x1e610681a6803f)) (q (w 0x1b5200fc01f0d61 0xe3c4bb877f056a 0x72c36e86df03fa 0x113c5fb85ea810b) (w 0x3402048c5b30916 0x15ec39d41bf974e 0x7c35b438f915a 0x1144042848e87b7))) (q (q (w 0xb643db844f08aa 0x1ee41ed801f05be 0x7e66b83db1046 0x1ac2042c1d70585) (w 0x7f40b2401f803e 0x158a1edc2df05b2 0xe1424645af921a 0x12b628084ac8d2f)) (q (w 0x13e235fc1f705bd 0x48c25c84bb093e 0x159c0c682e109f6 0x80e101805b11ea) (w 0x7a360c4510915 0x1ef4258401f890a 0x1cec0ae857f076e 0x6468046d39196)))) (q (q (q (w 0x1b4e1c286d28dab 0x304236cc65b07b5 0x74c50646db8192 0x1b765a089150c82) (w 0xcb4194801705e5 0x1b8615a863a8dbf 0x1b9e36f86511711 0x181c2fa83b90bad)) (q (w 0xca4196801700ba 0x137a2ebc30702be 0x25a436c46eb8b0e 0xe2c1c986d28e2f) (w 0x175400f817f0bae 0x1a4c04886b5022e 0x1b4c24385d68da7 0x1a4c04881170d6a))) (q (q (w 0x1ad200fc01f02fe 0xf8c26080918d26 0xaec436874d0bbe 0x7e00f86bd08ae) (w 0x1af400f86210d55 0x7e66b848b08ae 0x1aac35a8d1f0d65 0x44416c46218d4e)) (q (w 0x1ef61d1833e8da7 0x7e21a801f0d61 0x2822436c0d704e9 0x59431f85ff0db6) (w 0x95426448ad856a 0x87466248f5914a 0x25de1008aaa921b 0x21b24c2cac904e9))))))) (q (q (q (q (q (q (w 0x9dc5d7486d82ea 0x23468049af82da 0x283617c84b8937b 0x7840c94ac38292) (w 0xb7c1db897483c3 0x25d608a8c4906b6 0x1ae2564c457071d 0x335c4114ad1803e)) (q (w 0x33ec3538af78d6e 0x17f43234b0f8d62 0x25d419f4647840e 0x110c216843f0d4a) (w 0x4ac52f84ab05ca 0x170435986bd0936 0x25d635386b50ab6 0x1af45d3cac90d6d))) (q (q (w 0x2c3c35889750d6a 0x237a4bac4350d52 0x1f143d286ab044a 0x1ac43598d1708ae) (w 0x25d411786a715a2 0x25d4415862091bf 0x188646f8ad109ea 0x1ad246fc385136d)) (q (w 0x188634984350c42 0x32c5b6812f0465 0x86c3e4895104b2 0x13541bc8554825f) (w 0x162465c83ff03ce 0x111a2aac5eb0bda 0x3d41a584930842 0x8042b144218112)))) (q (q (q (w 0x124e0958a52888f 0x148a4bac0c111fd 0x27bc25781bd0ad2 0x20ac48188630eee) (w 0xeec20083f6895f 0xacc22785de8a47 0x247a2b4c2731756 0xc7c1ff491f8a86)) (q (w 0x2db606d826e961f 0x61a3d9c7b30795 0x5445f24bab802a 0x2f6e1a3850a975f) (w 0x282c1af857f07c5 0xfc4462831c97cb 0x136426d82710a86 0x135c027817687e3))) (q (q (w 0xba41e648c589b2 0x304600f86ac879b 0x1282618c04f04e9 0x132e1fb85930996) (w 0x2b9a61bc3790ae5 0x137a624c4b50376 0x137a641c49f19b2 0xdbc19f4c858b1a)) (q (w 0x116429885de991f 0x32ae18a84d6993f 0x13f45bb4cbb8a9a 0x11b44a14b778a0a) (w 0x127c27184d6998b 0x31a4027862499a7 0x6fe0df83e4809f 0xf0c11680d5013d))))) (q (q (q (q (w 0xf964bf82dc813f 0x25fe37784110dd9 0x143a101c3970405 0x12da287c36b0d06) (w 0x169c5894cd989c6 0xd245ba4ce98b52 0x7c37f4b758672 0x15fc5e74cfd8822)) (q (w 0x11f44ac4bcf8926 0x297c0d6818699ff 0x113c4654d01824e 0x342626485290bda) (w 0x1b7a685c5111931 0x117a2afc4fd0abe 0x11b43e647678ece 0x282c18183289a2f))) (q (q (w 0x250600d89409417 0x23a2695c51d0971 0x2bc00348e98b66 0x1dfa003c21b014e) (w 0x19241034d2d86c6 0xdec1bf8b16840f 0x29c6104649821a 0x308618585f8962f)) (q (w 0x2c3a697c3b50795 0x17ac2f685890a8e 0x34c61b7831e961f 0x1d22699c2bf1341) (w 0x215269ac2e30a06 0x11b444a449d893a 0x1f9627e87e4912b 0x2b1a69bc4d30795)))) (q (q (q (w 0x36c47d4d3981b6 0x135c0f385569a77 0x100c1ee41e789b6 0x34fe03480f49a7b) (w 0x350641b812d16ad 0x350e1c984510911 0xf9a232c465151d 0x109419f4d458af6)) (q (w 0x351e24f83150b26 0x25cc25b84e11561 0x2b5c17c81491586 0x21e425c4ad7893e) (w 0xefc14b4879847a 0x16e46864d4995ea 0x14c41c38ab69a1b 0x170c2bd87c69a97))) (q (q (w 0x2244056879a9a9b 0x126c5dd89fa9a9f 0x2a0417e83dc93f7 0x354643f87ac85fb) (w 0x247a14cc1170531 0x6f45934d53862a 0x1fd20d8c1a10362 0xdd403f4b2782b2)) (q (w 0x144c25943758112 0x2c426abc4ed1aab 0xeec69e4d598402 0xc40168d3c9ab7) (w 0xdf41fe402d8776 0xc5445c4d3d86f2 0x35760d682de9173 0x1dca6afc5050b91)))))) (q (q (q (q (q (w 0x127c66c47738776 0x182e17c860a99b3 0x334a6b0c1ab0471 0x19123e5c49f0f96) (w 0x1a842474cd385c2 0x1b2c4eb86429ac7 0xce419e844a9acb 0x29ce2948a728897)) (q (w 0x3a6b3c61f0231 0x25bc4f84d6981a6 0x30e00480c292df 0x140448581ab14bd) (w 0x35ae18d8a5a93e3 0xa5a477c8ef07d9 0x8845d74d6d813a 0x35c61c985609adf))) (q (q (w 0x3d20fcc1f90acd 0x2acc18f4d7381c6 0x36c1ff4d759426 0x31a4027831c9aef) (w 0x35ee3ab874e9af3 0xfda6bec37306de 0x1b7a6bfc4030776 0x14ac5ff4d818ca2)) (q (w 0x260e4c18a0897ff 0x1f32504c46d13d9 0x354a6c1c54708fa 0xe41894d5389c2) (w 0x34ea6c2c329065e 0xe142444d3b8236 0x13945c24d8788b2 0x3541384b85893e)))) (q (q (q (w 0x1eec53e4d89845a 0x10cc19f47bb9526 0x35966b2848a94fb 0x252a061c00d0185) (w 0x2a7a073c22d01ce 0x35743bf494b8b72 0x2a8606c8aa09b17 0x306a6c6c42714f9)) (q (w 0x7a42ab4d8f8576 0x127c2728af89b23 0xac1aa82fa95f3 0xb9c27e87fe86ab) (w 0x364e1c3877e8fff 0x7725f2c35d17c9 0x32820d9c28d0366 0x20420eec8370afa))) (q (q (w 0xddc4f04d9589f6 0x9a430149e1863a 0x9d2301c225048a 0x5c44668d9783d2) (w 0x127c58f84da9b33 0x91258fc3c3001a 0xa36112828d04ca 0xa6c39f823d171d)) (q (w 0xefc2c4800b093e 0x136204dc09b0786 0x26404d828d163e 0x35418e409b893e) (w 0x136c26c827506f2 0x26c2c98295001a 0x2952146c49f044a 0x2e404b873f0482))))) (q (q (q (q (w 0xa3c14a828d0c06 0x127c04d8593052e 0x2e452a409b844a 0x51425a81c10492) (w 0x89424f8171034e 0x14546c8428d8136 0x69c12085e3096a 0x366413a82710b26)) (q (w 0x26c11280970132 0xa3426c84db06f2 0x7041244097893e 0x366204cc145096a) (w 0x25c04c81a701a2 0x25e112849f0136 0x9240d383c5121d 0xc7452a8515067a))) (q (q (w 0x26e0048149096a 0x155c2888b7f0965 0x136402683191b32 0x127c112817509b6) (w 0x1bfa120c097001e 0x3294466428d8162 0x295412487d702e2 0x127c12080090292)) (q (w 0xa7c0d34241844a 0xbdc04c82490a4a 0x26c25b84b514aa 0x23340ba800f0292) (w 0x89424f84d909ae 0x1f5c5a2409b812e 0x16cc2a782c7013a 0x127c58382411686)))) (q (q (q (w 0x26204ec09b044a 0x89424f814514aa 0x164c20e83c48483 0x136c0268275052a) (w 0x25c112849f02ea 0x9040d38097001e 0x164c20e833e8633 0x924292828f0a86)) (q (w 0x12dc25a8a5505ee 0x127c0d383190292 0x90404e809b044a 0x36645f684da813b) (w 0x127c04e81710aa2 0xcfa04dc09b044a 0x164c1de8cf51aaa 0xc740268275052a))) (q (q (w 0x28cc0d3822509aa 0x150c04d849f1362 0xc660a4800e813b 0x21dc007460382ea) (w 0x180e0ba8603119b 0x127c04b809d09b6 0x524466409d8136 0x180c26c48cd801e)) (q (w 0x180e04d8097093e 0x51404c83d3096d 0x231c2f182c70b26 0x136c0268d9904ea) (w 0x89424f88cd02ea 0x274301809b012e 0x25c46640998c06 0xc6c604409b893e)))))))))) (q (q (q (q (q (q (w 0xa7c2a18524813b 0xbdc12484b5067e 0x127c007802f132e 0xbc18c84b6805f) (w 0x5c412081a70f62 0x25c11284db09ae 0x127c04c809d0136 0x2d542e68524805f)) (q (w 0xf040d3859302e2 0xbdc124833f0f62 0x52425b84b514aa 0x25c1128241001e) (w 0xc5424f809d0136 0x16fa017c099005e 0xa54290851d058e 0x32bc25c40978676))) (q (q (w 0xbc27086b68133 0x9061e088168137 0x52419f82f71a55 0x15c4dc87d087a7) (w 0xcac19483870d4e 0x147404c808b05c2 0x3c06a833f04ea 0x89424f824107a6)) (q (w 0xbc26882ff09ca 0x26604d83150636 0x168c25c84fb104d 0x3c2c9814905ee) (w 0x127c13a80d507e6 0xc6c01784d1044a 0x1484488432b8132 0xbdc25c45cd8656)))) (q (q (q (w 0x99c56346038292 0xa542df8d89044a 0x180c00783c30b26 0x1344112849f0b9a) (w 0x26419d831b005e 0x107c2c940998656 0x89424f833f0782 0x2663568099062a)) (q (w 0x1aba195c4110d5d 0x180e35c85cd8162 0x1ab404c802f09c6 0x3942348b668133) (w 0x9d402687de88d3 0x8940a481451222 0xbe46398ad68f63 0xc7419c80d1001e))) (q (q (w 0x9d411f823d009a 0x89424f82cb04da 0xbc268809909c6 0xce456b87de8fa3) (w 0x9d411f804d063a 0x264271822504da 0xbc3e887d709a2 0x1f4610086a6847f)) (q (w 0x139411f82b305ae 0x1f4211fc09b005e 0x1f4604d802f09ca 0x10dc24a806f03bd) (w 0x51442e840d1a46 0x92417e8ad70246 0x1e1c1d7833906de 0x31c02683e7063a))))) (q (q (q (q (w 0x7c17f84e3044a 0x138404c823f0d4e 0x8944c2802f09ca 0x1ae43e8802f09a2) (w 0x1be357802f09c6 0x107c0efc357067d 0x1ec425c423f9586 0x9d46a382f5012e)) (q (w 0x8fc00780d515ea 0xc6c18a83bb0b26 0x127c268809900de 0x16fa037c02f044a) (w 0x25e212843f0902 0x109404b847f067d 0x35457a8d4907fe 0x8941dd859300de))) (q (q (w 0xd5c5584097893e 0x52456182490b96 0xdf42f08d908133 0x5d41ff84df04ea) (w 0x30404c423f81ba 0x26404b800e8133 0x127c1dd8593047e 0x1bc01784e1044a)) (q (w 0x5141528248812f 0x320c0b88d968133 0x8fe0378225034e 0x33d4167854d14e9) (w 0x9242df81c10972 0x109411f81450132 0x2e41128af51a92 0x320a17ec49f110e)))) (q (q (q (w 0xd5e14781a71202 0x22da17ec0d105f9 0xcf42ab441f8b76 0x16e467c44d18b7e) (w 0x3c0ba84df09a2 0xa8c0e088791586 0x6840d181450492 0xbc2708225093e)) (q (w 0x28fa0e0c2fd00de 0x8fc2df833b15ae 0x127c112859305fa 0x28fa2e5c02f09c6) (w 0x92413a85e18292 0x107c2e5828f052a 0x8942c982fd00de 0xc641244295893e))) (q (q (w 0x133c0ba8c83051e 0x1bc01781c1052a 0x127c112859305fa 0x69c2a88cca8383) (w 0x16d42db80991906 0x8942c9806f0382 0xd5c12241c1893e 0x127c2c981c110be)) (q (w 0x2ac20e0c06f044a 0xcfa14ac2af0882 0x8f425c829519be 0x92211ec3bd19ea) (w 0x24042a8823d0bc2 0x127c641823f034e 0x1bc01784e1044a 0x1ada0e0c1c105fa)))))) (q (q (w 0x9d40a786a71066 0x5241ac803300a6 0x21b40078ac309ca 0x127c27082fd044a) (w 0x2bea019c02f05ea 0xb1c436423d828a 0x5d426f82958aae 0x1bc01784e1044a)) (w 0x8f40e081a50672 0x157c49f05ea 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,25995041347460474903633926),(15,139102516093015),(22,1121514519010779269),(23,1044962122512392373),(25,4685803659364392487431489977499796),(35,69521425837986203972141206),(36,126457663250575),(39,1148550411634647175),(40,69823804943402543954854023),(42,87046828408798008286871559),(54,56825896815999337094086789),(55,1040457421360128181),(60,1085469776657350801),(61,113260906021007),(66,4649079440771954163756),(72,16979378263),(75,8523427204580276363445),(76,9335083925129450070164),(77,1040457420286369904),(78,8560329705974398378119),(79,968374535534575763),(88,8120885333),(91,117110270566547),(97,98966516703367),(102,243207025469734916),(111,1769964133459124242),(115,986406528176259219),(135,999919526551404686),(151,252570296601175567708568535080),(154,10773389486384832880644),(166,77078356174455570743861416),(169,76775645027646455489609894),(171,216195324652478471),(175,56630687752199),(176,17531416839961858464342022),(178,222105577119788),(193,47834259185671),(204,192968183365676),(207,59926940893229),(216,9372031484513433788581),(217,12819341489),(223,28412966872730374338822148),(224,571997517012169370072069275796),(225,71636529450430094686429326),(232,30239925592079),(234,30240126828564),(238,563012079385419817),(239,15906586830),(240,72241877799447149084442760),(243,76775645027646455489872070),(252,508966136889843753),(253,3020161041),(257,74962256284679070644772881),(259,119687788433222472697184272),(280,3221463057),(286,8449626711987857039533),(287,69823915529300741966889110),(288,1139534965237276850),(289,846777897163571333),(296,3959873568),(297,6375989316),(309,5172633490890096238072543470485671),(320,136351858475049),(324,8389042212),(326,1008922872884494423),(329,981889732597473426),(330,4868370110038246279078545286594695),(331,124258908332187),(332,6509895697),(333,619038331847659695132846284983),(336,139100905914525),(341,572013783833829431),(342,138551150149788),(343,571997517012254938464989118599),(344,69827377741879),(353,4648863265240792809516),(355,140200551833772),(361,8818584112558756855958),(365,62128917037073),(375,1121522215793655977),(382,8523427203478751453331),(388,1148539962515521686),(392,11342110805),(400,391858251249393671),(401,1148555359436914863),(405,16980295765),(409,136904701305001),(410,98966516178965),(411,224306412503116),(417,1085493419445690537),(426,14228693133),(435,38387453479846891496267846),(437,224854020571180),(438,69826572378191),(440,16322454144871829971550214),(442,7637744768020833730696),(452,1837530776884428881),(455,572019281996005463),(456,53331481591825),(461,2751701009),(466,123709689569425),(486,46734747271173),(489,76473007717344430653874309),(493,222108932562976),(496,3800470684180291043351),(498,279253416621113366),(502,9187550532977523703905),(504,4888635188482085977067278801715366),(509,972895731106570390),(520,16979255381),(521,52232909922324),(522,508963388110798895),(527,77078282306413384107917478),(528,343040685466027991641699281211697637982344),(529,26391030841351),(547,62129789829161),(549,138553499181212),(560,508960088904769543),(561,4649007398023202455628),(562,8302021240249378291847),(564,8302021207809422663822),(569,8301967182756507205777),(585,454917444138868777),(590,1031448570488660053),(598,508962287793840169),(599,9408979025199143248053),(600,60480052543575),(607,69827176570927),(613,619040447984397905089506459826),(614,9408965505606718382214),(616,76776087835077566113726638),(617,1024083),(646,37480832969667857997201452),(647,37480722248663321169739820),(657,1013431976379195590),(659,77078319244940828349309085),(668,1148557008569745565),(669,824258248953725052),(671,38085258954455229361668140),(682,77077876437505318000713878),(687,802222928558244474498673328177),(692,534855083523314634201018392686),(698,9408924972660920287408),(720,1121528812863422633),(727,77078245372373043128401968),(728,70126220505421030774784055),(742,14362288213),(747,3800421136335905292304),(748,572024229798355023),(750,8523595835),(760,213856219611140),(761,4827785482278566801817606686490711),(762,216055242866692),(763,846777896962129972),(764,218254266122244),(765,508967237542346769),(766,213858904293420),(767,222652312633348),(768,224851335888900),(769,16644751445),(770,1148539962314195094),(773,567040919343837847599174451333),(774,855785096552431751),(775,3318037),(776,3350805),(777,3186967),(779,3252503),(780,116561924366473),(781,68726255132717),(782,5704925261),(784,1139536064345866327),(785,3318049),(786,1148550411634647206),(788,3219749),(789,3252517),(790,1044961020786016381),(792,3350821),(794,3252519),(795,92914571714612),(796,3350823),(797,216057927548972),(798,213861052039244),(799,217707194990636),(800,216060075294796),(801,222105241501740),(802,55529901039657),(803,33852062992223840661471248),(804,77077212323189069018562710),(805,1148548762098712766),(806,1040432681274671254),(807,14315123807345938309124),(808,3252549),(809,3318085),(812,179771359150084),(813,222657145061452),(814,218259904036963),(815,217709342736460),(816,224307217989731),(817,77078356129417370681475100),(818,33853465129440271045066768),(819,1148555360108077246),(820,140203907596463),(821,1148519072331612183),(822,67102135280663800793243798),(823,3318111),(824,1013408883010084885),(825,6494042131851214160008),(826,47833319546887),(827,1955562061586669551620),(828,68915560935102388437680265),(829,1040457421293019305),(831,14315123785353289572356),(832,33853944789827131569438764),(835,8892402627798036652237),(837,9408969982265559056532),(838,3691421716),(839,9408839333338694475817),(840,959367338091946117),(841,16980435031),(843,53332622827552),(844,92368641335345),(847,131951059410985),(848,68725181653069),(863,3020234784),(864,53332421566496),(869,69822142816288),(873,1318974),(874,3099219652963989602310),(875,30239724216352),(876,4169369527510876217376),(877,1787976884513071108),(878,311994743623349231121865490508),(879,11953940565911384195142),(880,1769949291864244268),(881,140203907473580),(882,970583076095590595141503926313),(883,247617327813474943094565208134),(884,1040432131384615062),(885,1130534363857469606),(907,4169401059305471795232),(909,1031427681043259561),(911,495452588557656105),(915,76775276074692848965296169),(925,56631157776466),(926,828761848849604741),(927,855785096552554646),(928,6936804533563372576901),(929,69827377741886),(930,30225285519868054475153412),(931,8255086660),(932,68726725189700),(933,4612194980716322660393),(934,69825297276990),(935,9408812373322977894598),(936,463909248217432086),(937,1071984270166614182),(938,572024230469492798),(939,140203706269907),(940,572017629976780822),(941,34088551882774),(942,5839167508),(943,6936791011218812985484),(944,60480052568134),(945,30225433125349140077887494),(946,77077913186856835860447377),(947,3542202753600629358668),(948,17114325164),(949,1148519072331514006),(950,55531042013220),(951,1148519072331612310),(952,828760198038405174),(953,1013428677844312214),(954,119861063303325),(955,140204713017532),(956,5111761501465224958596606862622853),(957,1040449722765156487),(958,1148536666665304214),(959,3320765255823988736044),(960,7932928714643804070023),(961,846777897163399315),(962,959370087072440467),(963,117110136283270),(964,14295875741),(965,105015844151461),(966,8781695141206178586793),(967,9334881264245931221140),(968,16643711061),(969,136904768397481),(970,69825498669118),(971,950360688727212182),(972,16980230301),(973,46733808001044),(974,8043753310768959438996),(975,55528894308372),(976,7584096288),(977,1040509),(978,136901613240372),(979,2056317),(980,69822679744544),(981,69822679760934),(982,55528894382121),(983,62125158744100),(985,5704687636),(986,572010484829143110),(987,62128917299232),(988,572019281593294880),(989,9187478466036428349572),(990,1085491219885859022),(991,1085497268072390852),(992,495452589698506793),(993,77078245444448225459585062),(994,4685936918815998140457),(995,6778691666),(996,34088551882790),(997,9187550532977523728510),(998,140204713033950),(999,9664012297),(1001,2140029502323630850052),(1002,76171182117838041390874820),(1003,139100905971886),(1004,454892702644117542),(1005,13221101638),(1006,563012082606932016),(1007,100615448477828),(1008,3691421732),(1009,178676679950412),(1010,68727060865092),(1011,563012083076866084),(1012,828762948898160788),(1013,62129655382057),(1014,15301517394),(1015,72846562326915467196104877),(1016,9335097462319832735908),(1017,69822679785510),(1018,30240126844950),(1019,495452588020785190),(1020,6510215197),(1021,7584096285),(1022,463926291520200745),(1023,563012082606972948),(1024,59380406591556),(1025,15905824890),(1026,828762948898046100),(1027,99516339626118),(1028,1126024165750956215),(1029,7010591510958058078358),(1030,9334881264245931221125),(1031,2064511),(1032,8523849836),(1033,7584096350),(1034,91817744195637),(1036,46734747541533),(1037,8486204891529061244949),(1038,136901614182452),(1039,7583809577),(1040,8412417914134711410709),(1041,7583637536),(1042,69822679752751),(1044,1085498367650955437),(1045,136904768413877),(1046,136904768676053),(1047,136904768757975),(1048,140204578291884),(1049,62125158744072),(1050,62128917102600),(1051,68727664943149),(1052,120411020517526),(1053,6778691604),(1054,14026547232),(1055,119311373705301),(1056,8191340761509778399382),(1057,1026920776303419446),(1058,68727664648261),(1059,63777626210742464689619076),(1060,9999917124),(1061,846777897297813668),(1062,1040433780048076967),(1063,8449437548707872874653),(1064,1121496924677243028),(1065,103915996954781),(1066,8389304388),(1067,55531042111558),(1068,8560320698774472466596),(1069,1121499673590669445),(1070,92370050818182),(1071,828761849185280148),(1072,71333560125763489279221905),(1073,1121499673590669476),(1074,1148517422460141725),(1075,1121500773102297238),(1076,9335097462319832473764),(1077,116561924366471),(1078,1040435979809603719),(1079,1148555359906676919),(1080,14966071328),(1081,140204713033918),(1082,38387896282777701094899756),(1083,8560320698775009263749),(1085,454892702174330888),(1086,62870636653085369849487502),(1087,1024051),(1088,8389042196),(1089,55617339886205989802024980),(1090,72845455256526777146785932),(1091,1126024165952250003),(1092,7859114702455671259283),(1093,140203706269883),(1094,9187523500932721074310),(1095,47834460495901),(1096,46732801359901),(1097,68727664943205),(1098,1148541614467752086),(1099,57732997103667068974366868),(1100,572025878663061559),(1101,140204511707361),(1102,972895731307806868),(1103,1085498367650930864),(1104,1121523864994226360),(1105,60480052420678),(1106,495452589698629654),(1107,136904298913976),(1108,1139511872942645421),(1109,8892267488468502978696),(1110,2089303609785568735818189971275780),(1111,136904298897592),(1112,136905372786872),(1113,1044962122512515238),(1114,1121523316177813670),(1116,8523409190731657134287),(1117,1013430327178879174),(1118,972895730301067411),(1119,55531041751060),(1120,140204511600830),(1121,56631627227183),(1122,71939646596776408078729384),(1123,1144046262788087982),(1124,38387490413869084560539692),(1125,56631157776422),(1126,70126147164364877029589126),(1127,69521019982603231002017926),(1128,572019281996062758),(1129,67627347927110),(1130,69827377872990),(1131,8892344075504450134176),(1132,8892344072205848141984),(1133,1071983720074371111),(1134,563012082606833700),(1135,314466089898005498941044801580),(1136,1040432681274720431),(1137,463918595072901142),(1138,56631157776406),(1139,846777897163235461),(1140,1148557009375502524),(1141,56630687973398),(1142,572025879736934494),(1143,77078208550965587410927713),(1144,1022420481855627428),(1145,1022418282630906004),(1146,4058747614811174461495),(1147,8523224525002509566087),(1148,60480052453414),(1149,67102135271650004267352209),(1150,1135011021691650204),(1151,8449437547608159715461),(1153,9408978992213794414773),(1154,828762948898250902),(1155,76473819184913246393303190),(1156,55617339886213690410459230),(1157,572019282331623472),(1158,3689614556259667820550),(1160,12819292332),(1161,56631627399206),(1162,56631627538470),(1163,1080961229026295973),(1164,6494006103054195196039),(1165,116558702747783),(1166,1121500773102297223),(1167,8892375605650516467910),(1168,69827377872958),(1169,1148550411030347948),(1170,1148550411634589868),(1171,1130533264211607716),(1172,140202632134828),(1173,1148555356684542047),(1174,4624854909797813294788254985568404),(1175,563012082606710825),(1176,4361173682034490242070852326752391),(1177,131400163344446),(1178,140204713033943),(1179,3136320334185749331972),(1180,62128917086216),(1181,846777897162940501),(1182,46733808017428),(1183,136903627808952),(1184,255036504018761268568699232277),(1185,140204712902846),(1186,91812442480676),(1187,495452590638030889),(1188,8389238853),(1189,9408920467961177399502),(1190,118209647976595),(1191,37480722248671019093557292),(1192,47832917008403),(1193,69825498669088),(1194,140204712845502),(1195,131957302001836),(1196,1148540514956067020),(1197,1148555358362910831),(1198,1026918033095172228),(1199,463924642386993193),(1200,572019281996062807),(1201,391843407506776071),(1202,53199119357155448965939336),(1203,779215654804922503),(1204,62128917159968),(1205,69827377897573),(1206,1024059),(1207,1040453574210543748),(1208,69827176046639),(1209,9150431836806961201300),(1210,8449568153646822473861),(1211,69826572116009),(1212,572013782222954537),(1213,968374535333134468),(1214,118209782145156),(1215,1139528367697477686),(1216,68726255427661),(1217,463924641380319239),(1219,140204511518910),(1220,140204712845495),(1221,33853944789819433645621292),(1222,12819292286),(1223,563005483322286121),(1224,572024229395554336),(1225,68727664844845),(1226,8523309088),(1227,108312969494662),(1228,22542538678277),(1229,8389009453),(1230,968378385771675814),(1231,972895727079120967),(1232,69826370846779),(1233,1148557009375469775),(1234,1148557009375166637),(1235,1148557009375109293),(1236,8892262985418631422092),(1237,1085494518219399313),(1238,33854018585804027250196524),(1239,1040435979809628329),(1240,8892375605650314944687),(1241,9408979020803646873781),(1242,999917329072046230),(1243,38386863166017186210103340),(1244,6107603012),(1245,56631627382820),(1246,3099179117818564100100),(1247,67103352950408152362049574),(1248,999917878961037335),(1249,8412688192243149996164),(1250,1026939476591943827),(1251,1139543212245352635),(1252,1148557009375387829),(1253,9335178533707510620334),(1254,7969952822021809815560),(1255,9408961006405741690977),(1256,9408911461862038290630),(1257,140203907596460),(1258,9408924967160543355037),(1259,1824027674583752780),(1260,1783495277937418316),(1261,1148536114828992690),(1262,906210194089666827543604756526),(1263,9408978991658467762244),(1264,9408965495159814340742),(1265,1080987069898653895),(1266,1130504673687797908),(1267,999917328869679127),(1268,70126220933327874010955926),(1269,1080995317645164735),(1270,9408979020254428250318),(1271,140204712763580),(1272,572019281996062765),(1273,8892267488468502978700),(1274,140204511731887),(1275,7859141737249454276765),(1276,6493974569610130817159),(1277,56631627210784),(1278,68726255534157),(1279,132503634845865),(1280,56631627604047),(1281,463924644199129120),(1282,2400521),(1283,56628540227631),(1284,77078356133924276428005582),(1285,56631426146372),(1286,8707894651364685676677),(1287,7674638256168252850309),(1288,1044961020785696821),(1289,1148538315999994054),(1290,88255311515560969450618884),(1291,9408839381171141664806),(1292,9408961004756541432034),(1293,131407076188294),(1294,53332622442513),(1295,6510329885),(1296,572019282331623504),(1297,122601385640006),(1298,55531042029576),(1299,8389533797),(1300,130298906689604),(1301,62129655521297),(1302,62129319985231),(1303,572019281996005438),(1304,62870636653085369849487496),(1305,8892375604550803300525),(1306,1062977070912282788),(1307,136905372770488),(1308,1121526065091354820),(1309,1121523316177084485),(1310,6457112614906776092808),(1312,12282159236),(1313,972895731307823254),(1314,69520245219352135872135336),(1315,55617339985305522233745444),(1316,1121527164602982497),(1317,136904701681848),(1318,572019281391935567),(1319,222852783928990245327164710916),(1320,1008926177527193756),(1321,55531914567716),(1322,8560320698774942154901),(1323,1035925232349929606),(1324,8449437547608159789189),(1325,7969961830873688367239),(1326,1040432681274720391),(1327,59380540940324),(1328,8388976672),(1329,1126026915805282482),(1330,140204511453359),(1331,1148550411030347951),(1332,10847144917140509089798),(1333,1148555360108077278),(1334,1148548761964372158),(1335,1148550411231813822),(1336,1067452079008948356),(1337,140202833592431),(1339,140203907473598),(1340,140204713058479),(1341,9187487456185803374688),(1342,123709689602254),(1343,1121520016703504534),(1344,972894631594926228),(1345,131398552535110),(1346,34087612186641),(1347,136905372786904),(1348,69827176546359),(1349,136904701681880),(1350,1148541614534819985),(1351,999917878962176135),(1352,999917878962151559),(1353,1121518367436087431),(1354,1040453574143393927),(1355,9335137996365948010660),(1356,69822679785494),(1357,9408970018003512787175),(1358,626473226634503937973179326645),(1359,9408965509455546138830),(1360,999917328870793351),(1361,1130525566757953671),(1362,8892402629995650343087),(1363,2324537475457372700676),(1364,1040457421158686884),(1365,8523276336),(1366,140201759989950),(1367,7584202769),(1368,1135039063399170237),(1369,999919528296767623),(1370,1121523315305283753),(1371,62129789599785),(1372,131399223476265),(1373,72845344589573134576918664),(1374,9408979020804116619421),(1375,6510067741),(1376,69521425955105635693084806),(1377,8707894651364685815941),(1378,8707908164913420738729),(1379,1148518522240155798),(1380,572019281996030039),(1381,13503584177088541343783),(1382,126457663250599),(1383,10847144930335655264275),(1384,139104865656919),(1385,98967322140813),(1386,846777347407683732),(1387,41875712476804072622985496182511534213),(1388,70126147164367078200475797),(1389,9408924944619749482641),(1390,255032272667680624427061526532),(1391,572025878461669447),(1392,9408924972660920205478),(1393,38386715538020300621275180),(1394,136904768757973),(1395,71335183677961894102401192),(1396,72846488535441619373424808),(1397,1148555358832812231),(1398,69827377741871),(1399,68727664943181),(1400,1842018980395655174),(1401,140204712845487),(1403,1139542661415051305),(1404,1139537714687090857),(1406,16617114660564635238629881849370001412),(1407,68723033915437),(1408,131957436235919),(1409,140202833592499),(1410,56630687997974),(1411,9335097462319832539309),(1412,140204712845375),(1413,1148557009375518910),(1414,59928753053766),(1415,631422266302677912840251293830),(1416,62129789739056),(1417,37783101318059662709833774),(1418,1130525566690705558),(1419,1787975784867209222),(1420,1130525566757953686),(1421,572025879535558743),(1422,794641),(1424,1148554810352263394),(1425,1121522215793647785),(1426,9335174030110903541973),(1427,463901001746030614),(1428,14228693157),(1429,99515802632220),(1430,824258248953725061),(1431,454893802491289620),(1432,454892702778163205),(1433,4685981961960171225126),(1434,1148554809681158351),(1435,15101182109),(1436,1126026365982359730),(1437,136903694672053),(1438,9335174030110769184956),(1439,136905372393641),(1440,60480052568151),(1443,16980385998),(1444,6644473876),(1445,4649011904371877331020),(1446,62129185644621),(1447,1148538315932745878),(1448,47832447107091),(1449,563017029335531597),(1450,8892375605650314879142),(1451,8254824484),(1452,14315123789751604518916),(1453,123710025187532),(1454,3320796782121629925382),(1455,9408852905719624155286),(1456,62127776063527),(1457,307043285955912527111399260236),(1458,10256777048639016419346),(1459,8302034716959037333646),(1460,38386900045993434027507756),(1461,119311306784854),(1462,968378385838825650),(1463,136903760986196),(1464,1071983720276615337),(1465,2064506),(1466,5152328797761643523429053203087534),(1467,309519165997378108338374590470),(1468,53332153065540),(1469,495452587550883862),(1470,999917878961954963),(1472,55528894382125),(1473,222855504344242878904793227270),(1474,1040457422433755271),(1475,1918587497101152796676),(1476,1783478785128718412),(1477,1148550411499913318),(1478,72846340961463739788607638),(1480,8389492787),(1481,117661570228361),(1482,9408979020254293754028),(1483,463904850171043881),(1484,572025879736934462),(1485,9187514498681872752846),(1486,62129655373872),(1487,463901001410486280),(1488,56630687957060),(1489,116561924366485),(1490,563012083211083824),(1491,1080933736470290519),(1492,9187491977934352736390),(1493,216195324652363781),(1494,67627347927127),(1495,17531453724441157293981700),(1496,572013783363805225),(1497,10773132750418941878293),(1498,572019281996030000),(1499,572013783833829438),(1500,463926292661051433),(1501,56631426015279),(1502,161082346160172),(1503,8389492827),(1504,140204511600823),(1505,1004372540053184550),(1506,224857711657009),(1507,623994323909329235074583462020),(1508,34156250045217882449068076),(1509,572025879736934455),(1510,60480052510807),(1511,454910295165706260),(1512,1148557008704356559),(1513,3959857188),(1514,6778740821),(1515,69825901322327),(1516,2140043011473245519876),(1517,13429734148748914237484),(1518,6510190624),(1519,8523726907),(1520,1842033274382549031),(1521,855785096552529959),(1522,56630687965263),(1523,8389492795),(1524,68727060865109),(1525,855784546662424726),(1527,563012082741321813),(1528,7583809581),(1529,62129789599789),(1530,30829748429675369062522886),(1531,1564704),(1532,1013431976379195575),(1533,222109872152620),(1534,4685909896117984157740),(1535,572019281995808830),(1536,16980385820),(1537,116561924366483),(1538,16979329052),(1539,67627347927078),(1541,463922444504588329),(1542,240189082819664412155060797484),(1543,27203708975712865108738092),(1544,139096341798996),(1545,1783460090746355756),(1546,279253417023840293),(1547,7748456756011550802067),(1548,55529028624425),(1549,53330475032593),(1550,5704687645),(1551,8191322758105713942663),(1552,1787985681679794180),(1553,62128782958640),(1554,9408915964910768808070),(1555,140204712927415),(1556,140202833535100),(1557,631424986754742959875395158166),(1558,55531176370196),(1559,140203706269879),(1560,7342659925882862485639),(1561,1024091),(1562,1076487319165960367),(1563,8892393607403165769904),(1564,626452672681483754541674840092),(1565,382835107867820037),(1566,8389435477),(1567,15301845077),(1568,62129655382033),(1569,222105241460768),(1570,7342632904285098229892),(1571,55528894341140),(1572,71335183677961894102368397),(1573,15100510236),(1574,8322285596),(1575,1148557008704356527),(1576,1148557009375518901),(1577,8892344070006422151300),(1578,26391030702085),(1579,62129655373895),(1580,5839167556),(1581,29140078370836),(1582,490917101146767368),(1583,1040432131183337622),(1584,43985162919943),(1585,7305658333200229924999),(1586,55531041890345),(1587,9371648620261259255829),(1588,1148550411634647238),(1589,2080893),(1590,8818584118607547416748),(1591,572013781216305193),(1592,243207025671061508),(1594,382836208453361669),(1595,60480052314163),(1596,140204712779966),(1597,102266125279367),(1598,5132024103121443089840328007811204),(1599,77077581330138582339649705),(1600,1085498917339480236),(1602,1071983719068778662),(1603,1085497268139057319),(1604,9408979020801432281245),(1605,8892393620597372477615),(1606,8523276320),(1607,119860794851527),(1608,596758434119231254397359390888),(1609,71335183677961894102442152),(1610,125350030254121),(1611,9408884439714383716527),(1612,1085497268072390820),(1613,8191178622027588354190),(1614,136901614297140),(1615,572019281593229374),(1616,29140413947945),(1617,46732935602205),(1619,1139511872942481555),(1620,9408979008158189396142),(1621,8781695141208057897167),(1622,1148557008570163381),(1624,8781695141208057848015),(1625,131949918609449),(1626,71335183677954199131553924),(1627,9187509974189309034550),(1628,1130507972356915350),(1629,9408884439714182652111),(1630,9408979020804250853557),(1631,10469777441),(1632,116562259910788),(1633,1022421581367271574),(1634,1148557008301646014),(1635,178674867822636),(1636,83021651173429),(1637,139102852391118),(1638,16980287694),(1639,131399223615536),(1640,131399223615529),(1641,108308673765417),(1642,16106463264),(1643,139102515896353),(1644,1121523316177797284),(1645,68007870329103000978653317),(1646,8191286718314249896081),(1648,16980287584),(1649,72542338402938074335354900),(1650,16980385876),(1651,7674566190327542120583),(1652,4612240023311276949550),(1653,222109872562208),(1654,9408681751339047633046),(1655,3959857172),(1656,29140078297108),(1657,62129655521321),(1658,1031444175731146949),(1659,1764713253186938012756388855562244),(1661,140204713058517),(1662,1139533859148005463),(1663,140202699579596),(1664,463926289976598566),(1665,10469777488),(1666,76473450461726243993059496),(1667,10469777470),(1668,9408695218151759593510),(1669,1139543212379906212),(1670,1148542164492001458),(1671,57430765657770606170251351),(1672,1139543212245672124),(1673,8707908163813708079317),(1674,139102516789452),(1675,1148557009174143191),(1676,8892393615649570152624),(1677,9408965510005369086171),(1678,56631157809239),(1679,463926292795285545),(1680,77076031227103613777657878),(1682,1121528813736173781),(1683,1148557008704381135),(1684,77077913403060406514606263),(1686,28715308972093318854197292),(1687,5704417299),(1688,126457864577158),(1689,69826370822199),(1690,68727060734029),(1691,8389304340),(1692,1148536114761842854),(1693,8191322743263783526545),(1694,1076479072627450006),(1695,56825896815999337094086801),(1696,563012082606710829),(1697,62128917274711),(1698,67625804152854),(1701,69826572312617),(1702,68726725320789),(1703,46733808017437),(1704,68726255165481),(1705,1085494519158989007),(1707,9187564042126802657476),(1708,62129789739049),(1709,1121514519011033236),(1710,7315234848),(1711,8389533741),(1712,29140346839060),(1713,563003285440143392),(1714,38386973783420236420423712),(1715,1765463832702189584),(1716,118207634522244),(1717,8523368657785120546951),(1718,1017931177758515355),(1719,16624611785777595736539140),(1720,62129789829217),(1721,6936818032816577216652),(1722,77077507502626044578029774),(1723,999917328870719671),(1724,9408924972111030304974),(1725,77077802650529574596239558),(1726,9408839395470833492175),(1727,1121518367436087494),(1728,14647165200672978731078),(1729,1148557009375387855),(1730,12027736550504988786756),(1731,8523620431),(1732,968375087236694163),(1733,32946549349754468999479328),(1734,15101239502),(1735,572010482681323537),(1736,1144046262788145343),(1737,34155475182879897056297004),(1738,15905841277)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753257,get4 s2753257 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753257 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14a435384470d6d 0x2444019826909be 0x3c56188ff09f6 0x13842728225055e) (w 0x8f417e806f005e 0xa52019c49f05ea 0x8fa14ac225034a 0x5d426f829501ae)) (q (w 0x138401980c1001e 0xce417e806f005e 0xce24f82f5047a 0xcfa14ac2c71b21) (w 0x21b2157c54d1a1a 0x7c35d89210566 0x138c35c86af0d7a 0xabc2948097005e))) (q (q (w 0xcc037817509be 0x70204bc49f044a 0x2b5c124851f053e 0x3c06081491586) (w 0x89424f8033012e 0xce17e802f09c6 0xa5c2128b5f0b7d 0x22f404f8593081e)) (q (w 0x2c411286af0786 0xbc271849f01a2 0x180a04bc03300de 0x27e01784e301b6) (w 0x70624f849d0d75 0x14426f829504e9 0x61c0078053029e 0x48c0a48145031a)))) (q (q (q (w 0xbc2708225093e 0x25c04f81c100de 0x1a9a028c09b0402 0x144017809789ca) (w 0x1aea028c0330d5a 0x1ab404dc0a11a6e 0x138c35c80510066 0xcac3564051805e)) (q (w 0x14401980db013f 0xcfc1a8823c831b 0x103c2db846b047e 0xf0c45e859307fe) (w 0xcc0c6809f0482 0x14401784e300de 0x9d20e0c49f044a 0x3c0ba84df1b22))) (q (q (w 0x63404f824107a6 0xbc270806f0066 0x70424f822500a2 0x174c28f8910847b) (w 0x133c2a882750fae 0x11ac1ff8589044a 0x1440c6809f047a 0x8fe017806f0066)) (q (w 0xa563e7869f0315 0xa5e03a839f0105 0x8414b82950d4d 0x147c1248217004e) (w 0x1f5c00785d30292 0x137c0a7817102ea 0x11ac1ff8589047e 0x1bc019818d013e))))) (q (q (q (q (w 0x14401784e109ca 0x8f40e0849f044a 0x5244038248804f 0x5d43eb800f0892) (w 0x103c69e84df02e2 0x90411e8339004e 0x1bc019818d013e 0x894028802f09c6)) (q (w 0x9d2013c1c1093e 0x3c0ba84df0bca 0x27c120847d07a6 0x1440378033031a) (w 0x9c0e0849f044a 0xf4c0628098847b 0x3314693843d058e 0x9c11e83fd081e))) (q (q (w 0x63404f82410382 0x138c037803300a2 0x9e24f8225005e 0x2c0a017c28304e5) (w 0xba019cac7059e 0x10341dd83ff0bca 0x5d426f88b50066 0xbe33d8027093e)) (q (w 0xce2c985e304e9 0xbe00780d7005d 0x2d7a028c87f1121 0x102c20782830f2e) (w 0x3163418bda80df 0x9c06b802f00dd 0x3c0ba88b50cf6 0x1be67a84b2805f)))) (q (q (q (w 0x325c09d8ced034d 0x1daa0c6c4e51552 0x102c67a818d0506 0x5d418d804d004e) (w 0x162c12f88c08383 0x28641e28a4b0066 0x127c0e0840709c6 0xbc026831b02ea)) (q (w 0x29c451c41c1801e 0x10241998cf519b2 0xc6c01381c1081a 0xa0a017c00f005e) (w 0x5d43b580271516 0xbe007804d005e 0x31fa0e0ccf50319 0xd4c11584b50276))) (q (q (w 0x139424f818d0066 0xbc0e083c516e2 0xcfc0ba831b009a 0xb9c400402f801e) (w 0x72c1a2877e8067 0x25b416f82d90b92 0x2ca4685418d94c2 0x1eaa0e0c5110f7e)) (q (w 0x138c3e5423d8afa 0x914114800e847f 0x1d8212fc24b0292 0x96a14ac9131596) (w 0x17ba14bc25914d2 0xabe2d185791506 0x171217ec38d0ecd 0xca218cc2d7035a)))))) (q (q (q (q (q (w 0xdb41b0850b05d6 0xd14586432b8cb6 0x31842fc43579022 0xee43bf832b06c2) (w 0x23541f483e3076e 0xdac31f8b690d06 0x38c085432b8c86 0xf4e2378bf886b3)) (q (w 0x247a205c11f08e5 0xf04232442589c2 0x112623e8d7c888f 0x182a232c4830c91) (w 0x11f46bd4473817a 0x107e2c3841e893b 0x2dd225cc11b11f5 0xb9c3b644cf86a6))) (q (q (w 0xf9615c83e489cb 0x80a1e6c0af0799 0xb84508420382fe 0x172e27d87be8aa3) (w 0x15c426c81db1189 0x178e2dc8d1a8bc3 0x13622f2c2c71245 0x180e2c3883103b6)) (q (w 0x1c02305c1a111f9 0x18a324c70f0822 0x2a3a33dc00b001a 0x33042f0469f88da) (w 0x326424f8149027e 0x20ba2f0c4e10f7e 0x44c542470189da 0x1e5e13e8ab48edb)))) (q (q (q (w 0x23521b1c36315bd 0x69a1b0c36106be 0x37413a43438686 0x163c11583428f63) (w 0x73c0eb84c88687 0x112622484968f97 0x79a3e8c52b128d 0x5643a8431d863a)) (q (w 0xfc60b683f08ea3 0x23ba40bca071159 0x11ec2f548278a82 0x4a430048798b72) (w 0x21fe13c859e8c03 0xf2c1d983b516b9 0x89413843cb879e 0x22d62848810915b))) (q (q (w 0x1a2245bc45715d9 0x24ac2b248bd97c2 0x81411848c18912 0x1e610980788463) (w 0x257a462c4ed0b31 0xaec55f48ef8b02 0x3161b580c491f7 0x2efa47ec385091d)) (q (w 0x23fe34183370a16 0x2212480cd5d1021 0x32e42f7488580d2 0xebc51185ee921f) (w 0x20c4404491f8b12 0x13542f7492b834e 0x333c2f744d587fe 0x261608b8a1c928f))))) (q (q (q (q (w 0x123a508cbe5066d 0x734264418d831a 0x28763e582dd0392 0x131c294814f121d) (w 0xd142e1490f8986 0xdac47f43458912 0x23fe15c85fc8b87 0x9720fcc50503f1)) (q (w 0xaec0ac89791382 0x252e19e894a9447 0x1223e9c0a50fa5 0x2c2c388404986f6) (w 0x56411e85da947f 0x1384519423d8576 0x16e42f54a69893e 0x88415f828a94e3))) (q (q (w 0x2b64125428b8b5a 0x150461742bf91e2 0x254415c8c1294eb 0x18bc315860f0166) (w 0x69a317c0190266 0x48c0e24a83851e 0x2a3e6c383ca950b 0x2b8a554cc150fc1)) (q (w 0x1aa23a6c74d149a 0x88c6b7468b8d16 0x2ad623b894a949b 0x8fa2b5c56b1925) (w 0x20940ec423f8a82 0x7c208870483b3 0x1bae37585ee8e0b 0x9ca561c35f091d)))) (q (q (q (w 0x1aa2565c0430082 0x6bc11c49cb9396 0xa343864ad79022 0x2b6667e870c851b) (w 0x314a56fc22f04fd 0x2c940e04ae38062 0x9ec1a183f095db 0xd0e24f84e31362)) (q (w 0x2dbc1f8cb1b0d79 0xfb429483f095eb 0xfc624f8b2109c6 0x2ba4624885d0841) (w 0xcfa210c49f096a 0x14542898d3b08f2 0xa6434a811b0842 0x1a9c35286af013a))) (q (q (w 0x1441e3856b0a86 0xfc435488810142 0x9c2948b2115ea 0x138c24f83ed0686) (w 0xfb21a1ca8b0d76 0xd0c35b849f19a2 0x1a9a1a1c4e30d4e 0xccc1a144219ab2)) (q (w 0x15ae16788788687 0x17aa574c52515cd 0x24ac41882c707d6 0xfae271849f192e) (w 0xdfc19f856b0aad 0xdfe271849f07da 0x20a2abc3730755 0x127c1f6855706fe))))))) (q (q (q (q (q (q (w 0x32fa1bfc48509c6 0x1a6416f81110cda 0x8c48b837f86fe 0x28e466c851f15a6) (w 0xd0c199802718fa 0xdfa336c49f09c6 0x940158869042e 0x31f41e1866d132e)) (q (w 0x9a419c837d07fe 0xfb426d81e702e2 0x292c01383330686 0xae271849f013a) (w 0x98c41c83ef021d 0x2b9c28e833f0482 0x231c6c881a103d6 0x127c1f6802b062a))) (q (q (w 0x9c199834309c6 0x6e43bb402b9496 0x16641f588690a3e 0x138c24f809f0056) (w 0xae35586b70686 0x1aba04ec4e31059 0x2741a1810f8d26 0xd0c57686ab0056)) (q (w 0x341459e402b8d56 0x210204ec027167e 0x2418e41b988f6 0x1f540de814b0672) (w 0x138c24f8a3919b2 0x6f620286b08297 0x7ae2c883f304e9 0x2a2a10bc2f7067d)))) (q (q (q (w 0x292a0dec02b037a 0x16fc2c9826384c2 0x2ba400581a3078a 0x52c19c833d05f6) (w 0x135c01384071752 0x127c27184d902ea 0x298c0d185be84d3 0xce419e83d115d2)) (q (w 0x138c24f888d0296 0x9a453d82610812 0x9c54584a3097a 0x138c26c817509ae) (w 0xde45d44261893e 0xf141318a6284d3 0x2f1c0d1800b09a2 0x5c419c833d15d2))) (q (q (w 0x138c24f84db03ce 0x2ba20d1c407004e 0x231c0d08ae706a6 0x138c24f814b0346) (w 0x2a2c13086b1004e 0x2f1c19d802e8297 0x2cd4134800d0012 0x101c271849f1432)) (q (w 0x79e2338a708347 0x48c35b87af0d4d 0x17ac4188521096a 0x9940f3833f08ea) (w 0x166c0d184db029e 0x52c59a8c970d62 0x6f454584e3093e 0x6f408786ab0056))))) (q (q (q (q (w 0x2a1c689809c8297 0x276271849f0a22 0x10920d1c4070d61 0x10ac1ac833f06f6) (w 0x11342de829a837b 0x125424881bd055a 0x10144888027093e 0x355c28a81a70d62)) (q (w 0x127c27189b11472 0x32420dec1a3013a 0x298a0f3c4b515c6 0x3d2130c5bd083a) (w 0xf142268809051e 0x2c6b6849504c2 0x69c5d182fb0456 0xd540f385150a26))) (q (q (w 0x138c4d88027080a 0x68c358809d093e 0x1aac0a58a87037a 0x2e35583330056) (w 0x3a015c3330d55 0x9f465382a70e82 0x52e4eb8cea813b 0x12720d1c34f0aad)) (q (w 0x1aa20dec54d062a 0x2cec35541e7925e 0x1aa449786a68457 0x2c359802b0456) (w 0x98651386b28457 0x2374050812310a1 0x1a9c0f382e70ffe 0x8ac20386ad0d66)))) (q (q (q (w 0x79e355802b0016 0x312a115cb910469 0x1044363426383ce 0x229c04f42658d8a) (w 0xcd43cf426984f2 0x3ac35386b30d5a 0x2c13182690d52 0x79c35d86ab0056)) (q (w 0x79e0f386bb086a 0x216c3c18a5d001d 0x89413c88e110a6 0x79e0f386b684c7) (w 0x1abc49786930d75 0x1aa435b800b0d66 0xac35386ab04f2 0x1ab46698d5a84d3))) (q (q (w 0x1ab2147cc650142 0xa6e1708d5b05ce 0x1a9c00587ad0d65 0x1aac13c86a90056) (w 0xa6c35942ad8b02 0xa6c15684aa8537 0x2c35980a10256 0x1aa4134802b0d4e)) (q (w 0x1acc3cf86ab04f2 0x1aa4015800b0d4e 0xfea134c6ab04f2 0xac353427981b6) (w 0x1e1c41d86ac8537 0x36c40288f70142 0x2f3a156c2250d66 0xfec665428f851e)))))) (q (q (q (q (q (w 0x1aec14786ad0776 0xab4354829b125e 0x1adc134800b0d66 0xa3e35580db1072) (w 0xa3c5b78c650d51 0x1aac00582ad0d66 0x9a614d83df04d2 0xa3e35686210d5d)) (q (w 0x9a4147892f0d75 0x1acc35b800b0056 0x27c35d428f8016 0xa3c1e386b30e96) (w 0x1a9c00586b704d2 0x1ee435e428f8056 0xa6c1318cbe8537 0x1aea131c6a90d5e))) (q (q (w 0x98c0a6829b84c2 0x2c134828f0d52 0x53635b86ab0056 0x1ac2131c4fd0fcd) (w 0x8e20a6c1e7029a 0x226a0f3c12b015a 0x9a659085410b0e 0x1ab2147c8b10299)) (q (w 0x2c35986a918ca 0x1ac44158ae50d4e 0xa3c13d814d09ce 0x63c44f428f8d56) (w 0x1264249418f89ba 0x1e6419a42ad8d52 0xab41f68543179e 0xac14786a70d66)))) (q (q (q (w 0x139c355882b0d52 0x1aec356800b029a 0xa3e0a68a870806 0x43e147810f0d75) (w 0x1a9c147cd510d65 0x1aa4087802b0016 0x53427386ab1056 0x21d4180832a8017)) (q (w 0x150c18a84dc8057 0x5361008ba4821f 0x1e4a156c6a10efd 0x2e4124431d89c6) (w 0x2a6c2f7432b8452 0x2592199c54d0906 0x27fc44f433b80ea 0x11ec24182c9067e))) (q (q (w 0x1adc2a089cf104e 0x4bc31742c989d6 0xd0e0fe82d503ea 0x18e43088acf0165) (w 0xd5628185c8869f 0xcdc1ed8115069d 0x115422883550cb6 0x86c11a82330032)) (q (w 0x1104199833e869f 0xd0c21782d70566 0xd3c3db8115197e 0x1ab4275817f097a) (w 0x86c11a82c90466 0xcce2ea800b0d7a 0x172435984fb1589 0xccc35484eb144e))))) (q (q (q (q (w 0x1af444c800a8667 0x72409743338666 0xd0e44c86bc825f 0x2a1a164c00b0592) (w 0x156c164834f96de 0x2a1c3498b6a8593 0x1ab42ca82c90d76 0xd6641686ae8593)) (q (w 0x25ba1bfc6ad0d26 0xd6435643c58902 0xdfc35d833309d6 0xb2627582c90d6e) (w 0xcce5408427067d 0x1ab41648ae50d61 0x642ff42c989d6 0x8d45c081650196))) (q (q (w 0x1f2412d8b510466 0xc4416443598436 0xec00343118d5e 0x2a643f98237000f) (w 0x1ada11bc21b0576 0x9f4458837f84c2 0x32fc3d0431d863a 0x2c7434a877b013a)) (q (w 0xc7435d88b10d6e 0x1e5c20286b104fa 0x2a2c1bf409d8622 0x9f61888405150e) (w 0x86c12c800704ad 0x2743548881000f 0x2c164831107be 0x13f451a86b2863b)))) (q (q (q (w 0x8cc09185c909f6 0xacc41386b70436 0x2c3d186bd063a 0x1aa4275827d0d62) (w 0xa444a1427d813a 0x28e2148c4770482 0xcfc18ec51d06a2 0x13ac59a8c7f0522)) (q (w 0xa4657c849f0622 0x1fc411bc123046d 0x1aa41ef84eb0016 0xc4424f82c9013a) (w 0x9f435d82910d7a 0xf7c11b82c887a3 0xa4435e83110d52 0x78426c42378016))) (q (q (w 0x54a0f0c84d034e 0x940f081a5102a 0x8dc66c8c03001e 0x2be414886bd07a2) (w 0xf1c275849f170a 0x27435482c90622 0x69613e86bb0016 0x1e640f0c47d17a1)) (q (w 0x20bc35883931a06 0x13ac188827d0d76 0xa461c98856846f 0x1fcc063814f13d1) (w 0xbfc244844f1532 0x8dc35e83930522 0xb242ad81a50d66 0x1ac4005809d0d52)))))))) (q (q (q (q (q (q (q (w 0x6962758311105e 0x1aa40058815021d 0xc440d286b7013a 0xcd411a423789d6) (w 0xb2410d82370f32 0x1aec005809d0d52 0x63c19f409d84fa 0x273c6c183ef08ee)) (q (w 0x2a1c04e86bd0a82 0x1ac40d286b70b36 0x13ac13e86bb105e 0x444411409d8622) (w 0x101c543837e831f 0x8de55586bc834b 0x10d435d8a8b0349 0x28ec2e441a5880e))) (q (q (w 0x1aec0d286ad10aa 0x9a435e427d8d62 0x9a635d86b10f46 0x14fa148cbe90d6d) (w 0xa42164c2bb0572 0x1aec13e86b304d2 0x9a635881a50d5a 0x9f612c8a4d04b9)) (q (w 0x9f42c08501094d 0xc541fe80c704b2 0xb72188c439067e 0x4418843d18222) (w 0x10a4005846f12de 0x2743538a870d6e 0x101454586b305ce 0x11b46278ca88023)))) (q (q (q (w 0x1ab2188c4291a4e 0xaec0d2809f0022 0x229c13f83110d7a 0x1ac40d28269013e) (w 0x4604e800b049a 0x32120d2c54d14d9 0x27421042698086 0xc460088a490a52)) (q (w 0xf6e35984fd19e5 0x27435380110622 0x406080892c8623 0x444e780f9104d) (w 0x2c008834309ce 0x226400840f98d6e 0x20fc54343438016 0xfae00883110d6e))) (q (q (w 0xfac35680bf0201 0xe0c0d987f90d4a 0x15b413f858f0ade 0x2c842a089cf104e) (w 0x3e41a186bd1162 0x4425185c909f6 0x1abc04e800b049a 0x3e618886b709ce)) (q (w 0x3e435983f10021 0x3e635783110d6e 0x86c5548963154d 0xaec41386bc8203) (w 0x139c008800b0566 0xc4618886b68687 0x3e41ef8c3d069d 0x24cc52440f98622))))) (q (q (q (q (w 0xd0c00885a50d66 0x1aca1a7c0f90622 0x3e41a786bd047e 0x2acc26640f98622) (w 0x1ada11fca1308ee 0x1aec3538a9d1ab2 0x14a4271849f01f2 0x292c13f80111492)) (q (w 0xc4604e800b049a 0xc442da85b718d9 0x9fc58380111492 0x274005824d1496) (w 0x127c27180f90d76 0x1acc07c86bb063a 0xaec10082dc8623 0x277c4bb86bc863b))) (q (q (w 0x2c3fd86a5054e 0xb9c008809d0d4e 0x3e435d86ad0622 0xcc356434f8d52) (w 0xd2c1d643eb8622 0x15b42b7810f041a 0x139c2428545190e 0x168c49983ec821f)) (q (w 0x1ddc2e986bd0b0e 0xfac27d810f0fae 0xd3c35b84e70686 0x1aec008809f0d52) (w 0x1a9c0058c1901f2 0x132a087c311013a 0x10b42e7833f08fe 0x167413f823b087e)))) (q (q (q (w 0x2dac005824d0b32 0x188435783bb0b2a 0xc4425180f90d76 0xc72106c10f013a) (w 0x1a9c005801119ae 0x16545b58a870d6e 0xc44251810f0c42 0x1af407c86bb013a)) (q (w 0x6f411f833e8017 0x2c41685b313de 0x18845b586af041a 0x2742ca86bb021e) (w 0x2e18884a301f2 0x4603982d10215 0x4443288531a7d 0x219204ec0b501c2))) (q (q (w 0x2d600880f500d2 0x2c4a07cc5ab0ecd 0x18f4327410f8a62 0x67e0cf85c4837b) (w 0x1132106caeb153d 0x8ee4a58a9f0672 0x8fe1e180d307f1 0x23fa13fc1590f5d)) (q (w 0x1e45074311856a 0xd0e4e486a8863b 0xd3e00584671295 0xeb627e85030dbd) (w 0x1f321f5ca2d0795 0xfb623e874f06f2 0x3372121c2430d51 0x283c03143ef8906)))))) (q (q (q (q (q (w 0x11469843f1810e 0x124034887d00fe 0x10764808bfa87e7 0x1aa2210c2bb0eb1) (w 0x33d43df40bf817e 0x2a942f444258a22 0x12044e944918a92 0x125622a86968927)) (q (w 0xcfa24ec8670d51 0x11dc6ba44cb90f2 0x8a435444d1867a 0x67e2c1819e8453) (w 0x42e08581b300fd 0x1592271c85b0d51 0x242a273c53312e2 0x6ac5ab44eb835e))) (q (q (w 0x14766ae82df0b8a 0x1aa2151c2a30d51 0x4dc35441438286 0x91e12386a8826f) (w 0x1aa2298c73d0d51 0x91435445438e7e 0x92612486a8848b 0x1aa2125c24b0d51)) (q (w 0x2ec35445458ebe 0x2e605c86a88177 0x1aa2060c0c10d51 0x9dc354413d827a) (w 0x89611286a884ef 0x1aa2113c2270d51 0xa7c354429d853a 0x4fe09f86a8853f)))) (q (q (q (w 0x1aa20a2c1450d51 0x8bc14141498292 0xa9e15386a88507 0x1aa2152c2a50d51) (w 0x212c35445578f1e 0x16de43186a88b6b 0x1aa22dec8050d51 0x214c35445bf901a)) (q (w 0x184642886a88b9f 0x1aa2310c8e70d51 0x217c35446399152 0x19b63eb86a88c9f) (w 0x1aa234cc9030d51 0x23c435446a1920a 0x1cf647986a88d8b 0x1aa239fc94d0d51))) (q (q (w 0x26cc35446798cf2 0x1d2e4d386a88e83 0x1aa23a7c9730d51 0x27543544759938a) (w 0x1dee4fb86a88ebf 0x1aa23c3c7870d51 0x201c354478f923a 0x1e5e42786a88f27)) (q (w 0x1aa23d7ca590d51 0x1fa435447b9957a 0x1f5656d86a88f7f 0x1aa23ebcad50d51) (w 0x30e435446918d22 0x1fa65f586a88fcf 0xcd23f9c9070d51 0x14ec3544335845e))))) (q (q (q (q (w 0x1fee59586a88a77 0x1aa2374c6e90d51 0x225c35447ff90ca 0x1e0e3c186a8900b) (w 0x1aa238dc71b0d51 0x329c3544807995a 0x203662886a89013 0x1aa240accbd0d51)) (q (w 0x12bc3544827935e 0x1e163c286a8895f 0x1aa2415c8cd0d51 0x264354483f9466) (w 0x19c611786708133 0x1aa2061c22f0185 0x25d4354422f84be 0x9e01386a884bf))) (q (q (w 0x1aa22f0c5e10d51 0x27943544841915a 0x213659686a89097 0x1aa2427c87f0d51) (w 0xcac35442bf857e 0x214653486a88657 0x1aa2429c93b0d51 0x2d4354409d813a)) (q (w 0xbc43cd8b30816b 0x2bc61d823885e3 0x156c2ca82028d53 0x62c46d832c8f37) (w 0x15dc1a484ba90b7 0x9ac26e43498a26 0x15343c685870b1a 0x9ae18a847d1976)))) (q (q (q (w 0x11f635987e50d6d 0x13762dd82270b25 0x89e113829d0491 0x173a14ec73d096d) (w 0x17fa008c0b50022 0x4d205acbaf0846 0x4d627e8505177a 0x95a2c6c1ff0f51)) (q (w 0x11dc2f3425791de 0x6b4408478d8b72 0x1aea0d6c125030e 0x11b422447a98822) (w 0x95e0ac82568893 0x122a3f2c12518b9 0x8045da485f93ae 0x219660385da90c7))) (q (q (w 0x19fa1dfc3bf1385 0x1c3f0867f8622 0x29941504867815e 0x21a62d985d30f32) (w 0x15be43981b30add 0x1f22439c55110a9 0x1d120e9c1d303ae 0x2bfc2e485a909fa)) (q (w 0x1e8438947458b8e 0x21fe114888890eb 0x97401e8223019d 0x185c0ac82570f56) (w 0xf615d863f135a 0x30c20f9c1f30829 0x51425d404d809a 0x322c33644158a2a))))))) (q (q (q (q (q (q (w 0x171c2ae88d28c2f 0x228c1f1455d8b92 0x222622a852d061a 0x1d3a257cc9d095d) (w 0xb62446c5cf0286 0x1694015441d883a 0x225e0a182488057 0x514124489b8546)) (q (w 0x1f5403289a8913f 0xfb61f68ccc9147 0x7f411981af0ac5 0x22b601f81609153) (w 0x16ba458cc330efd 0x14140fe87690b46 0x1f820fec1a9106e 0x111c18f45af8356))) (q (q (w 0x301a223c4051176 0x139e29584e716c2 0x22ee171838b0651 0x7264b881c9180d) (w 0xcf6005833d088d 0xffa223c0490219 0x1d6a463c3c301aa 0x219a466c7c90076)) (q (w 0x219e440821b15fe 0x142c24481f51845 0x17f431e8683070a 0x172409986270c62) (w 0x169c2d482890c3a 0x2bc25185c70af6 0x15f457f450b9102 0x1962285c5c70a16)))) (q (q (q (w 0x36141da8039015e 0x187445d83cf1272 0xf2a2fec39305c6 0x2fec55f463d962e) (w 0x1a0e42482488cb3 0x172442a84a50511 0x94c4c2805c894b 0x2c5c2fa865f0c0e)) (q (w 0x13fc4dc893d014e 0xe61c983290072 0x2692129c0af05e1 0xbc653c84930542) (w 0x400a83131449 0x19043188657142a 0x15fc52983b3066e 0xcbc1ae8a248627))) (q (q (w 0x2ad452889ec86bb 0x270426443b38016 0x181e19a86ac8aff 0x2d9a318c3731961) (w 0xfc433d804101d2 0x2d43214041810e 0x3a600f809e816b 0x27c35c881d115d)) (q (w 0x195e21a809e87e3 0x1d6c31982b90dc1 0x86c002808d052e 0x9541dc88ea800b) (w 0x255c2e94297902e 0x1e063c0897a8dc3 0x2bbc5ef82bd16d1 0x20dc2958b9911da))))) (q (q (q (q (w 0x25ac35948178b4a 0xae5b4802a9093 0x199632f86651b01 0xd8429a845d06cd) (w 0xd9e05886ac86c3 0xf7c074880f0d79 0x1ba4348878081d3 0x35aa22ec22504ee)) (q (w 0x332a374c78707ae 0x1a544d5878188f2 0xacc1ff86b11836 0x35ac3d8831b0802) (w 0xeec112817501ba 0x1a523d8c45d0d4e 0x10fc58e833f1356 0x270c20086b101ce))) (q (q (w 0x9c1dd86e9001e 0x3592073c6b70f62 0x32fc1428bdd0d7e 0x9240a18443034e) (w 0x1ac406d8c5f0cda 0x1ec40738787086a 0x1adc112845d0d4e 0x26427b81b081cf)) (q (w 0x50e3c382490b2a 0x2dc2ff86590d49 0x32fc41e408b8116 0x3c01484430106) (w 0x1f3c02b80590116 0x7940c3818903ee 0x26740a7817b14ae 0x48c07381431222)))) (q (q (q (w 0x10d4358885d0d4e 0x3a435786bd0d6e 0x8943c382490fae 0x275c34b83368053) (w 0x190c1b5895317ba 0xb6416f82b703ee 0x1a9c045ccbf0107 0x71c21a86b10a76)) (q (w 0x1e1c01482a70cda 0x22a014c6bd0b82 0x22e153866d038e 0x1341ff847f0f01) (w 0x176205bc0dd0776 0x12ac1a3850d0b46 0x128424d8a5f0b26 0x1e540d480990d66))) (q (q (w 0x48c05b82b31222 0x1704112808b0492 0x1af407386b50776 0x9dc35384350d62) (w 0x1abc01480dd0b7a 0x341c35840b781d2 0x296c02682b3086a 0x1232073c0bf044a)) (q (w 0x1b2c35f844f11be 0x1fa402686a707fe 0x32fc4a98bdd17ee 0x2fc07384010d62) (w 0x1af401480dd016e 0x3a435783bb044a 0x12344b4814a8053 0x10043588393197e)))))) (q (q (q (q (q (w 0x1ad41598bfe816f 0x296c6b582ff009a 0x8943c380bf016e 0x1a9c045824881cf) (w 0xfec4be86910062 0x110c05b889d199a 0xa407384350d62 0x1abc11286bd0776)) (q (w 0x14ac599402981d2 0x15840fa8d928117 0x1a9a05bcbc90ac6 0xfc26140e78e36) (w 0x18fc2bc8c07162e 0xfe4b685c71102 0x4cc1878c770465 0x50e31580af162e))) (q (q (w 0xfe20a5c7a31319 0x229c23682670eae 0x34f44f541b1880a 0x101445381b104ce) (w 0x21cc35641b18016 0x99e3a38a8883cb 0x1c52142cbe70c85 0x136a187c70b0822)) (q (w 0x1bba1a3c4d9184a 0x127222ec6ed0162 0x3102255c78f0fbe 0x196c20e44db872e) (w 0x107608b839112a6 0x170a0cbc1970d4d 0x4fc35344f796a6 0x143609184e4827f)))) (q (q (q (w 0x22ac3ea8a310ffd 0x357c4b687d28a77 0x170e2c582448b27 0x1b42177c2ef0d4d) (w 0x65435340ad815a 0x169467489dc832b 0x197434481810b0a 0x33dc31f836b16a2)) (q (w 0x60609581290436 0x77a097c12f0f91 0x13f451041df8836 0x140c510441b8726) (w 0x197600c89bc8c57 0x28f2348c75b119a 0x3c3ff80650046 0x1fec06886110c9e))) (q (q (w 0x32743c7849d04da 0x1fa34bc2cf044a 0x1cc0b381db0cf2 0x14c43d780650ffe) (w 0x35c06887fb001e 0xb3c112876f04da 0x684038817a8cf3 0xb3c2408d3b021a)) (q (w 0x2c422086ac8da3 0xfbc19f86d10d5e 0xb3c11282750372 0x120c3c446d18d72) (w 0x92401180808dd3 0x3ec3c480f3155a 0x19435686e90022 0x1abc3fd800f0162))))) (q (q (q (q (w 0x1b4406d80d701a2 0x1a5c35c867904ee 0x45c34a8cbf059e 0x3ce0888225022a) (w 0x291207dcc9d115d 0x19e611282430c16 0x1abc34bc4d311d5 0x1aec35a80c701b6)) (q (w 0x1b4607986b1184e 0x1b443f4804704e9 0x4441128475059e 0x62a023c0f30d62) (w 0x2140a640f383fe 0x98c09382d717ce 0x1aec35b84fd0402 0x9c2ea824d0d66))) (q (q (w 0x1a9c613847514ea 0x1b4602382cf104e 0x222c0e3888d034d 0x2f9c5ce85290a7e) (w 0x8042ea84fd029a 0x1e220e3c1fd0d4e 0x71c35b81fd9146 0x1ab400f86e90d76)) (q (w 0x1ac408b80b10d2a 0x1acc357800f0ff6 0x21b406888270d72 0x2c0888225059e) (w 0x36c0238027097a 0x1ac20e3c0eb0da2 0x1b440e386ed997e 0x1c5636886ec838f)))) (q (q (q (w 0x1a42a28897001d 0x1ac43fd81170d2a 0x173c3ff811101d6 0x1b44167886d18be) (w 0x11c0e382250e2a 0x71e35780e9008f 0x3d2074c0e90d5d 0x3d6032862119b6)) (q (w 0x622021c04319cd 0x1e2c0dd89310f9e 0x3c2da86a70246 0x14c46228d77108e) (w 0x53c48882c50b9e 0x1cfc42085430d42 0x8940e380db08de 0x45c35841bb8222))) (q (q (w 0x24c431c86ba838f 0x1a4112800f0296 0x1cfc2a189110a62 0x71c34a811101b6) (w 0x6ee02380e90376 0x259c48c895d0b6d 0x1fec2e7879700d2 0x9c435089110176)) (q (w 0x89435c849d0b7a 0x1a540dd80eb0222 0x28f41364545838e 0x19448885cf0046) (w 0x3c3278245048e 0x34407582250ff6 0x71c34a854501ae 0xe7c59b40238222))))))))) (q (q (q (q (q (q (q (q (w 0x76c0078073141e 0xb2c13680d101ae 0x2ec07a4545844a 0x4442a285cf1482) (w 0x7fc4a240f58046 0x244409186a704da 0x3c3278611109a 0x1a5406b80d10ff6)) (q (w 0x6ec07582250d72 0x7fc0c340f581ea 0x5ac2db86a70246 0x1a843fd814f0b9e) (w 0x1ae434a85bd04e2 0x3d40dd80eb044a 0x14c43c1800e8377 0x150c16589110b9e))) (q (q (w 0x21f44ae85f68a8b 0x24442e7879712ce 0x11a41d285430596 0x6ec2a2800900e2) (w 0x444112802301ea 0xf4c48d864e8047 0x1bb4023822501d2 0x246a07ac0231222)) (q (w 0x3d435c85bd115e 0x150c01180d70dda 0x22fc35940f581ae 0x16d40508123028a) (w 0x52c35d866d100a 0x1a842a186ad1222 0x89407480db07a6 0x6ee01186ed008e)))) (q (q (q (w 0x53c35988d10d6d 0x21044678b230b42 0x1ad406d8a7f080a 0x18dc35642cb8016) (w 0x9c4350878702f6 0x11a600582250b7a 0x42a1f8c3f1101d 0x3f408180670042)) (q (w 0x182c4888805020a 0xfc4457809f0cf2 0x11a4068800f0486 0x44c34a82cb0d5e) (w 0x44411286bd0d4a 0x2c07a86ed008e 0x8601181bb0d72 0x6d4149867b0101))) (q (q (w 0x11bc03a8041020e 0x102c5a34023873e 0x1ae407480db0083 0x1bb40238021193a) (w 0x3d635281130d2a 0x10e42148023067d 0x44407a8911058a 0x44c34a80db04ee)) (q (w 0x1bb402380e90d4a 0x203c0108c9d0d72 0x31aa011c0470d7a 0x11fc3cc40f5808e) (w 0x1d3c28686b28207 0x1d408380f10132 0x1a540818d3b0f32 0x9dc0888225038e))))) (q (q (q (q (w 0x8c15380e901b6 0x3d435d80290d5a 0x8464e86b9008e 0x8c07a86bb087a) (w 0x1ddc63c81de8043 0x8e3a582c70e82 0xa6377801f12fd 0x11e00388cd0795)) (q (w 0x3a64c88953136d 0x1a52078c47f1521 0x2c5cd40f5838e 0x4160688c168207) (w 0x722085c00b153d 0x14cc08741b5839a 0x4608d8010821f 0xd820ddc5d10c2d))) (q (q (w 0x4a467b41c7861a 0x726281855e8253 0x162c3278a830b85 0x77e27986a6839b) (w 0x1a9a107c20f0d4d 0x4e435342118422 0x4de09b86a68273 0x1a9a149c4f10d4d)) (q (w 0x13a435342c589de 0x9ee13d86a68597 0x1a9a10ac2150d4d 0x824353420b8416) (w 0x18603086a68413 0x1a9a02fc05f0d4d 0x9dc353413d827a 0x59e0b386a684ef)))) (q (q (q (w 0x1a9a0b4c1690d4d 0x5b4353416f82de 0x4ee09d86a682db 0x1a9a0a0c1410d4d) (w 0x2074353416b82d6 0x6460c886a6861b 0x5e20c9c1930d4d 0x5fc0bb417982fe)) (q (w 0x5ee0bf817a82ef 0x13d21b0c17f09f1 0x5fc03143f182fe 0xa0e0bf828280c7) (w 0x80a0bfc17f15bd 0x1f9440842038ab6 0x11a609f84b68853 0x2f62274c1e302ed))) (q (q (w 0x30cc0c644ef80ae 0x122c0c6c48f06be 0x13ce09d819289e3 0x18404444f58422) (w 0xb2a033c067041e 0x161c26b84df02ee 0x226a26bca6b0a82 0x17b227cc58b0176)) (q (w 0x1b2286c2d10a9e 0x3dc3b480fd0546 0x29943ff406d8176 0x2ee05d85311096) (w 0x3f6108820b034d 0x13be43d84ef0fb1 0x14c610d80070469 0x1aea038c07102f5)))))) (q (q (q (q (q (w 0x6409945339822 0x18ec10e8bd3046a 0x2f43dd41338c52 0xfb61dd83ec817b) (w 0x150e305817b04d9 0x257c29485810f85 0x21da2a2c1590e3e 0x50604b849f0282)) (q (w 0xce454080c3063d 0xbe617c889c8187 0x15a4227814f137d 0xff22afc52b1212) (w 0x267c5ff4569888e 0x296c00745a1945e 0xb430845b7988a 0x36c2af402d8182))) (q (q (w 0x9bc0f1817a8abf 0x8b611680d51b12 0x166a137c7a30f51 0x31ec00745c383be) (w 0x42408680e101c6 0x4940fb8a4681c3 0x4fc3df40e38352 0x281c09787628213)) (q (w 0x2aa446682d712a2 0x3a097c2b90436 0x6c0ea45d1941a 0x180419b401d803a) (w 0x1806589850317a6 0x433a865105e5 0x13f428186010cbe 0x93e12782968003)))) (q (q (q (w 0xa5e0b680971165 0xbce034805f13f1 0x180615e85371241 0x1d8446a8bbb1a59) (w 0x169424d88c90bb6 0x142409684a88bb7 0x185e1b78c368953 0x1242310cd1907fd)) (q (w 0x145c4f7866d0696 0xd0c56c434b8b66 0x25043cf44918e3a 0x307421686fe8c53) (w 0x2b642ad878d0cc6 0x10fc60e86fe8c6f 0x2b646c18637067e 0x18e422286c88c73))) (q (q (w 0x360c2488637067e 0x3332248c71d15b2 0x103c1fe46379b06 0x107a18fc31f136a) (w 0x18820b9c1730636 0x5a45aa431b8c2e 0x328c403441f8596 0x18860ac87f68c2f)) (q (w 0x2a5a0f0c1e1168d 0xb1409f81bb1a22 0x145410885768377 0x1a7c5604639858a) (w 0x22f414a464f88da 0x1a1a14ac9130ec2 0x20a4301466389c2 0x21622bac5410aea))))) (q (q (q (q (w 0xcfc2a781a70276 0x17ac53885ed0b76 0xbdc4934675893e 0x193a0a3c521028e) (w 0x100429185ed06f2 0xcca17bc46d0776 0x16e419f43338f0e 0x16e62368a6f0bd6)) (q (w 0x31c33cc75716bd 0x188412e82ff0a52 0x19ee23681590d1e 0x2d7a353c7c10d69) (w 0x1d5c26b84df0096 0x11b453585870a82 0xe8c28d857289af 0x135c18a833f0d93))) (q (q (w 0x1c6039807089af 0x1b4620088d91b19 0x1fa37fc42716b5 0x15940f780870346) (w 0x71203fc5291602 0x68e09d8069041e 0x147c38ac13b0969 0x1c7609b85b48e37)) (q (w 0x30aa38fc13d048d 0xc7a3a3c481059e 0xff42c88379009a 0x120416783f910de) (w 0x5ac06e8840863f 0xa9438e40dd84ee 0x160411a42a584ee 0x1dfc31f8a2d0286)))) (q (q (q (w 0x142c38741439792 0x1b8238ec0b1094a 0x1a6634c82a501ce 0x15523a5c0b110e9) (w 0x155624082cf01b6 0x1c7437e474f8d56 0x27c35d83670e3b 0x1d863a7828d06cf)) (q (w 0x1a6613b85b30d31 0x238a3b1cbc5066d 0x9b40638307029e 0xb3c3b787030dfa) (w 0x1d3c010828d0e96 0x1aac3b08277044a 0x1bf61598006851b 0x2c423a5c4a510cd))) (q (q (w 0x16cc15982d512b6 0x1dde10787688ec3 0x251a3c0c7a10d6d 0x1a3400382b305aa) (w 0x120435d86b70b66 0xf7c3a583df0f02 0x1ac414683670d5a 0x30ac1f9876886cf)) (q (w 0x9223c1c48107fa 0x1e4c0078219027a 0x1cfc06380d904b2 0x30ac3bb878284b3) (w 0x1d84153848104b2 0x3d435d86af0b66 0x103c3d081110dda 0x2c414683670b2a))))))) (q (q (q (q (q (q (w 0x1e9c2f547618d6e 0x9623c1c2b30eef 0x2a7c2a98d3d0b9e 0x1bb43c187a70bce) (w 0x204c24786af089e 0x103c3b086b70726 0x2c414683670b2a 0x286c1fb428d8d5a)) (q (w 0x17ac2f685891546 0xa3614686b086cf 0x1bca1fbc7990d85 0x142e37c850b094a) (w 0x154e0588b090a61 0xcfa3b0ca77067d 0xfda0dcc4650372 0x1d821fbcd831312))) (q (q (w 0x99422282cf0ad6 0x1aba014c3f70052 0xa3460e80290aa6 0xd2c19f40298162) (w 0xa43578d8309a2 0x2c42ca840f051a 0x120458c831e8053 0xc7e2ca826581b6)) (q (w 0x1aea1fbc4f10d75 0x1aea278c0b10e96 0x13c4285831f0e3a 0xa40588595081e) (w 0x13c601086aa863f 0x142e16284150925 0x293a2a9c2e110a9 0x20ec2848a0b0032)))) (q (q (q (w 0x2f546a6849b14a6 0x142c35982e71302 0x1abc35d86b50aa6 0xa340588029063e) (w 0x122c500877e8053 0x2f7461982b50cfe 0x86c50382d90a3a 0xa3634687e10032)) (q (w 0x262a014c0290d59 0xa4358431f85c6 0x7d44b681428053 0x289c61982df0a3a) (w 0x30a435545099a6a 0x328c625467f8052 0x50a33fc0290cfe 0x8d428285811776))) (q (q (w 0x1c766198cef0456 0x243430f830b00a9 0x2dda02ac1430266 0x1f2c05b85810616) (w 0x357c02a819d1776 0x30cc028871d014e 0x4cc6b340559a6a 0xb5c5f8820503ea)) (q (w 0x14435b850900aa 0x19fc35a84850522 0x140c5e440558052 0x70c2e9403f807e) (w 0x4440f786950dc2 0xb5c557866d0c2e 0x7a41b986ab05b2 0x1a6415985291602))))) (q (q (q (q (w 0x16cc5048cc51a2e 0x1adc24286bb189a 0x15401480b10d5e 0x9dc04d8108816f) (w 0x1dc06c81068137 0x1de2e7879301de 0x4342c4804916bd 0x1a52077c46d1856)) (q (w 0xb5c0f7820505e6 0x36407782b30ed2 0x41e35b8793023a 0x476008806119b5) (w 0x14140eb852d181d 0x81426d8aaf05ae 0x36408e800e8267 0x21f208ec73f08da))) (q (q (w 0x3fc1078b37073e 0x4408e80ef0ed2 0x1a542368121020e 0x26c3558c330266) (w 0x34d42e08bef0d66 0x164a083c6b70d6a 0x15f42bc8a071306 0x47669b85c70156)) (q (w 0x26c35581070d4a 0x1adc35a8bef0d66 0x364077409b8b82 0x15404d802881df) (w 0x1ab405886af016e 0x26e00c874480ab 0x136c1d68505198d 0x268c5a340b7872e)))) (q (q (q (w 0x1a9421d85b8820f 0x19fc02a80510296 0x1bf42dc41338052 0x1aac34686a50876) (w 0xa405880550266 0x2c4357867f00a2 0x14653784ca8053 0x154099c3430d75)) (q (w 0x1d419f41438052 0xb841628414833b 0x124c26988550fda 0x1abc0a1802900aa) (w 0x23d2014c6ad0162 0x32d202ac2b314e6 0x4c0ea41438a2a 0x4e00e8939002a))) (q (q (w 0x7625288730de5 0x68a0e1c2050bf5 0x2bfc31741a38a3e 0x75634687e10436) (w 0x2efc5ce82ad0acd 0xb842c7868283af 0x18b20f4c4bb096a 0x1b020fac85505c2)) (q (w 0xe40194291822a 0x210c12989390067 0xe637b86f10de6 0xdd40e2834d0755) (w 0xcba0e2c0690112 0x4c1c982e70066 0x1adc35886b30027 0xe604b80390067)))))) (q (q (q (q (q (w 0x94e35d87990d49 0x32ec35581e51946 0xcc0148039093e 0x1ea435740338d56) (w 0xa404b88730073 0x4c38742ad8066 0x117415680b10e26 0x94a009c0330d62)) (q (w 0x25c65d8873183a 0x36c3be4033893e 0x1acc1c9885705fe 0x1654019840f0d6e) (w 0x4e00986b10052 0x1c6c16381eb1255 0x25c4598c97093e 0x4c2e6403382da))) (q (q (w 0x328c59b86a48027 0x25c65d80130d56 0xcfa0f5c029093e 0x1aec693842b088a) (w 0x1acc6518a270d4a 0x215439942538d56 0x94c39181e105ce 0x1734009802903d6)) (q (w 0x1aec0a5867483d7 0x25c135803308da 0xce00981eb0052 0x1aec1738d4f1801) (w 0xcc35b82610d66 0x1aaa009c5cd0026 0x5b40e086bb10ce 0x4c01484a30c4a)))) (q (q (q (w 0x24d435d403387be 0x21520f5c0290a82 0xfd413a42539086 0x2b8426c87530c96) (w 0x1d2c129816d0296 0xb2c2a0803303d6 0x4e1ef80290026 0xce0b687531a71)) (q (w 0x1ef2009c0130b99 0x29ac2c385751976 0x9b20f5c5e308da 0x9ae0b682538296) (w 0x12dc27d82e10e91 0x127c09f82ad896a 0xd2c3c6833e858f 0x281402e42f39b06))) (q (q (w 0xd942808aaf0262 0x5442b8c57060a 0xc4c173835d070e 0xb9c3e384e5169a) (w 0x1acc02ec3df097a 0x69a098c6b7012e 0x11dc1e084dd0a1a 0x1c6c65d87f1067e)) (q (w 0x1ada182c49f027e 0x4c418286b300ba 0x17635d80290026 0x25a450f8ac30db1) (w 0x1a410780888263 0x25c16340898236 0x4c014837f058f 0xbcc35d405d80ba))))) (q (q (q (q (w 0xc8a189c541060b 0x30fa1a6c41f0b0e 0x1740098313058e 0xb3c13640138052) (w 0x4c2e6402982da 0x1765f486b28027 0x4c35643138d6e 0xcee107833a8027)) (q (w 0x2cc34883110c11 0xd96002835d8032 0xa445ee84950db1 0x35741644291822a) (w 0x70c2468c23056a 0x8141cc82db1456 0x2b3c2fc41c3822e 0x150401943978c6a))) (q (q (w 0xc845fa40338596 0x224c1ac8be70af6 0x1fba190c4fd1a82 0x222c49289d101fa) (w 0x178c165854108ea 0x1cc10481ec86b3 0x1ce2a7816905a2 0x1aaa0f6c3531561)) (q (w 0x9962ca840f04ca 0xb3c10083931181 0x1c4c00985b308ba 0x1044132870d0822) (w 0x155400e86f884cb 0xb0a00ec59506c2 0x2c440f87111776 0xe6405887128733)))) (q (q (q (w 0x171c09285790b52 0x175400e86bb0512 0x207a00ec2650026 0x2c4429485ef0566) (w 0x8042d9848104cb 0x1ac435b809f0026 0xbfc58a85ea8733 0x2c9c34782b3018e)) (q (w 0x1e0c40f439f972e 0x74240839f0e5a 0xfa1d5c0130732 0x30cc2e48a0712da) (w 0xeac35d87111942 0x4c00e821b0162 0xc7c42a403f8732 0x32842e482b5063f))) (q (q (w 0x1ccc60c8a07172e 0x7410d803f0e52 0x118200ec3990026 0x1c403d403f8616) (w 0x1d1c232810d1972 0xbfc2a2407181b6 0x1ee1fc83fd0b12 0x1c21ccc0a71a5d)) (q (w 0x1c435543ab859e 0x207c41182b30222 0xe7c00e801308da 0x76009801d08da) (w 0x1c659380c700f5 0x173435a801d0d6d 0x1ee2248a08803b 0x1aaa1facb170ced)))))))) (q (q (q (q (q (q (q (w 0x164426a446181b6 0xc543cc44658ed6 0x24294817709be 0x165420783c51622) (w 0xc8c24f80130402 0x306424086a50d66 0x934009801d1946 0x5de35d85b30e9e)) (q (w 0x2ebc24087830f91 0x5dc4b68ca10732 0x4c3a78c750436 0x11920bbc6b70d62) (w 0xe664ed80db0b16 0xa0c40f82b30d56 0x74009846d0b2a 0x55c3fa401d82ee))) (q (q (w 0xad40b28baf0bfe 0x1a3440f86a9014e 0x7410d8ca10402 0x762e686b70026) (w 0x4c2d9820104c9 0x55e35d84810d62 0x14bc00a813503ad 0x804310827f173e)) (q (w 0x1e0c35586b517e2 0x55c3d0802112da 0x4d6240801d0026 0x62c12e8037170d) (w 0x118c0a884131332 0x12241b4853f0a06 0xe4c1008ab70fd6 0x4544b6878317e2)))) (q (q (q (w 0x1e820a8c3df0baa 0x5420bbc01d09e2 0x5dc0098157097a 0x120400e81350f42) (w 0xa8c44f41358d62 0x153418a867882a3 0x9c130415788da 0x29520bbc6ab0d76)) (q (w 0x2ec10b41d78d8a 0x85e3c9800f053a 0x4d423683ab0025 0x7840bb42658d56) (w 0x5de00e813504ca 0x48c15980ef042d 0x9fc40f842b0e7e 0x7435a86bb0626))) (q (q (w 0xa041b08135087a 0x16540098177049a 0x3314159867a81df 0x1ad4352811d0d76) (w 0x3bc009813502ee 0x4763c9822e81df 0x3a0abc157166d 0xc8c42581730292)) (q (w 0x1cfc15185cf00ee 0x47406c815680ef 0x74626831300ee 0x3bc09a846d090a) (w 0x5dc126828101d6 0x2d200ec5950026 0x34dc15c80a50156 0x357c4b68201103e))))) (q (q (q (q (w 0x78400986a50d76 0x5dc09a80ef003a 0x1abc35b8013031e 0x34f45a3401d8162) (w 0x24c2c240779a2e 0xdac05985a30cc2 0x315408a860f0bd6 0x59415982b50572)) (q (w 0x207c346839f1046 0x804497821b03ba 0x7600e86ac8127 0xad422a8b270301) (w 0x6fc269865d025e 0x1f84148881f0032 0x86c65089630d1a 0x11ec0728010814b))) (q (q (w 0x2ce5d5818a8157 0x1aea05ac2550db6 0x255435d40e5947e 0x1ea415980eb8d5e) (w 0x4763d480ea81df 0x19f40e784230be1 0x17240928bdb0586 0xf2414484a512da)) (q (w 0x220405780a709a6 0x4c00e855b0baa 0x51c007413581de 0x62c19389b8828f) (w 0xb0c1af81cf08c6 0x123c5308d630916 0x17544b686ab0042 0x3bc09a83df0026)))) (q (q (q (w 0x18fa077c6b10b9a 0xdc0c3812507ea 0xad45cf8b2702b2 0x1cb209acc750572) (w 0x2c2c35d415792aa 0x74009813502ae 0x25620b9c0ef0566 0x1aec4a18d830696)) (q (w 0xacc00e817302ef 0x215465080c482e7 0x31610d84a50b92 0x17220c0c31116b1) (w 0xc4433e885517b6 0x171c2d18986837f 0x6020b9c1730566 0xae415a863b0dca))) (q (q (w 0x4543dc86c68303 0x60468082df0e1e 0x5640c38015026a 0x1ea407286bb173e) (w 0xacc00e855b0baa 0x560b980ef0026 0x1d9209acc3d037d 0x1f540c387ff029e)) (q (w 0x45434d81af0d8e 0x6a453082990b92 0x5cc15980b1026a 0xad415c8015018a) (w 0x4c00e855b01de 0x88c046825a802b 0x540b9870c818b 0x168c5b940158162)))))) (q (q (q (q (q (w 0x1abc662846d0bd6 0xb5c00a80b10566 0x3be16786f8802b 0x4d6312804f09d1) (w 0x1bba0b9c21b1941 0x6063d486bb102a 0x6fe4b6831f0b91 0x307436182f10df2)) (q (w 0x250a0f0c4a30ab6 0x156c0df421790e2 0x88e0fb81f10946 0x88c117c2cf0239) (w 0x7dc0f8801d03c2 0x5dc0f0c013002a 0x2afc3f34177803a 0x128c2ad85d50df2))) (q (q (w 0x12440bb82b3059e 0x7dc0df81e1003a 0x742ad801303e2 0x1bca0bbc4a3002a) (w 0x4c11786f51772 0x5de0bb801d0266 0x7c40dfcc3d037d 0x4c0bb81e183ee)) (q (w 0x5de00a801d0ab6 0x307450f844f0e81 0x2ee40114223803a 0x1b1c64488e90c92) (w 0x2c400e86bb0446 0x7c40fb81bf0026 0x5dc22e87110e1a 0x742ad80130162)))) (q (q (q (w 0x85c1fb4023802a 0x545cb82b305aa 0xbc436641778026 0x7465181770e5a) (w 0xbcc2a4866c82ef 0x5dc35d81bf91d2 0x12041cf4177803a 0x55c37e8b2e842f)) (q (w 0x4c05882170e42 0x173400e81770266 0x8e011801d0922 0x742ad81e10029) (w 0x8e01181338026 0x740e080ef01d5 0x1a72075c0b10046 0x145c2b983a718ca))) (q (q (w 0x4c6c1878d067e 0x742a0801503de 0x55c077811c82af 0x4c00a81ff0046) (w 0x8c2a0830501d6 0x319438740ef803a 0x4c07580ef0302 0x3ae058801d0046)) (q (w 0x2c2c17982b31551 0x8c00e86bb0a82 0x2032077c01301d6 0x1aec09a86491832) (w 0x12f400e80ef01ca 0x3ac12680b10046 0x72011c1330026 0x39635d8023020e))))) (q (q (q (q (w 0x6842a085e309ad 0x11b40a5877681d7 0x3be01180e50d56 0x56433d82b3142d) (w 0x3bc072846d0d6a 0x15ca009c0230026 0xc5419f83a31006 0x168c41881e309be)) (q (w 0x29ac07585ed0b0e 0x7bc00985410bc6 0x11b400a80e5003a 0x1734077824d0046) (w 0x198c19f40138d5a 0x1f8200ac5410bc6 0x110c37640238d22 0x1ac435b80130f42))) (q (q (w 0xb5466785ec81cb 0x8c34640eb8566 0x3be107887c8047 0x179c03a83730ed2) (w 0x3a08eca9f0bd6 0x2592099c05f00c2 0x17b43b480ff041e 0x1cfc008813300fe)) (q (w 0x3d40758023017e 0x1e8408881150dda 0x1adc35583930902 0x15543588013078e) (w 0x34c507800e8023 0x6e41d0807501b2 0x8541598441067e 0x1bb407a8023085e)))) (q (q (q (w 0x1aec1468111022a 0x18dc1e386ab0d6a 0x4a011c0130022 0x63450f407f8f12) (w 0x142c14a86b281a7 0xbfc1ea896d14c2 0xeec2ea83f907fe 0x4c31b86bb0ab6)) (q (w 0x362c2e240eb86b6 0x1b42f785a31866 0x3641f28251001e 0xd6c2a380eb018e) (w 0x34c352873f00fe 0x4c31b86bb17ba 0xe0418b800e80ff 0x151c1d080751146))) (q (q (w 0x1bb407a809d0f12 0x1aac35a807f0222 0x1ac400980110046 0x2b3402583fe8047) (w 0xacc3d385ee8097 0x225406386ab0eb6 0x1aec009852306f2 0x4c29183790f9a)) (q (w 0x3ae15785c680ff 0x1fc35a86bb0296 0x148c1bc87cd05fe 0x10041dd864f0026) (w 0x1574194407f8026 0xb8435d86b70d6a 0xeec34f8787113a 0x1c7a07fc0130802))))))) (q (q (q (q (w 0x55e4be822504ee 0xbfc3e6807f01fd 0x1004327852306f2 0x4600983bb0022) (w 0xd7403fc11501a5 0x143449481a9000a 0x1ac435587e10d1a 0x12f400983c70d76)) (q (w 0x1baa069c0e50022 0x1d6c3fa82b3029e 0x153418a83ff018e 0x3632072c0130776) (w 0xeec20080ff9172 0x4c069801102ef 0x333400940d38aaa 0x1fc3c486a48303))) (q (q (w 0x60435d80130d62 0x137c2c385e68303 0xacc063825d029e 0x153418a85ed07fe) (w 0x441dd86ab0302 0x3040ab41818026 0x3746c48841001e 0xcca0abc16d04ee)) (q (w 0xeec200869f1172 0x4406981570302 0x18dc35d40118026 0x1a320abc01301a7) (w 0x6063f0807f06ca 0x12f41e381570d56 0x222c0d381a90026 0x8c008834d0a82)))) (q (q (w 0x107c41841578d62 0x6362a085eb0c96 0x9242c78cbb0ee9 0x1fc352842f0b9e) (w 0x4c1dd8a950f0e 0x150444581a7026e 0x1aec00882cb069a 0x4431b81570046)) (w 0x11c6b10026 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,170159961016915195970731495582821633040402),(2,30829637780736124196659219),(3,3173222820734921252885),(5,2040039),(8,9408920463562660323368),(9,17114497145),(10,9408924972111030395086),(14,140203840405625),(15,139102516093015),(16,12281348129),(17,77077286141694958757683240),(19,127008962437172),(20,9408879910273146044456),(21,21104030011617511733188256700440100908),(22,9187446939737511731252),(23,5172586446448372684998147017162884),(25,9408924972110090526760),(28,14362312789),(30,21103766337809831973864869245690937385),(31,508963389251592199),(32,1139534413534773393),(33,7674597723771606499463),(35,3173222829531484053557),(36,15436669071),(37,69521425950599287017889927),(38,896320791733747847),(39,1148550411634647175),(40,1148550411231789246),(42,77077322499184374258851895),(46,125352715100245),(47,79723788034088),(48,79723788017704),(49,75325540171817),(51,7674624745369370665000),(54,9408699751442496397364),(55,71335183677961896652873934),(56,631416523388494322508700753961),(57,1148544910317723688),(59,9408979012007151460502),(60,132503634845841),(61,631425893449107672498288910496),(63,8389402653),(65,572010482077343776),(66,4649079440771954163756),(68,7674624743720103247912),(69,572019281995743270),(72,16979378263),(73,42373645592928204113620497709947854889),(75,128108608659496),(76,9335083923479846879284),(77,309519163931329259084999598101),(78,77077212075463598836686900),(79,16980295892),(82,309519165554809391649380540457),(85,9408825852231861542964),(86,9297861642866909421589),(88,8120885333),(89,26391030841349),(90,119989097613977787367235607),(91,37783101205458675902636049),(92,117107988783156),(93,77076658781231627568717876),(94,9187478466036428415125),(95,117108525670452),(96,117107988668468),(97,569517707924792960464345858101),(98,30239120072723),(102,243207025469734916),(105,1148550410560774268),(110,968374534258720808),(111,1769964133459124242),(112,67102393526067036201074820),(113,6789226060323853017129),(114,631419243692949441487892308021),(115,1031427681042202664),(116,314473645795076566463361155104),(117,9408839381171141664838),(119,62870525914072482363588648),(120,118761685901447),(121,22542538645512),(122,15033565217),(124,38387933104204405648506956),(125,1121520016569065524),(126,132503634845736),(127,8523409190731657158866),(128,26296165957181264858595332),(129,1121518367436087502),(130,945856537599049875),(131,140204713058529),(132,8449437548705657290792),(133,9408965514404019552462),(135,38388006967750691788636218),(142,5172633491494854327282744259911720),(148,215419098289421144135301373970),(151,47832447229999),(152,4169401059303928102941),(153,80274080735272),(154,77077913371533558714646569),(155,95118829191208),(156,95118829854760),(157,125905692565544),(158,90718635196456),(159,125905154768936),(160,1040457422299242536),(161,596757225082654602035285229700),(162,125905692565556),(163,9261296962028415631494),(164,125905155432500),(165,12819292285),(166,563012083211083817),(168,8449410521610939695156),(169,76775645027646455489609894),(175,56630687752199),(176,17531416839961858464342022),(178,222105577119788),(179,100617059360808),(180,127005338427432),(181,100616522227752),(182,127005875298344),(183,127004801294376),(185,30240126902313),(187,127008694264021),(188,1035927981531652137),(189,1035923583015108649),(191,101717039816745),(192,309515841008791924677215092776),(193,47834259185671),(198,77077913371529710356758568),(199,10805452841),(200,8560118009300832780328),(201,8560081975006121230376),(202,8560118003803140194344),(203,8560118009300698333224),(204,192968183365676),(206,119860458823823),(207,563017029201076269),(209,76473007546182902513541160),(210,1148544913673674942),(214,4686035973815725793318),(216,77078208559968937301237943),(217,12819341489),(218,69825900978223),(221,76473450452707501073137704),(222,30226466282644251840389124),(223,9408979020804116897844),(224,1139543212379906260),(225,508962839495893009),(226,39881383598817348051967330852317307016),(227,572025879065714767),(228,97927603583770077453402161),(230,1130504673217904692),(232,30239925592079),(233,61026586763311),(234,309515236176947235888436674588),(235,574473397053855650222317936692),(236,38387453335714109019439118),(238,563012079385419817),(239,136905372803112),(242,1044961021859438645),(243,454910295165706269),(244,71335183677941002307018804),(245,9408924972660920426711),(246,1135039063399112893),(249,508963388110790697),(250,1044961018638213205),(252,563012081197359145),(253,3020161041),(254,631422265675209359268372324404),(257,1117018609252900881),(259,119687788433222472697184272),(260,97318524297256),(261,132503030849576),(262,9408965509455546138823),(263,97318390079528),(264,132503030833192),(266,132503030603816),(274,12282388532),(275,842263300809064500),(276,12013690932),(277,68726724927508),(278,69521167556555819269013545),(280,7583539217),(283,17046102064),(285,631425591586632689060641669276),(286,572017632728244265),(287,122060287959187),(288,1139534965237276850),(289,846777896961876020),(290,846777896961998900),(291,828760198978109492),(292,846774597487591476),(293,846777896022474804),(295,31133049872302542757879812),(296,3959873568),(297,828762948696850557),(299,463909248687333417),(300,532371042199193122554918633512),(303,8449568153646620778548),(304,15301845105),(305,68727060865060),(307,572017631520391223),(308,8781690626611434561671),(309,8523224525002509361192),(311,8523538517),(315,101717106917416),(316,972895731106570423),(317,136901614297128),(318,2287643987311497232388),(320,136351858475049),(321,136351857418281),(322,1819522976182550572),(324,8389042212),(325,69822948237338),(327,125352714608681),(329,136904835899432),(331,1040457421293019176),(332,6509895697),(333,16913301617),(334,70126147029240944149037108),(335,139100906020916),(336,139100905914525),(337,103915459944500),(338,1139511322648936488),(339,139100905775156),(341,572013783833829431),(342,8560320698771720609877),(344,69827377741879),(351,574473397238435683150463270964),(353,4648863265240792809516),(354,132506789388328),(355,8523427155093662105640),(356,33551454981412405790564396),(357,132506789404712),(361,8818584112558756855958),(365,62128917037073),(375,1121522215793655848),(379,9408875429215654813886),(380,8449581681490282053765),(382,34155696606866874814832718),(388,1148539962515521686),(390,136901613223976),(391,1144053407936053374),(396,68727664525357),(397,596758433491956377602642804886),(398,72845455315073572302602373),(400,2535581005736672333254874605404200),(405,959370085729984564),(410,85767611654165),(411,224306412503116),(413,62568294459168825069862952),(414,136904298946775),(417,1148557009375387700),(418,563017030140936269),(419,77077581330138584218648710),(420,8892375604549393973412),(423,1148554810285105371),(426,8389533773),(427,69827377602630),(428,1148550411634614312),(430,207990551285516637873866186770),(432,1117024664621465641),(433,69827377619015),(435,9408875427566454497470),(437,224854020571180),(438,69826572378191),(440,16322454144871829971550214),(442,7637744768020833730696),(447,16107995261),(452,1837530776884428881),(455,572019281996005463),(456,53331481591825),(459,119989651124386389173518340),(460,77077544396111991228793015),(461,2751701009),(463,77077212323131885353345065),(466,123709689569425),(469,631421964071223009182487937065),(470,97927603583770077453484102),(473,5172640921855542077620071496843420),(479,8412688192238989238404),(485,46734478835718),(486,46734747541509),(488,10805035056),(489,123709488275639),(493,1026889442101305385),(496,3800470684180291043351),(501,4169428085301752004614),(502,1148557007697666261),(503,9408771827179080302737),(504,1080992019110461481),(505,69520577224711166858862737),(509,972895731106570390),(517,1013423728363749521),(520,16979255381),(522,8892375604548789968948),(525,4686036006804967432289),(526,572025878662987793),(528,69826370789398),(529,26391030841351),(530,76473450461726245939486926),(532,4686035973815725793288),(547,8486502182437828952214),(548,9408852906269715587232),(549,138553499181212),(560,14429642806),(564,8560320698773867495464),(569,69218862224589580804358277),(574,131956697178180),(585,140203907539116),(590,1121500773102043188),(596,563005485335617581),(597,1121500773101895732),(598,508962287793840169),(599,1148557009911996468),(600,60480052543575),(604,8191178622027387027601),(607,69827176570927),(614,9408965505606718382214),(615,628946386297930151885222052014),(616,1148544363515281623),(617,1024083),(621,7584186385),(625,1121499673590276148),(626,6778691620),(627,572019281995890735),(629,4685981958108189401125),(631,30527517006295259758608388),(633,70126146939162904421793832),(634,72846340952451042572828712),(635,20771662165439751099645084773223088172),(636,1130498624762978356),(647,37480722248663321169739820),(654,68723033874464),(657,1013431976379195590),(659,77078319244940828349309085),(664,387356301359243317),(665,68177841807444),(668,1148557008569745565),(669,631422265490741918531276832820),(673,41875347291908033343314801680727457833),(674,77078245372325211486478377),(680,1044961016020508725),(681,13221470293),(682,140203840430263),(683,9334881264244320534580),(686,563012082741157958),(687,65289927187904615815192679),(692,69521425955105634350530710),(693,17114554551),(695,77078356138432274840223933),(698,9408970013605063614672),(703,67103352950386161659199511),(710,571987391997542417),(720,65289927034751441219412030),(727,30240126935085),(728,70126220505421030774784055),(730,846777897297674292),(731,534855084593230303423527796868),(732,9408924968811555815614),(734,828762946817654836),(735,9334881264244320411700),(737,136905372401704),(741,1085494519158833261),(742,14362288213),(743,103915527053364),(744,71335072983979505063444614),(747,3800421136335905292304),(748,572024229798355023),(749,314474552710833739215743172652),(750,8523595835),(752,596759038729724023150413791284),(753,1148550411634614491),(754,1148550411030290604),(761,4827785482278566801817606686490711),(762,216055242866692),(763,846777896962129972),(764,218254266122244),(766,279805280065951821773243260981),(768,69827377815599),(769,77078282337941882249027756),(770,1148539962314195094),(771,116558701961237),(773,138551150108828),(774,855785096552431751),(776,1121496923536261172),(777,3186967),(780,116561924366473),(781,68726255132717),(782,5704925261),(785,3318049),(788,255046176015623007008549314599),(789,4686036006804967260237),(792,1044962122311278799),(795,1148557009375387861),(796,1085493418237730856),(797,216057927548972),(798,1787975786545192966),(799,217707194990636),(800,216060075294796),(801,222105241501740),(802,55529901039657),(803,33852062992223840661471248),(806,1040432681274671254),(807,77077507516135194125549774),(808,3252549),(809,3318085),(811,16980386006),(812,1819524074955964445),(813,222657145061452),(814,3099219652964123844614),(815,217709342736460),(818,2271877492634384626566694634569744),(819,1148555360108077246),(820,140203907596463),(821,1148519072331612183),(822,139100905914420),(823,3318111),(824,1013398432549085205),(825,6494042131851214160008),(827,1955562061586669551620),(832,33853944789827131569438764),(835,8892402627798036652237),(837,9408969982263881269300),(838,3691421716),(841,16980435031),(843,68726389661718),(847,9408852906269715611783),(848,828762948495392820),(851,1035888393273663529),(863,3020234784),(868,8892402623948134940845),(869,69822142816288),(872,1085491219684565152),(873,1318974),(874,3099219652963989602310),(875,30239724216352),(877,1787976884513071108),(878,311994743623349231121865490508),(879,11953940565911384195142),(881,140203907473580),(883,247617327813474943094565208134),(884,140202699563165),(886,15033663521),(895,123710025146572),(896,1121528813736173783),(898,1139542655241158743),(906,8707908163813707718696),(907,4169401059305471795232),(909,9335097462319832473640),(911,6789203541231573303336),(915,76775276074692848965296169),(925,56631157776466),(926,1022418281489924148),(927,118208037281844),(929,69827377741886),(934,314470925601283958557255327788),(936,463909248217456662),(937,1071984270166614182),(938,572024230469492798),(939,140203706269907),(940,1026939476591665204),(942,5839167508),(943,9408924967160543158324),(945,4169369527510876241969),(947,3542202753600629358668),(948,17114325164),(950,34087612162065),(951,1148519072331612310),(952,828760198038405174),(953,1013428677844312214),(954,119861063303325),(956,5111761501465224958596606862622853),(957,7859141735599918260276),(959,3320765255823988736044),(960,16106922016),(962,959370087072161844),(963,117107988676660),(964,14295875741),(967,1121500773101920308),(968,16643711061),(969,86321663098932),(970,69825498669118),(971,8449437548707335872564),(972,16980230301),(973,1031390842704961553),(974,8043753310768959438996),(976,7584096288),(977,1040509),(978,136901613240372),(979,2056317),(980,8322211925),(981,69822679760934),(982,55528894382121),(983,8449437545957482864692),(985,5704687636),(986,572010484829143110),(987,62128917299232),(994,4685936918815998140457),(995,6778691666),(996,34088551882790),(997,56629546967087),(998,140204713033950),(999,9664012297),(1000,4685981958111746252841),(1002,9408924942419383951412),(1005,13221101638),(1006,563012082606932016),(1008,3691421732),(1009,178676679950412),(1013,62129655382057),(1016,9335097462319832735908),(1017,76473819184913245789143092),(1020,6510215197),(1022,463926291520200745),(1023,1148513574035103796),(1024,59380406591556),(1025,15905824890),(1027,1148557008570163252),(1028,1139511871331786804),(1029,7010591510958058078358),(1031,2064511),(1032,8523849836),(1033,7584096350),(1035,572025879736934487),(1036,46734747541533),(1037,8486204891529061244949),(1039,7583809577),(1040,8412417914134711410709),(1041,7583637536),(1042,69822679752751),(1045,70126147164364874680680500),(1046,136904768676053),(1047,136904768757975),(1049,62125158744072),(1050,62128917102600),(1051,68727664943149),(1052,120411020517526),(1053,6778691604),(1055,8892375604550803234868),(1056,828762947891413044),(1058,68727664648261),(1060,125352849416305),(1061,1130504672546816052),(1063,1121523865061089332),(1064,1085494519158644788),(1065,846777891794100276),(1069,71939609680689989180268552),(1071,1824027674583597088),(1072,71333560125763489279221905),(1073,572019281996029993),(1074,572017632728301606),(1076,140204713017501),(1077,116561924366471),(1081,1044961016020639797),(1084,17114554558),(1086,62870636653085369849487502),(1087,7859020123015071555636),(1088,8389042196),(1089,55617339886205989802024980),(1090,72845455256526777952116878),(1091,1126024165952250003),(1092,508963389251969103),(1093,140203706269883),(1095,47834460495901),(1096,46732801359901),(1097,68727664943205),(1098,1148541614467752086),(1100,572025878663061559),(1104,1121523864994226360),(1105,631422265453848430383857705012),(1106,495452589698629654),(1107,136904298913976),(1108,508967234589573165),(1110,21460573363691889757585447),(1111,136904298897592),(1112,4612037340983657349164),(1114,69827377799213),(1115,572025878663061551),(1116,8523409190731657134287),(1119,55531041751060),(1121,56631627227183),(1122,136905372770520),(1123,999917328065290387),(1124,38387490413869084560539692),(1125,56631157776422),(1126,34088551882759),(1129,67627347927110),(1131,8892344075504450134176),(1138,56631157776406),(1140,1148557009375502524),(1141,56630687973398),(1142,572025879736934494),(1148,60480052453414),(1149,69825498374173),(1150,6510207008),(1157,572019282331623472),(1159,631416522429119541329473060934),(1160,12819292332),(1162,56631627538470),(1165,116558702747783),(1167,9408911450314413629510),(1168,69827377872958),(1169,1148550411030347948),(1171,1130533264211607716),(1172,140202632134828),(1173,9408857406568660320428),(1175,563012082606710825),(1178,140204713033943),(1179,3136320334185749331972),(1180,62128917086216),(1182,46733808017428),(1183,136903627808952),(1188,8389238853),(1191,37480722248671019093557292),(1192,47832917008403),(1193,69825498669088),(1194,140204712845502),(1199,463924642386993193),(1200,572019281996062807),(1205,69827377897573),(1206,1024059),(1208,69827176046639),(1211,69826572116009),(1212,572013782222954537),(1213,968374535333134468),(1214,118209782145156),(1216,68726255427661),(1218,6510329873),(1220,140204712845495),(1221,33853944789819433645621292),(1223,563005483322286121),(1225,68727664844845),(1226,8523309088),(1229,8389009453),(1230,968378385771675814),(1232,69826370846779),(1236,8892262985418631422092),(1237,1085494518219399313),(1244,6107603012),(1245,56631627382820),(1249,8412688192243149996164),(1251,1139543212245352635),(1253,9335178533707510562868),(1254,7969952822021809815560),(1256,9408911461862038290630),(1259,1824027674583752780),(1260,1783495277937418316),(1261,1148536114828992690),(1264,9408965495159814340742),(1265,1080987069898653895),(1267,999917328869679127),(1269,1080995317645164735),(1272,572019281996062765),(1273,8892267488468502978700),(1274,140204511731887),(1277,56631627210784),(1278,68726255534157),(1281,463924644199129120),(1283,56628540227631),(1287,7674638256168252850309),(1288,15053007084392475664460),(1294,56629546836000),(1295,6510329885),(1296,572019282331623504),(1297,67103352950395507508174889),(1299,8389533797),(1300,130298906689604),(1302,62129319985231),(1303,572019281996005438),(1307,136905372770488),(1312,12282159236),(1313,972895731307823254),(1322,8560320698774942154901),(1328,8388976672),(1330,140204511453359),(1331,1148550411030347951),(1333,1148555360108077278),(1335,1148550411231813822),(1337,140202833592431),(1339,140203907473598),(1342,123709689602254),(1344,972894631594926228),(1346,8707709976289488240677),(1348,69827176546359),(1350,1148541614534819985),(1351,572010484694417414),(1353,1121518367436087431),(1356,69822679785494),(1360,999917328870793351),(1361,1130525566757953671),(1365,8523276336),(1367,7584202769),(1368,1135039063399170237),(1371,62129789599785),(1372,131399223476265),(1373,72845344589573134576918664),(1375,6510067741),(1379,1148518522240155798),(1380,572019281996030039),(1381,855785096552194183),(1384,139104865656919),(1387,572025875709927444),(1390,255032272667680624427061526532),(1392,9408924972660920205478),(1394,136904768757973),(1399,68727664943181),(1400,1842018980395655174),(1401,140204712845487),(1403,1139542661415051305),(1406,16617114660564635238629881849370001412),(1407,68723033915437),(1408,131957436235919),(1410,56630687997974),(1415,631422266302677912840251293830),(1416,62129789739056),(1417,37783101318059662709833774),(1419,1787975784867209222),(1422,794641),(1427,463901001746030614),(1435,15101182109),(1436,1126026365982359730),(1438,9335174030110769184956),(1440,60480052568151),(1443,16980385998),(1444,6644473876),(1445,4649011904371877331020),(1447,1148538315932745878),(1456,62127776063527),(1457,307043285955912527111399260236),(1458,10256777048639016419346),(1461,119311306784854),(1462,968378385838825650),(1463,136903760986196),(1468,53332153065540),(1469,495452587550883862),(1470,999917878961954963),(1473,222855504344242878904793227270),(1476,1783478785128718412),(1477,1148550411499913318),(1478,72846340961463739788607638),(1481,117661570228361),(1482,9408979020254293754028),(1484,572025879736934462),(1486,62129655373872),(1487,463901001410486280),(1488,56630687957060),(1491,1080933736470290519),(1494,67627347927127),(1496,572013783363805225),(1497,10773132750418941878293),(1499,572013783833829438),(1500,463926292661051433),(1503,8389492827),(1504,140204511600823),(1505,1004372540053184550),(1509,572025879736934455),(1510,60480052510807),(1511,454910295165706260),(1513,3959857188),(1514,6778740821),(1515,69825901322327),(1518,6510190624),(1519,8523726907),(1521,855785096552529959),(1523,8389492795),(1527,563012082741321813),(1528,7583809581),(1529,62129789599789),(1530,30829748429675369062522886),(1531,1564704),(1534,4685909896117984157740),(1535,572019281995808830),(1536,16980385820),(1538,16979329052),(1541,463922444504588329),(1542,240189082819664412155060797484),(1548,55529028624425),(1549,53330475032593),(1550,5704687645),(1551,8191322758105713942663),(1552,1787985681679794180),(1553,62128782958640),(1558,55531176370196),(1562,1076487319165960367),(1566,8389435477),(1569,222105241460768),(1571,55528894341140),(1578,26391030702085),(1580,5839167556),(1581,29140078370836),(1584,43985162919943),(1585,7305658333200229924999),(1586,55531041890345),(1587,9371648620261259255829),(1588,1148550411634647238),(1589,2080893),(1591,572013781216305193),(1592,243207025671061508),(1600,1085498917339480236),(1606,8523276320),(1607,119860794851527),(1610,125350030254121),(1611,9408884439714383716527),(1613,8191178622027588354190),(1614,136901614297140),(1615,572019281593229374),(1616,29140413947945),(1621,8781695141208057897167),(1625,131949918609449),(1627,9187509974189309034550),(1628,1130507972356915350),(1631,10469777441),(1633,1022421581367271574),(1634,1148557008301646014),(1636,83021651173429),(1638,16980287694),(1642,16106463264),(1648,16980287584),(1649,72542338402938074335354900),(1650,16980385876),(1655,3959857172),(1656,29140078297108),(1658,1031444175731146949),(1661,140204713058517),(1663,140202699579596),(1665,10469777488),(1667,10469777470),(1668,9408695218151759593510),(1669,1139543212379906212),(1671,57430765657770606170251351),(1674,139102516789452),(1678,56631157809239),(1679,463926292795285545),(1680,77076031227103613777657878),(1682,1121528813736173781),(1684,77077913403060406514606263),(1688,126457864577158),(1689,69826370822199),(1693,8191322743263783526545),(1697,62128917274711),(1698,67625804152854),(1701,69826572312617),(1702,68726725320789),(1704,68726255165481),(1705,1085494519158989007),(1707,9187564042126802657476),(1711,8389533741),(1712,29140346839060),(1716,118207634522244),(1720,62129789829217),(1721,6936818032816577216652),(1723,999917328870719671),(1724,9408924972111030304974),(1727,1121518367436087494),(1729,1148557009375387855),(1731,8523620431),(1732,968375087236694163),(1734,15101239502),(1735,572010482681323537),(1738,15905841277)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753257 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f9a0abc5e50021 0x1c520cdc19b0d02 0x1c9416281570a2a 0x1cb448784990936) (w 0xbfc16780110c6e 0x4c1dd80db1aee 0x14744b682c282af 0x175416f82d90396)) (q (w 0x1240868111049a 0xb3c00983bb1aee 0xcc011815701b6 0x16f2019c0230022) (w 0x30438f410d8f0e 0x37408680d5001e 0x8c019822504ee 0x3dc17b40238026))) (q (q (w 0xcc16581ea8067 0x4401188950da2 0x279c2a240118026 0x16cc35586b5164e) (w 0x4400983bb0d76 0x1adc04986aa8047 0x440098033878e 0x1bc41cf87188127)) (q (w 0x8e01180110126 0x4c01180e51999 0x4c01986ab0d76 0x8e2aa86b10022) (w 0x2e2a019c01301a6 0x1acc062814f02b2 0x1a3403f8c1906ba 0x5cc00983c70fc2)))) (q (q (q (w 0xcc01180110d56 0x35dc08d84468047 0xa64352869501b6 0xcc1dd814b00fe) (w 0x24e00980230022 0xa0c019814b0731 0x24c01180110b2a 0xce1f98d768047)) (q (w 0x1ac2049c07f0d49 0x1bb441140238046 0x4c35d86b70886 0x31600980d30022) (w 0x17b42f382d10399 0x2adc3528529017e 0xa0435b839300fe 0x4406280230026))) (q (q (w 0x46c0fe40d38b2a 0x3c06c8c1e81cb 0x1a5408d853b01ca 0x1cfc1dd8383072a) (w 0xcfc0228aba821b 0x3c06c8aa107fe 0x44407a87d501ca 0x1cfc217810d091e)) (q (w 0x4c1dd807f0d4a 0x34e06980c50046 0x1adc1c98ab90bd9 0x394086848e81cb) (w 0x44010807f0d4a 0x4c01180d30296 0x1ad2011c6b1018a 0x8c20083bb01fe))))) (q (q (q (q (w 0x100435580710026 0x1c600880130046 0xa0435a868b0a89 0x22e435584370b2a) (w 0x109c540833f05fe 0x1004291869f0f0e 0x4401180710776 0x24bc35940118026)) (q (w 0x4c1e9801080e3 0x2b82008c4810046 0x275c3db402382da 0x34e60e86ce818b) (w 0x11a072c0110d79 0x19c00740478576 0xd43558d3b16fa 0x1a5431e80470236))) (q (q (w 0xf7c2478383072a 0x2f744ec8459089e 0x3942428595081e 0x67404340678916) (w 0x19e03386ac810f 0x21e08d8abb010d 0x19c07fcc1d0d49 0xe8419f40678d5a)) (q (w 0x85455d8087021b 0x67615d853082af 0x4cc044844513c5 0x113c5be8d3b07fa) (w 0x121435b83930912 0xf0c1fd87988373 0x55c02f8061001e 0x11c35584610372)))) (q (q (q (w 0x3d435d84311b0e 0xf7c2ca87a3081e 0x19c0728111090a 0xb040e985de80c3) (w 0x32fc03086ac8373 0x1304194406180ce 0x12cc09182e1030e 0x11fc69d4067896a)) (q (w 0x161c2e987990552 0x2adc39c84fb00ce 0xd8410088730fd6 0x1a8c1c9872f0b2a) (w 0x19e00887350f36 0xc0c02c89370791 0xbec194832f0682 0x19c37d41cb85c2))) (q (q (w 0x1ad2033c01100c2 0x18435b81cd90c6 0xc40e5406780ce 0x1062018c4b50966) (w 0x16b44d0828708a6 0xba4287894f126e 0x13140c2832f05c6 0x13ec0188499145a)) (q (w 0x7cc5888d7117e6 0xe4c251803f0a56 0x218c63287208063 0x1ca45dc87228397) (w 0x18403387270396 0xfc1f540678022 0x319c39a872f1692 0xc62e080308397)))))) (q (q (q (q (q (w 0x361c3d180ad0795 0x1eca018c03f0062 0x16541b080311036 0x18403380d30396) (w 0x208454740318022 0x1c82056c03f1772 0x1c8a069c6cd03ce 0xc40698bb9015a)) (q (w 0x18400880670396 0x2adc042881e8063 0x15c100885a80cf 0x27645b1863d0a52) (w 0x361c24485fd08a6 0xe4c24f84a3097a 0xc41ef80610f46 0x18464a86b701ca))) (q (q (w 0x221423f8c9a8063 0x46c06d83a100ea 0x14d418188d2810b 0x56c0c440ad8bb2) (w 0x2143cc40d380ae 0x1e8c14c86950d76 0xc403080e50d56 0x361c023403181fe)) (q (w 0xc601883df01ca 0x1ad2023c27b0d71 0x1da407040ff8016 0x55a070c06500d2) (w 0x2143c441578236 0x72e04b84b48313 0x9ec0f0c2930b35 0x79e0ef882c83c7)))) (q (q (q (w 0x32e20f5c9111015 0x17ac58785890096 0x2c16780db14ee 0x7ce47686b68097) (w 0x5e20fec0ff0d71 0x1204025421583b6 0x33242d0404b82fe 0xaa40d142178576)) (q (w 0x27cc2ac856c8347 0x46c1d3806b0a26 0x2c006822c8447 0x8be0258a36845b) (w 0xf0423c80331a75 0x12041d540338236 0x96e5e586aa84ab 0x9cc38d816703d5))) (q (q (w 0x85c35542659986 0xfcc463813284ff 0x22669d820f0112 0x202143c05f001d) (w 0x9ca024c0491a62 0x19ca0f5c1eb02ce 0x106c359428d8412 0xa56181845e8523)) (q (w 0xb040e88b6103b1 0xeec1fd8ccc83a3 0xa846b981a683b3 0x4e40e242a9851a) (w 0xa3415482a1041e 0x1e04358413980ca 0x1ab2146c6ed038b 0x992154c6b90806))))) (q (q (q (q (w 0xa4c488827b01b6 0x9940ce86aa84cb 0x1acc3d080f50346 0x1a0cec40507be) (w 0x4e400741a38576 0x41449b8133006a 0x10142bd83af0bb2 0x2bc0d186ab0f8e)) (q (w 0x44407a883b0142 0x126c25384ff0f42 0xf7c35a819d05ce 0xaa435b84050016) (w 0x1ae420286b10d72 0x1ae4202828d0d7a 0x4160f186aa806b 0x1aec20d8bcb0d66))) (q (q (w 0x1ae435b800b0d6a 0x1ae420286b1006a 0x2c0e640358d7a 0x220401f8b168273) (w 0xfe476862b13b2 0x5560aa81b50315 0x1ac40cec1390d6d 0x1ae401a86bd080a)) (q (w 0x3d4240811c806b 0x44400585b30dda 0x1acc1498872823b 0x1e0408e86bb144e) (w 0x10141ef86b716de 0x101435880350d72 0x2bcc29c41b58d72 0x1acc24786ed039b)))) (q (q (q (w 0x21f20f1c393179e 0x27ac5808373036e 0x255449a88690ed2 0x78c303848f0222) (w 0x2dbc1c982990d2a 0x101420183df0d6e 0x33c59341e38016 0x20cc02b85f50c2a)) (q (w 0xeac355815904cb 0x2bc66a81110902 0x2dbc35d8881014e 0xf7c0f186b70d6a) (w 0xd40da86b10016 0x166201ac6b9080a 0x11c13f41b58526 0x1af401a82ef008f))) (q (q (w 0x1ae400586b50d6e 0x333413c86aa83c7 0x1ad401a83bb042e 0x85e35c800b0d6e) (w 0x68c355827b0abd 0x1acc10b86ad1076 0x1af401a83df03c6 0x1ae400586b50d6e)) (q (w 0x1aec0da82908347 0x1ad435b86bd0346 0x68e01a86b90016 0x121435c811d0f01) (w 0xbe400741e38346 0x120411f8a93017a 0x35a205ec4850dda 0x33d467f83fb1526))))))) (q (q (q (q (q (q (w 0x28417c83dd1502 0x85e35d83bb1102 0x68c268829303ca 0x1aec35c800b006a) (w 0x78c35d826103c6 0x3c400741a38d6e 0x1aac06d81d883c7 0x76600586b518de)) (q (w 0x7660ec83ed0d79 0x14140f98bfd1731 0x1ad435e862b1442 0x1aec35b83930016) (w 0x110406141e583b2 0x134410b40c3867e 0x1c40ec81e50016 0x1c635b81d90d76))) (q (q (w 0x1af42ce898902fd 0xfc35a419d833a 0x2bc132403f8726 0xf7c0ac8881014e) (w 0x952053c00b0d6a 0x29c3558cd50222 0x67435d803f0d7a 0x68c35b80710d5a)) (q (w 0xfe01a86b90016 0x1ad435e80470b39 0x11e35c80350016 0x1ec66280f700ed) (w 0x2c35b80470d62 0x11e01f80350d72 0x1af45e583d30d55 0x1aec00586b50d62)))) (q (q (q (w 0x4445fb40718d6e 0x193c236844906ce 0x1c41dd800b0d62 0x1ae401a803f008e) (w 0x1ab40da805c80e3 0x11c35d80710d6e 0x29f2023c0350d72 0x10d4407405d88d6)) (q (w 0x1c601f86bd0d62 0xff4647818f092d 0xcf4237843901b6 0xfc63786ab0d62) (w 0x2c35a8047006a 0x15a203bc6b70d72 0x36c338846f0566 0x1dc35d88811732))) (q (q (w 0x1af43568c6f0d56 0x1c435a86b70d62 0x2c023803f006a 0xfc35840718d72) (w 0x229c0d8817e807f 0xfc005846d06ce 0x1ae401a804700e2 0xfe303868c806b)) (q (w 0x18aa023c23f001d 0x1c622989d70712 0x65c25d84cf0c31 0x68410885150276) (w 0x244406d81ea80ef 0x1e6203bc27b00ee 0x82c07a85770742 0x2cf428882a1191a))))) (q (q (q (q (w 0x13b43d1803f0d76 0x1dc355403f8e02 0x2c35e81e7007e 0xfec061403f89da) (w 0x5fc06d8a431072 0x2c1dd84031142 0x84c25c407789da 0xcfa019c4790066)) (q (w 0x36c04280330446 0x1a543528c6f0d56 0x1dc3568299183a 0xfc35a86bd0d62) (w 0xfe005870109da 0x20ea03bc4530efd 0x9ec35582bb000e 0x79c35683df0b86))) (q (q (w 0x1e01f86bd0d66 0x28441c83fb0f39 0x31bc355823901b6 0x4ac35e800b0d6a) (w 0xd401f86b3000e 0x1ee35c84030776 0x1acc03d8bb90d59 0x2c01f80070d6a)) (q (w 0x77a003c0350d72 0xfe416893f0096 0x360c3cc86070469 0x9ec355821b007e) (w 0x21cc35d404b946e 0x77c01f86ad0096 0x1e64303883a8097 0x1aea03dc6ad1b06)))) (q (q (q (w 0x1acc03d80a7987a 0x12e01f86ad0096 0x2ee4359407b845e 0x2c35a804b00f6) (w 0x1ae4003803f0d5a 0x15343c44007806a 0xfe24f81ca806b 0x127c0b6809709b1)) (q (w 0x1342c389e08097 0x142026c4d90ea6 0x2e32028c2cf0876 0x141c2e4407b82da) (w 0xeb429687e2815f 0x9f2061c5670aca 0x19743f0418f8db6 0x6864b6877e833b))) (q (q (w 0x14540be886b0975 0x5f616284f50276 0x1ad20a1c3490285 0x1e020d1c00b174e) (w 0x1aba0d8c6a5022a 0xe9454641cb800e 0x1c32b86ba83b3 0x79e12d80fe83cb)) (q (w 0x8c40ecc1d90d29 0x79c35e834f03d7 0x223c35641e7880e 0x1ae40f281e703e7) (w 0x79e00386af051a 0x1ae40f9827b115d 0x7620f9c0070d5e 0x101c35e834f0736)))))) (q (q (q (q (q (w 0x223c35686b90f46 0x7940f980070d5e 0x1a9435b828d03ce 0x116c589890a83b3) (w 0x2e6415e82b706da 0x7620f2c201071e 0x1c220f3c6bb0886 0x1abc3d481e7013e)) (q (w 0x10d435d41e7800e 0xd5418386e683e7 0xf1c07f81e70726 0x1ae400386af0d62) (w 0x79c251837e8417 0x1adc35888130416 0x82c21b81d88417 0x82e557869483b3))) (q (q (w 0x1d745788c6111d5 0xb8c2288455066e 0x1ab41d88c590e76 0x1ac40ec83070726) (w 0x1adc0fe80070d5e 0x85e0ec86ac8427 0x984149855118b1 0x1ae40f381cb042e)) (q (w 0x79c0f281fc8397 0x79600386af0396 0xf3406481730201 0x7f435683b1164e) (w 0x7640e580070d5e 0x1aac3d38bc08203 0x84c0f281010d7a 0x166a080c6b703ce)))) (q (q (q (w 0x151c68a41cb84f6 0xcfa0ecc43f0f9a 0x10cc21386ff11ae 0x33d46ab41e5880e) (w 0x160c3da41e7867e 0x29bc2a38d288427 0x8d436a87e0842f 0x115c15542238436)) (q (w 0x1af40e586ab045f 0x7f435c810103be 0x1aaa118c0070d5e 0x115c47241cb8396) (w 0x232a12ac0070d5e 0x1ed41dc837102b6 0x1abc18387c508ae 0xc1c1098255000e))) (q (q (w 0x8c435c800b0d6a 0x56e35e80070d5e 0x12ea109ccfb0201 0x4ec28a83830fb6) (w 0x682118c3070c72 0x5743e440af815e 0x8c435980af0572 0x3fc0e582130d76)) (q (w 0x56c0ef80070d5e 0x24a40d486b90202 0x113c22884550cd2 0x4040ad80070d5e) (w 0x1c47286ae815f 0x32406582228343 0x72c0578a1f0342 0x77c00386af01fe))))) (q (q (q (q (w 0x2be35686b90202 0x1aca064c3bf001d 0x93460c817f146e 0x12c2065c1010d72) (w 0x161c24c85e90a52 0xb3c2b58a7703ce 0x40435c80070d5e 0x1b720bfc0cb0d56)) (q (w 0x156c0e5c45108aa 0x4042ea80070d5e 0x2b1c021817a8427 0x68406387ad0432) (w 0xe9c08d806b13e6 0x261450f86950d4a 0x29dc19f83410426 0x40400582cf0ad6))) (q (q (w 0x1acc06586ab0d72 0x7f4057815b02fe 0x77c57240438d5a 0x1ae35c86b10202) (w 0xa3a057c1f30d61 0x404203859909da 0x1ac403580af0d72 0x1aca021c6ad0086)) (q (w 0x1ae40038409118a 0x12143e383c70202 0x1c35780430762 0x50c01284ba80d7) (w 0x84409d851502fa 0x11d421d86691252 0x9bc40c86bd0d4a 0x77c1d883c7049a)))) (q (q (q (w 0x2c080806b0d62 0x1c35780430d72 0xcd2012c6b9020a 0x9bc61686bd0a4e) (w 0x9435981df0822 0x1c03586b10d5e 0x32c02186b90202 0x1abc1378042804b)) (q (w 0x1d7402140af800e 0xcd2003c0070d5e 0x2bc35e800700a2 0x10c03586b10202) (w 0x312003c0250d56 0x74c0e8402597ba 0x1c447640438436 0x1abc221806080a3))) (q (q (w 0x203c35880070d26 0x1adc35a87a1197e 0x92035c6bd0d62 0x14435d8443197e) (w 0x1845ef864306d6 0x14ac27386af17e6 0x1af41c9806b1592 0x9600386b70d62)) (q (w 0xc600380310d59 0x1ac40188af70d75 0x1aec04886af004a 0x1af443186bd0f46) (w 0x9635b80250d62 0x17b2028c3b71695 0x34844724035806a 0x289c0ea406b860e)))))))) (q (q (q (q (q (q (q (w 0x1ba401a4071878e 0x1bb403886ab0296 0x1ac435b81c500fe 0x1abc00e83c70a66) (w 0x1ad400380250022 0x1c618086de806b 0x7e4052896d00cd 0x1adc1c985d5006a)) (q (w 0x741e385330d62 0x1c01280110d5e 0x72430d8284806b 0x30c0de86511186) (w 0xcb400b865f0cb6 0x6142eb8160802f 0x266c03e84c70076 0x159c2bc8d450a5e))) (q (q (w 0x1e84577896d0ac2 0x2e8419680170a06 0x350c01a8889060e 0x1ac435783930a66) (w 0x7400883c70d6e 0x28ba00bc007004a 0x12fc1c3838d01f2 0x8e200ec4e7057a)) (q (w 0xa52012cd6109d6 0xaec5448bff0b56 0x22b426240358a56 0x83c279403b8986) (w 0x3401783bd1256 0xd1c64b854d1726 0x50404b804b052e 0x1832006c16d093e)))) (q (q (q (w 0x10c41d2402f82ea 0x1f6090846f0112 0x23243bf87cb1241 0x71c5eb835715ae) (w 0xbf2044ccef060e 0x10c0dc8c230b56 0x37a021c825097e 0xb64076808f082e)) (q (w 0xa2c2ee86330d1a 0x23340218bf502c6 0x86c3d582bb17e2 0x1fc461a81528087) (w 0x127c04b804b0482 0x8e410c812302da 0x1aec0038011046a 0x20ec359408f8d6a))) (q (q (w 0x5c1e986ad011e 0x29621e8606811f 0x10c35583d3011e 0x1adc00b84850d76) (w 0x1c35780110d7a 0x1abc00886bd0f46 0x2444074043800e 0x2bf2057c043011f)) (q (w 0x2f9c29281a9000a 0xfc25b84fb06a6 0xc84359849f012e 0x1f8409781230032) (w 0x1ad435b821b0d1a 0x82a002c0910d76 0x1adc025800d0a52 0x158c1c38762801b))))) (q (q (q (q (w 0x14a42f4404b8ac2 0x2f9c2d185a70096 0x11f427e889305ca 0x1aac0a5800d0d66) (w 0x1ab405786bd000a 0xf7c04880b10d76 0x1adc00386b50086 0x28bc3378034800b)) (q (w 0x281c15d88a90c86 0x5c5ef84850436 0x1abc00886bd0a56 0x3600286b7000e) (w 0x15f42c084bf0075 0x2f7c01282350a56 0x1c00886bd0a56 0x1f419a40258d6e))) (q (q (w 0x1aac21a86ad004a 0x1a5435d84bd001a 0x1af42958017155e 0x1adc00286af0022) (w 0x4435e87a3000e 0x14ca006c0070d5e 0x1435b80b1102e 0x1f82012c00d000e)) (q (w 0x86c3468a070136 0x1435b80b10a66 0x3aa01dc00d000e 0x1aac0a5804388ea) (w 0x14cc18380170076 0x3400380050162 0x8da002c0250d7a 0x1410080070022)))) (q (q (q (w 0x338c002400d8d6e 0x1414180a501b6 0x5c1e980070b2a 0x1e8c35d800d0d56) (w 0x1c35780110d7a 0x188c0518118801b 0xad415c81650252 0x1742012c7e10d1a)) (q (w 0x8e427d80d10246 0xfa201dc22b1106 0xc9463883e700a2 0xe340e7818b0846) (w 0x77403382c3070e 0x25b41008c55103e 0x94355802f0076 0x1acc24f82030f46))) (q (q (w 0x77440f892f0566 0x12142ca828319aa 0x1aec35a80050d6e 0x3405886ad0122) (w 0x143a012c007002e 0xf4c07186ad1772 0xa0c242801d01b6 0x1aac100890b0b2a)) (q (w 0x2adc1c68bdf18de 0x1abc00886bd0a56 0x1c0028017004a 0x2c4299402f8d6e) (w 0xbe003802f0077 0x144af85790b8d 0x940068307005e 0x1f2c046800080a3)))))) (q (q (q (q (q (w 0x14ac5cc8811114a 0x2c41b68bd70112 0x5a000c307000e 0x1af40a583070086) (w 0x94017800d0002 0x14435586b7000a 0x35e41bb8c688003 0x360268022800b)) (q (w 0x1aea00bcbdd10bd 0x5a011c1231a16 0x25c43214017822a 0x8d416f80170afa) (w 0xc422186a5197e 0x9600380110d7a 0x70435982e71279 0xbe00083d30d5a))) (q (q (w 0x33bc01780250d61 0xbe10c899c804b 0x1aea021c14b046a 0x1aac0b68043004a) (w 0x9635786b50d1a 0x8e456b80230d65 0x1ad40128001188e 0x1c35780110d7a)) (q (w 0x9600b86588047 0x1ac4021c4430d4a 0x1abc00886bd086a 0x10f4358404d800e) (w 0x8c02680610c0e 0x1af440780070d5e 0x8e00386af0022 0x1ea026c5af1555)))) (q (q (q (w 0x13435582cb01b6 0x1ad400080230352 0x1c35780110d7a 0x1ac2028c08f0047) (w 0x1ad4000818106b2 0xf1c01180910d76 0x1c02886bd0026 0x5b40a5800c80cf)) (q (w 0x632006c5410596 0x6a43598769000a 0x1aac3f08067025a 0x1aec02886bd001a) (w 0x1ad401183df0122 0x23433b40058002 0x18ec30a8b650006 0x233454c821b140e))) (q (q (w 0x4435e80050576 0x33ba001c0070d5e 0x2a6447d8003033a 0x4435e82bb119a) (w 0x1ac41e380070d5e 0x22446024003886a 0x86c00186ad00c2 0x1a52001c0070d5e)) (q (w 0x1a940c4800d963a 0x1af400086b1004a 0x1aec21a80070022 0x9660e8c008047) (w 0x14635680610d62 0x1aec00186ab0046 0x1af43d180070d5e 0xe00386af0022))))) (q (q (q (q (w 0x131a011c49b0951 0x17640a7865f1842 0x8642be8581133a 0x28c05481ab0466) (w 0x33c416f8bdd12a6 0x1860d48911022a 0x62434a80f503f5 0x10d435880610d4a)) (q (w 0xc02686ab0002 0x1c00886bd000a 0x1c35780510d5e 0x1abc00886bd101e) (w 0x86c57f4003800e 0x17e40898206809b 0x254416c82d70446 0x1f8400c8add049e))) (q (q (w 0x86c0af8a070d1a 0xa2200cc0070162 0x220400380b10cba 0xdc4e640518d2e) (w 0xcfc2a38051123e 0x22040508441085e 0xca201bc697060e 0x1ab2028c38b1292)) (q (w 0x64355814b006e 0x42ad87a30d7a 0x1214206807f0126 0x2c429983df0b2a) (w 0xde00380050006 0x2f3419f85290d0d 0x8c42f2844f08ce 0x32e42f44061858a)))) (q (q (q (w 0x2d0448a8529029e 0x1ac06380610d66 0x1af401b86b114de 0x64355814b0f46) (w 0x2c429980010ab6 0x6600380050006 0xde2d2819f0f69 0xcb424384d30e75)) (q (w 0x3d4217815700a6 0xc1c00084850126 0x14cc00c851d0d5a 0x1c00180050162) (w 0x1acc2bd899280cf 0x29bc22780610e76 0x134355814b0bca 0x19c35887a30d7a))) (q (q (w 0x2c429980190352 0x400380050006 0x48c68586b28007 0xc00087e11832) (w 0x1384216806e800b 0x13ba00cc519093e 0x87c00d8271029e 0x191411c8219043a)) (q (w 0x64359812b0f5a 0x1aac4d580db0c9a 0x414c80050d2a 0xc01885950506) (w 0x354c2124005800e 0x6e6a98b468033 0x6c3598c6519c9 0x1ac200dc0030002))))))) (q (q (q (q (q (q (w 0xc2002c01b000a 0x1c00886bd0086 0x10d401286ac8037 0x1abc35d801b0d62) (w 0x1abc00886bd0f46 0x14357401b800e 0x53c01740058d76 0xb5c0c382330566)) (q (w 0x1af463781f70d56 0x49400386af0022 0x1435a80030036 0x53c0a5899c800b) (w 0x32840d686ab0432 0x1af400d800502e6 0x1c00186af0022 0x1e40318086800b))) (q (q (w 0x18c403a888b063a 0x13c24f84e10906 0x354408d86b31af2 0x24c14c842f0d2a) (w 0x2c429986ad07be 0x150400280070006 0x4d200dc6b50002 0x13841ce81a5042e)) (q (w 0x1ac414780259af2 0x1ad41ef80010036 0x1c00180b10a66 0x2c42998c6b000a) (w 0x190a00dc007000a 0x1dfa017c8b712da 0x19940cd805b02aa 0x2f4c2ed403186ae)))) (q (q (q (w 0x196c01780310256 0x2c45eb81c706ae 0x2842017c307000e 0x2c44c586df177e) (w 0xdac32a8307000e 0x10e1838d088063 0x10a401b805b0cc9 0x71c1ab802f0046)) (q (w 0xc1c00380b117ae 0x7c43e582d68047 0x171c29e8bac805f 0xc41b583310d12) (w 0x1eb2011c02312da 0x8c3fe89150c52 0x315406688ea8047 0x7dc0698583043e))) (q (q (w 0x49462d81731942 0x6c183802f0046 0xc00280b10a66 0x600380010ab6) (w 0xc3a001c9111339 0x4c38540058026 0x11c42ba8a6a800f 0x232200ac015073a)) (q (w 0x17d200dcb4117ae 0xf430a81f70166 0xc2c1108095019e 0x25e429b87ab04ba) (w 0xaec11e853502b2 0x110c3fc86c68047 0xbe00f87130726 0x9c04280330ee9))))) (q (q (q (q (w 0x1a92018c00101b6 0xde221803391f6 0x4435e84350d62 0x168201ec01f0d5e) (w 0x14ac15d8421018e 0x110c3768716809b 0x1adc3588c9f0f2a 0x1abc00886bd0576)) (q (w 0x1aea030c435003e 0x1e1c084403d807a 0x1aac033c27701ba 0x1aec00f86af007a) (w 0x4033403d8002 0x66216801880cf 0xe0c0bd81db0635 0x3334247847f1542))) (q (q (w 0x8941dd80990006 0x1ae00080db0a22 0x156c00c80230d69 0x18400886bd003e) (w 0x5c35f86588033 0x8403580bf0d4a 0x1aac01380110d7a 0x1ada00bc0010032)) (q (w 0x9c35a801710c6 0xf435d80190d56 0x338400080110d7a 0x1aec00f86af0d76) (w 0x1ae45b581b4802f 0x6d200cc3df002e 0x30417c403d8806 0x1af409c8ce080c3)))) (q (q (q (w 0x2dac46286b707da 0x1aec1ef80170d72 0x5c35c40198032 0x1ae1ec8414802f) (w 0x1be000830d03c1 0x28dc35887c50f49 0x1bc00586b51a4a 0x1ac435781a30002)) (q (w 0x6435d8017086a 0x15bc1be8ccc8033 0x144427688e903b2 0x1af42218cbf0f02) (w 0x5c21a86b10032 0xa7c4e340178d76 0x1e8c00b40198002 0x1f66ca803e80f7))) (q (q (w 0x95a042c52b1511 0x443f40878566 0x40a484728113 0xfc0f684b6811b) (w 0x4fc00b85c1012e 0x144320408f8002 0x95c15c853d0d0a 0xc1c47c845508a2)) (q (w 0x15c2028c1591816 0x27842d186031006 0x13c09a854106de 0x13844288d7918d2) (w 0x5940c7404f8002 0x24e432f865b00b2 0xc1c3a8409196f2 0x16c0ff8b9e812b)))))) (q (q (q (q (q (w 0x26e4f18c628133 0x2741d08a0f050d 0x1a540ab811b00ea 0x10bc35880fd163a) (w 0x120c09f80bf044e 0x2c742eb409d8002 0x46c07740a38d62 0x1a54318852506f6)) (q (w 0x25c01f854d13a2 0x28c35a81c3093e 0x120c04e86b70726 0x1a942178441067e) (w 0x5c09f85c100fe 0x1af400886af0d62 0x27600086b900f6 0x1ad411886e31b19))) (q (q (w 0x4435782c5002a 0x81405b82d68147 0x2942ae85d6814b 0x4435783c7060e) (w 0x64a052c6b70d7a 0x20ac34a816f00be 0x149419584db036e 0x23c23484fb06a6)) (q (w 0x1ad424f8097007e 0x170405186b7014a 0x400b86bd027e 0xfe35c807b013a) (w 0x156c028804f0d69 0x1af400886af049a 0x1b9c2bc8844809f 0xc1c6058ba112be)))) (q (q (q (w 0xd6c0de405f8726 0x216c048878900b2 0x1fac35285290a06 0x350c03f8201156e) (w 0x1ad424f839303f2 0x1ac402786b700be 0x1ae400886af007e 0x1af425183c7002e)) (q (w 0x21c021404f80f6 0x9435a8159060e 0x2d431f40258d5e 0x15e410082b5106e) (w 0x1a9c4af82570a5e 0x1abc25e8307012a 0x194c038405f8022 0x1fac0b282c90a06))) (q (q (w 0x1c615a81f9156e 0xe341c38d5f1161 0x207c15c82b500e2 0x44357805f078e) (w 0x9435b86b90d7a 0x1af4008803f009e 0x1ec00b84a30d72 0x8a405c8246804b)) (q (w 0x13e2c7883e807f 0xfa02fc00100c1 0x10043b9403f8002 0x19e03386aa80c3) (w 0x52c139816b0f0d 0x5c35582770212 0x1a5c35a40718002 0x1aac0388027018e))))) (q (q (q (q (w 0x403386af002e 0x1a94018869480cf 0x2b403f86b7083a 0x1ad435e86b110c6) (w 0x1abc0338011002e 0xc600086ab004e 0x17c355897d00c1 0x9435780310802)) (q (w 0x18601286aa8063 0x2f5c1ab89950efd 0x1c61838a1d038e 0x1af413a814f0085) (w 0x89401086bf00e2 0x9c35a80010296 0x35142e340438002 0x1ad41838043018e))) (q (q (w 0x19c00b8061004e 0x960008031004a 0x6440ca81b31595 0xc6000816b04ee) (w 0x542012c0250d71 0x11a021c001017e 0x1d0c22780479526 0x445087a50576)) (q (w 0x9402f801709da 0x1ad404286b680c3 0x169403080678d56 0x186012800b002e) (w 0x1ac435b80bd1045 0x184462803d0d7a 0x174023403d804a 0x1abc02f803d067a)))) (q (q (q (w 0xf601283c716de 0x439f81e30f11 0x1760da8024808f 0x1cf417a8ab10969) (w 0x400b85c1053a 0x13b4027804280bf 0x79a021c001004a 0x1ffc37189f50b0e)) (q (w 0x4012842f0086 0xe4c05f8d028087 0x1ac42e186b700be 0xc34149813f057e) (w 0x4012805d080e 0x2c3e286b4809f 0x47c2c6869480bb 0x17435881e50222))) (q (q (w 0x176012804f007a 0x1694012800b00cd 0x9200bc05d002e 0x85404d405d918a) (w 0x2c07083750102 0x17e03a811b0906 0x224029808d001e 0x1adc35e8695106a)) (q (w 0x2fc220842f067e 0x31c04c8307090a 0x13c00b805d012a 0x6c4000803d004a) (w 0x7ac352406180ba 0x1adc35e834f086e 0x17401280610d62 0x9400586b5002e))))))))) (q (q (q (q (q (q (q (q (w 0x21e467a841480bb 0x113c159892314ee 0x10c3528a1f157e 0x1ac400b86bd09da) (w 0x4012805d080e 0xd0402f833e8087 0x22400788131712 0x23436d80bf085e)) (q (w 0x1fe402980590d4a 0x10c35b8393106a 0x26404a8695018e 0x1ad435e86b1060e) (w 0x2c01e805d080e 0x400b804f004a 0xc400740178d56 0x97c09f80e7007e))) (q (q (w 0x40128c9d044a 0x3a018c0250526 0xb3c3b780d10f1e 0xf60008c9d044a) (w 0x12742de806b1221 0x97c276884f1482 0x5c0128c9d044a 0xacc255403f8002)) (q (w 0x804000802105ba 0x3274112825f0d6e 0x5c0188025007e 0x40f440178002) (w 0x941538d06804b 0x1aea012c0010a22 0x1af415d802503ea 0x1ae435586ad0026)))) (q (q (q (w 0x4162813f002e 0x32fc09886a4804b 0x25c1698caa8063 0x13435a8799093e) (w 0x1adc1538259081e 0x1ae400986bd0576 0x408d86ab002e 0xb1c5cc86b4807f)) (q (w 0x1a54018803f0d76 0x1af415d82db0f2a 0x1aac35686b70026 0x5c35780250d72) (w 0x288a012c001090a 0xfe15d81591786 0x1aec2a985cb1021 0xfc35a8d530f32))) (q (q (w 0x4c35e8033081e 0x1ae435586ad0d5e 0xfe0128485002e 0x2044490896d021d) (w 0x9401f8cb28087 0x1aac00b80130d7a 0x226401d40258d72 0x5c00986ab0d7a)) (q (w 0x15c5c14025804a 0x25462c845508a2 0xfe1d8873b173e 0x14ea012c0250d71) (w 0x1ab2026c0010236 0xcc35e404f802e 0x5c59e81bf054e 0x1abc35d86b70002))))) (q (q (q (q (w 0x15e012804f0f52 0x9402b87a5196d 0x218202bc7a30002 0x1f543af81450a2a) (w 0x2c7434a84810926 0x161c41f40598002 0xacc24084930bd6 0x102402c86a5157e)) (q (w 0x13b402b86bd118a 0x40128485002e 0x75c12540578d6e 0x15a02cc001002e) (w 0xa4c02c405d8f42 0x166000813f061a 0x16443181cd0d79 0x1abc35a8cbf054e))) (q (q (w 0x9400586bb0f52 0x402e804f00ae 0x1cfc099819680bf 0x167c2e784090412) (w 0x4fc186829300b2 0x83202cc001002e 0x5e41568c630b0e 0x3643028309028a)) (q (w 0x15c2ad80250016 0x1de2030c0010902 0x1e4c00781490aa6 0x1cfc2e0811100c2) (w 0x18600080570ab6 0x162033c1591065 0x9465f80f500c2 0x2a8c0854061890a)))) (q (q (q (w 0xff2035c48101e2 0x1ac007804900da 0x165c1b3876900d2 0x156c012800b00c2) (w 0x1cfc07a811100ae 0x42428481197e 0x318c2c5820c8093 0x51415181790bee)) (q (w 0x2c06c86050612 0x120402b855b004a 0x212c08540618002 0x1e4c00781490176) (w 0x19c029804900c2 0x1abc35e873f0902 0x164100803f10c6 0x17c35a8cbf01ea))) (q (q (w 0x2c242805d0222 0x13c02b855b004a 0x6ea012c6ab0002 0x943588b47073a) (w 0x4123403f8002 0x14e00082448093 0x92a02bc0010491 0x405f40598002)) (q (w 0x17e00080c080bb 0x512030c0010449 0x415340678002 0x1c6000855680db) (w 0x127203dc0010b69 0x42de40818002 0x22600087a4810b 0x1842046c0010b7d)))))) (q (q (q (q (q (w 0x4271408f8002 0x266000866c8123 0x1cfa04dc0010d41 0x4345409d8002) (w 0x2a600083428147 0x1d62057c0011395 0x43af40b38002 0x2de000877a816b)) (q (w 0x90a05cc0010f1d 0x43cb40bb8002 0x2fe00087ae817b 0x1fca060c0010fa9) (w 0x43ff40c38002 0x32e0008806818b 0x12ba066c0011011 0x43c240cf8002))) (q (q (w 0x34e000883e81a3 0x9a06fc0010f0d 0x42f040278002 0x38e000884081c3) (w 0x214a075c00110a1 0x464e40ed8002 0x3c6000879281df 0x11a207cc0011145)) (q (w 0x418640fd8002 0x416000813e8203 0x82084c0010279 0x407d40218002) (w 0x43e000827681f7 0x39a088c001026d 0x415240e78002 0x4660008bb2822b)))) (q (q (q (w 0xb206ec00101b9 0x427c402d8002 0x600080aa8243 0xfe35d803f0d6d) (w 0xfc02787a90045 0x1ac408386bc807f 0x1adc01f86bb004a 0x5c0098c6a807f)) (q (w 0x1ac441780ab8d72 0x41e01f82c5004a 0x1abc058806f0d71 0x13da083c04f020e) (w 0xd8c18c85830442 0x25e415d87ab0c02 0x4c35e85a502b2 0x5c25187010d72))) (q (q (w 0x94358804f007e 0x12644af403f820e 0x11d4334892901a6 0x1af2069c30709da) (w 0x2c435c80d31762 0x41c358803f0d5e 0xfe35b804f004a 0x382069c0250d61)) (q (w 0x1ad400b80eb1902 0x3ae35d85110032 0x24842948d9501c1 0x5435e80170576) (w 0xfc07586b509c2 0x16e200ac6b701a6 0x54355403f81ee 0x57430e877e802b))))) (q (q (q (q (w 0x22c2bd85ab0606 0xaec5f8875517fe 0x13c00a852b1a66 0x86402b40e18d6a) (w 0x53c0b487ab0132 0xb84133852909b2 0x127c04b80fd14aa 0x1aec082801701c2)) (q (w 0x2f2c35a4057809e 0x15c03e801500ae 0x25dc00a4057820a 0x15fc5bd405780ae) (w 0x1e003870680fb 0x5c04bc0130d79 0x1bc070c6b900ae 0x25e04b86b880df))) (q (q (w 0x1af202dc05b173d 0xf44224405780ae 0x1132075c201166e 0x8fc3b4823b028e) (w 0xacc07580cb00d6 0x15c1a7846d06ce 0x1bc00a855b002e 0x38406984050016)) (q (w 0x2cdc043840a80d7 0xd44493810a810f 0x21c22683390a42 0x1a5408f860500ce) (w 0x31c23a820100b6 0x1ad404f8307012a 0x1ac43578057069e 0x542ad8025002e)))) (q (q (q (w 0x1ac070800b00de 0x52c5b640158d56 0x9600a810f00c2 0x15e06d809b0131) (w 0x54073810f0d76 0x1ae402785cd004a 0x9600a810f03c2 0x5402dc0211045)) (q (w 0x8416c4067804a 0xadc621406b802a 0x2b45ee865b00d6 0x5401086b112a6) (w 0x5401386b5004a 0x1ac00b809680d7 0xc6c2c480ae80d7 0xea42b98b470a96))) (q (q (w 0xb7c0f781ff0d2a 0x54012802101b6 0x1adc35d80190a22 0x66055806700d6) (w 0x5c48d80bd1221 0x38c04d817b002a 0x9c06d8081010a 0x5400c80ef004a)) (q (w 0x1e4402740178d5e 0x3bc51b4019802e 0x19e35b80150032 0x150a035c60b02f5) (w 0x1322037c091017e 0xb7418382b317c6 0x9c03086b50a56 0x6407780250402))))))) (q (q (q (q (q (q (w 0x54010801700ce 0xb3c06b806e80cf 0x93435e8771007a 0x3bc012802700c2) (w 0x13c20880150032 0x203a00ac067002e 0x1ac435686ab006e 0x34405d800e802f)) (q (w 0x37406f80848033 0x1b2c0414025821e 0x1ab406d80250042 0x17c0848048804b) (w 0x1abc0128016804f 0x4cc0ab40178d62 0x203c2188c8d01ea 0x1adc47d86a5013a))) (q (q (w 0x26ac3cc40258d56 0x1adc01986950d6a 0x363c01187a30d76 0x189a012c6ab004a) (w 0x6bc08c8b650c26 0x20042728583076a 0xde17383c9079e 0xda012c0250d61)) (q (w 0xf600a86b30576 0x1b401e828101d9 0x1acc01880430d76 0x5c01282bb0f2a) (w 0x9635886ab002a 0x1f1a018c0210915 0x1acc20783f9075e 0x36c1e38031089e)))) (q (q (q (w 0x5e0128017002a 0x96066808d001d 0x5e35780170d61 0xc617684ff1001) (w 0x2dbc01ec0a70d65 0x540ef81010b3e 0x214084897a8087 0x40406e80f1011e)) (q (w 0x10e02180168093 0x10c35d801506fd 0x13e00a86b28087 0x5c3578101127d) (w 0x2f7c3ca876280bf 0x13fc3cc835b1622 0xb9c29582bb094e 0x126c35686b70d56))) (q (q (w 0x4042e18049009e 0x17c00b80430d5e 0x10e00b800b0d6a 0x5c08085c30361) (w 0x40a021c6b10086 0xb42db40498896 0x972016c40300c2 0x33341fd805f818e)) (q (w 0x22435a82bb02b2 0x167420183bb0016 0x5c2018043101e 0x56402f83f880cf) (w 0xac4283807680bf 0x1aec4c78d4d12da 0x219429a853705ce 0x5415d86b302b2))))) (q (q (q (q (w 0x1946b9831c80df 0xc5c08d80f1001e 0x27423f80750702 0x1114218833f0742) (w 0x1a54432852900da 0x1ad415d81591836 0x19600b80430016 0x1adc35a806f0066)) (q (w 0x2c07786ab0d5a 0xce0338043002e 0x2c35a806500dd 0x19602186ad002e) (w 0xf600a803d0d59 0xf403880a11075 0x1adc35980650d56 0x5403380330d5a))) (q (q (w 0x26c48d817a807b 0x19606d80e3010a 0xf465f8c8d0d56 0x5c021800b0066) (w 0x1ad2019c6b100ce 0x2c00a86b30fa2 0xcc00b8043007b 0xacc0a7808a80cf)) (q (w 0x944be80b901c6 0x1aac51386bb011a 0x19c04486b30d6a 0x5401980170016) (w 0x8b40168064804b 0x224012800b0d56 0x5c0218033007a 0x9611780178d5e)))) (q (q (q (w 0x1c0c15d82cb0b61 0x1aec0128ad1002e 0x1cc2012c0170f52 0x5c35d80250e0a) (w 0x1ae2012c0171132 0xce00b802d8076 0xadc45a83450035 0x6e2d284570e86)) (q (w 0x94a01ec0150d66 0x1aac0b68061021e 0x5c019803d0d6a 0x4042e14025804a) (w 0x9601286b7007b 0xd1445b86bf01d1 0xaa021c4570b4a 0x1bcc408801b1326))) (q (q (w 0x17741a280430042 0x5c22b8899116e 0xcc01280150b4a 0x343c1598bb68037) (w 0x1f1404486ab00c2 0x5c22b86b30d6a 0x5400d800b004a 0x9608880588037)) (q (w 0xcc00d896b009d 0x6c56480168057 0x1ac4015800b0d6a 0x53c1f08742802f) (w 0x31c04082710566 0x1b4200dc0ef00c2 0xaec35b86af0da6 0xf4c00b402b802e)))))) (q (q (q (q (q (w 0xae01586ab0d5e 0xac02780370d59 0x26ac5a340338576 0x10f4352876d0d2a) (w 0xcc35b80230d6a 0x5c35786bb0576 0x48c05088be8047 0x184356807b00a6)) (q (w 0x13c355810f00ae 0x1a543e780f28067 0xacc4ce814f0082 0x18401080db05b2) (w 0x1abc01180330d56 0x1e8c01580170d76 0x30c0b68b388047 0x3c1e180d51b12))) (q (q (w 0x43c06e81150176 0x262015c01500c2 0x454015800302ce 0x1e8c01d400380c2) (w 0xf4015c6b90046 0x1ad468f86aa8067 0xac0058023009e 0x6c58240338066)) (q (w 0x2c02786b50936 0x22bc35680230f52 0xcc015801701de 0x9b403580188037) (w 0x3bc030800b0172 0x6e00d86b68033 0x745ef81990069 0x12142958a2f13e2)))) (q (q (q (w 0x7600d82bb002e 0x12b43a68d4b0ecd 0xc41e480371372 0x1ad40bb86ad05ce) (w 0xaec32b86b3003a 0x1aec00d8017090a 0x6c42486ab002a 0x208c0014017802a)) (q (w 0x5c010801b0d5e 0xc42486ba8007 0xec001c0150036 0x5c4b5801a802f) (w 0x258400d4017809e 0x1ae2001c04f0006 0xc07f4017802e 0x3943574003802e))) (q (q (w 0x6e35c80178006 0x2984606401d805a 0x27ec50183910916 0x8608b849b04a2) (w 0xe4c36e81cb1a39 0x27f401085d7070a 0x1ac2010c0030936 0x740108023886e)) (q (w 0x13c00d80b1000e 0x25b4323402b8006 0xb6416b81a90226 0x156c2f680550ed2) (w 0x1af405286a508ea 0x2454258815d0a52 0xac01086b1060e 0x2c4003801d0936))))) (q (q (q (q (w 0x1aac001804f0036 0x8622a8a1e803b 0x1b7200ec01d0d71 0x84513845113fa) (w 0x86001849b143e 0x5c1ef801f0009 0x221a002c0030d76 0x2dc06f800f0146)) (q (w 0x1af4136816702d6 0x18408780270296 0x2c4003400f8006 0x12840028017001e) (w 0xc00a801d097a 0xc35e401d8d72 0xae00886ae804f 0x46c062833b0f11))) (q (q (w 0x2cc00680730266 0x1ad40088485081a 0x8c00a8013003a 0x8e01380130d4a) (w 0x197c180836907c5 0x169c0c1804b072e 0xb941758be70af6 0x1adc23e84fd1126)) (q (w 0x1ac435a86b306b2 0x1aec011801d00fe 0x9c0098017003e 0x8e35c86ab002a) (w 0x1284397800f0025 0x1413580150006 0x8c00e810f00c2 0x1cdc014872a800b)))) (q (q (q (w 0x8c030810f000a 0x2e52002c003003a 0x5408085c3004a 0x16cc5328ccc801f) (w 0x2641eb800e8027 0x14080859d0026 0x170c35b86ad0536 0x540028101004e)) (q (w 0x1ac408e87a0801f 0x1adc01c86bb114e 0x2fbc00281010b86 0x1ad435986b7001e) (w 0x40400580270b86 0x122002c015000a 0xb3c00c400f8902 0x13455d810c8027))) (q (q (w 0x66217811b0182 0x2dc16686e914cd 0x33c00980ef00c2 0x7636b80048027) (w 0x3244e1804504d1 0x343584023802a 0x1e2407c8022801b 0x6420686b50a82)) (q (w 0x165402e800d0236 0x1fc02886a50022 0x1ac4015801f0d76 0x1aac0018005004e) (w 0x242668d7e801b 0x11c41684810242 0x1ae43578b6b0926 0x1ae400586b51a3e)))))))) (q (q (q (q (q (w 0x5400286b30d56 0x3c01086ae8013 0x1a9435c800b0d6a 0x1aec00486b30d62) (w 0x54013800d19f6 0xfbc06b80628013 0x46c00c878901f2 0x1aec0a58b1d0d2a)) (q (w 0x3600286b10886 0x3400b80930a65 0x4c35c400d8d62 0x140138009001a) (w 0xfa004c6b70d5a 0x1abc44a86d10866 0x11d43d38a6a801b 0x1acc3558d1f0d6a))) (q (q (w 0x14006801f0d76 0x347c35a400f802a 0x1acc35586b90016 0x9c356800d001e) (w 0x3600a80050012 0x7bc03c87cf0315 0x53c0b881a70d92 0x161c2dd844f0be6)) (q (w 0x178c33385ed067e 0x1453780610a82 0x1ad45398b40801f 0x1ae40a58017001e) (w 0x10d407d86bb0d66 0x2400680270d5a 0xfc45724009802a 0x3600280150016)))) (q (q (q (w 0xb22004c0090d6d 0x3e13182d7024e 0x1aec35c8011005d 0x347c00240118ab6) (w 0x1ac400880268027 0x4c35a40118012 0x166c35780890d66 0x4400583f1105a)) (q (w 0x1400a80090ab6 0x8043ee804e8023 0x1ac400280090726 0xf6c00240118022) (w 0x443564017802a 0x2f9c68f800e8023 0x53410084fd173a 0x13c355800503e6))) (q (q (w 0x1c00880090036 0x16c00240078006 0x1ab2003c0070012 0x44004855b001a) (w 0x261e38007800e 0x1dfa006c003012e 0x23f4128801d17aa 0x26ea007c0071302)) (q (w 0x26a419f851b150a 0x4608d80c100d2 0x45a780d901e1 0x46c06083f30022) (w 0x3c65f8493016a 0x2c7434a84930352 0x1ad435d86ab05ce 0x5400386b10d66))))) (q (q (q (w 0x276a000c4810016 0x2a4000806101de 0x17a000c027001a 0x142f687570566) (w 0xecc5148868801f 0xb9c00b849b0d76 0x2c35986b70d6a 0x120400a80070012)) (q (w 0x4013800d0d62 0x3c294807c8003 0x224002846d02b2 0x420288a701fe) (w 0x6357800d004e 0x1ad40008013009d 0x19aa002c00d0016 0x1aac35e8b0500c2))) (q (w 0x4002800d0112 0x2c35a8003000e 0x1a 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h30 h32 h36 h44 h52 h58 h59 h64 h76 h79 h100 h110 h122 h123 h128 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753257 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u32 Z1200 32),Z2250,Z3327⟩,⟨Z401,(R (R Z1445 u76 76) u96 96),(R u79 Z2427 79),Z3816⟩,⟨(R u79 Z766 79),(R u36 Z1770 36),Z2766,Z4116⟩,⟨Z990,Z2009,(R u57 Z2927 57),Z990⟩⟩,⟨⟨(R u65 Z63 65),(R u57 Z1248 57),(R u110 (R u101 Z2311 101) 110),Z3471⟩,⟨Z459,Z1536,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3916⟩,⟨Z818,(R u36 Z1819 36),Z2798,Z4141⟩,⟨(R u85 Z1060 85),Z2047,(R (R Z3104 u122 122) u128 128),(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1328,(R u110 Z2373 110),Z3522⟩,⟨Z505,Z1571,Z2613,Z3944⟩,⟨Z925,Z1905,Z2837,Z925⟩,⟨(R u85 Z1111 85),(R u121 Z2102 121),Z3158,(R u85 Z1111 85)⟩⟩,⟨⟨Z179,Z1369,(R Z2406 u15 15),Z3668⟩,⟨(R u79 Z645 79),Z1712,Z2674,Z4034⟩,⟨(R Z957 u17 17),(R u37 Z1961 37),(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z957 u17 17)⟩,⟨(R u85 Z1159 85),Z2188,Z3251,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1214,(R (R Z2271 u76 76) u100 100),Z3412⟩,⟨Z405,(R u21 Z1462 21),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3825⟩,⟨(R u79 Z773 79),(R u36 Z1774 36),Z2771,Z4122⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2019,(R u121 Z2940 121),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z67 65),(R u121 Z1271 121),(R u110 Z2358 110),Z3489⟩,⟨Z476,Z1546,(R (R (R Z2563 u52 52) u58 58) u178 178),(R (R Z3923 u12 12) u76 76)⟩,⟨Z897,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2806,Z4150⟩,⟨Z1076,Z2057,(R u57 Z3112 57),Z1076⟩⟩,⟨⟨(R u65 Z127 65),(R Z1339 u122 122),(R u110 Z2377 110),Z3547⟩,⟨Z528,(R u79 Z1595 79),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3952⟩,⟨Z929,(R u101 Z1932 101),Z2841,Z929⟩,⟨(R u21 Z1130 21),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R (R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64) u190 190),(R u21 Z1130 21)⟩⟩,⟨⟨Z287,Z1375,(R u79 Z2412 79),Z3752⟩,⟨(R Z669 u69 69),(R u36 Z1727 36),Z2680,Z4048⟩,⟨Z969,(R u37 Z1972 37),Z2886,Z969⟩,⟨(R u85 Z1170 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3259 u123 123) u128 128),(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨Z35,Z1221,Z2276,Z3420⟩,⟨(R u1 Z414 1),(R u85 Z1484 85),(R u110 Z2462 110),Z3871⟩,⟨Z777,Z1785,Z2790,Z4126⟩,⟨Z1037,Z2026,(R u121 Z2944 121),Z1037⟩⟩,⟨⟨(R u65 Z71 65),Z1296,(R u110 Z2365 110),Z3496⟩,⟨(R Z480 u12 12),(R Z1552 u96 96),Z2583,(R (R Z3931 u12 12) u76 76)⟩,⟨(R Z904 u17 17),(R u37 Z1873 37),Z2814,Z4162⟩,⟨(R u85 Z1103 85),(R u57 Z2067 57),(R Z3129 u53 53),(R u85 Z1103 85)⟩⟩,⟨⟨Z139,Z1353,Z2383,Z3635⟩,⟨(R u79 Z550 79),(R u79 Z1599 79),Z2630,Z3959⟩,⟨Z941,(R u110 (R u101 Z1936 101) 110),Z2851,Z941⟩,⟨(R u21 Z1141 21),Z2145,(R u110 Z3204 110),(R u21 Z1141 21)⟩⟩,⟨⟨(R u79 Z331 79),(R Z1391 u123 123),Z2416,Z3756⟩,⟨(R u110 Z704 110),Z1732,Z2688,Z4056⟩,⟨Z980,(R u101 Z1986 101),Z2908,Z980⟩,⟨(R u32 Z1187 32),Z2205,Z3317,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1235,(R (R Z2299 u46 46) u173 173),Z3427⟩,⟨(R u65 Z441 65),(R u85 Z1493 85),Z2488,Z3900⟩,⟨(R (R Z799 u12 12) u15 15),Z1810,Z2794,Z4134⟩,⟨(R u21 Z1044 21),Z2031,(R (R (R Z3099 u122 122) u123 123) u128 128),(R u21 Z1044 21)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u110 Z2369 110),Z3506⟩,⟨Z495,(R u32 Z1558 32),(R Z2592 u122 122),(R (R Z3937 u12 12) u76 76)⟩,⟨Z921,(R u101 Z1889 101),(R Z2827 u53 53),Z4167⟩,⟨(R u85 Z1107 85),(R u57 Z2080 57),(R u121 Z3143 121),(R u85 Z1107 85)⟩⟩,⟨⟨(R u36 Z157 36),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2390,Z3651⟩,⟨(R u79 Z556 79),(R (R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64) u160 160),(R Z2642 u123 123),Z4026⟩,⟨Z945,(R u101 Z1941 101),(R Z2858 u117 117),Z945⟩,⟨(R Z1154 u151 151),Z2158,(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z1154 u151 151)⟩⟩,⟨⟨(R u79 Z346 79),Z1424,(R u79 Z2421 79),Z3773⟩,⟨(R u79 Z760 79),Z1758,(R Z2698 u100 100),Z4063⟩,⟨(R Z984 u81 81),(R u101 Z1996 101),(R u57 Z2923 57),(R Z984 u81 81)⟩,⟨Z1195,(R Z2219 u123 123),Z3321,Z1195⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1201,Z2252,Z3328⟩,⟨Z402,(R (R Z1446 u76 76) u96 96),(R u79 Z2428 79),Z3817⟩,⟨(R u79 Z767 79),(R u36 Z1771 36),Z2767,Z4117⟩,⟨Z992,Z2011,(R u57 Z2928 57),Z992⟩⟩,⟨⟨(R u65 Z64 65),(R u57 Z1251 57),(R u101 Z2320 101),Z3473⟩,⟨Z465,Z1543,Z2541,Z3917⟩,⟨Z883,(R u36 Z1822 36),(R Z2802 u117 117),Z4144⟩,⟨(R u85 Z1062 85),Z2051,Z3105,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1336 u122 122),(R u110 Z2374 110),Z3524⟩,⟨(R Z506 u76 76),(R Z1579 u15 15),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3945⟩,⟨Z926,(R u37 Z1906 37),Z2838,Z926⟩,⟨(R u85 Z1112 85),(R u121 Z2106 121),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190),(R u85 Z1112 85)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1370,(R Z2408 u15 15),Z3670⟩,⟨(R u79 Z647 79),(R u36 Z1723 36),Z2675,Z4041⟩,⟨(R Z959 u17 17),(R u37 Z1969 37),(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z959 u17 17)⟩,⟨(R u85 Z1166 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3252,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1215,(R (R Z2273 u76 76) u100 100),Z3415⟩,⟨Z406,(R (R Z1470 u30 30) u157 157),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3854⟩,⟨(R u79 Z774 79),(R u36 Z1775 36),(R Z2776 u53 53),Z4123⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u36 Z2022 36),(R u121 Z2941 121),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z68 65),(R u121 Z1274 121),(R u110 Z2359 110),Z3491⟩,⟨Z477,(R Z1547 u96 96),(R (R (R Z2565 u52 52) u58 58) u178 178),(R (R Z3924 u12 12) u76 76)⟩,⟨Z898,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2811,Z4151⟩,⟨(R u21 Z1077 21),(R Z2058 u100 100),(R u57 Z3117 57),(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1340 u122 122),(R u110 Z2379 110),Z3610⟩,⟨Z532,(R u79 Z1596 79),Z2623,Z3953⟩,⟨(R Z930 u81 81),(R u110 (R u101 Z1933 101) 110),Z2842,(R Z930 u81 81)⟩,⟨(R u21 Z1131 21),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R u110 Z3192 110),(R u21 Z1131 21)⟩⟩,⟨⟨Z288,Z1384,Z2413,Z3753⟩,⟨Z671,(R u36 Z1728 36),Z2682,Z4049⟩,⟨Z970,(R u37 Z1974 37),Z2889,Z970⟩,⟨(R u85 Z1171 85),Z2197,(R (R Z3260 u123 123) u128 128),(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1224,(R u37 Z2287 37),Z3422⟩,⟨(R u1 Z415 1),(R u85 Z1487 85),(R u110 Z2472 110),Z3872⟩,⟨(R u32 Z791 32),(R Z1791 u33 33),Z2791,Z4129⟩,⟨Z1038,(R u36 Z2028 36),(R (R (R u121 Z2945 121) u122 122) u123 123),Z1038⟩⟩,⟨⟨Z87,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u110 Z2366 110),Z3500⟩,⟨(R Z481 u12 12),Z1553,(R Z2588 u122 122),(R (R Z3932 u12 12) u76 76)⟩,⟨(R Z906 u17 17),(R u37 Z1875 37),Z2815,Z4163⟩,⟨(R u85 Z1104 85),(R u57 Z2070 57),(R u121 Z3132 121),(R u85 Z1104 85)⟩⟩,⟨⟨Z141,Z1355,Z2385,Z3639⟩,⟨(R u79 Z551 79),(R Z1601 u96 96),Z2636,Z3960⟩,⟨Z942,(R u101 Z1937 101),Z2852,Z942⟩,⟨(R u21 Z1142 21),Z2152,(R (R Z3206 u122 122) u128 128),(R u21 Z1142 21)⟩⟩,⟨⟨(R u79 Z334 79),(R Z1392 u123 123),(R u79 Z2417 79),Z3757⟩,⟨(R u110 Z707 110),(R Z1737 u33 33),Z2691,Z4057⟩,⟨Z981,(R u101 Z1987 101),(R Z2909 u128 128),Z981⟩,⟨Z1189,Z2211,Z3318,Z1189⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u57 Z1239 57),(R u110 (R u101 Z2304 101) 110),Z3443⟩,⟨(R u65 Z447 65),Z1496,(R u57 Z2490 57),Z3908⟩,⟨(R u79 Z805 79),Z1811,Z2795,Z4137⟩,⟨(R u21 Z1046 21),Z2035,(R (R (R Z3100 u122 122) u123 123) u128 128),(R u21 Z1046 21)⟩⟩,⟨⟨(R u1 Z102 1),Z1315,(R u110 Z2370 110),Z3517⟩,⟨Z502,(R u32 Z1560 32),(R Z2593 u122 122),(R (R Z3938 u12 12) u76 76)⟩,⟨Z922,(R u101 Z1891 101),(R Z2829 u53 53),Z922⟩,⟨(R u85 Z1108 85),(R u121 Z2093 121),(R u121 Z3144 121),(R u85 Z1108 85)⟩⟩,⟨⟨(R u36 Z160 36),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2394,Z3661⟩,⟨(R u79 Z557 79),(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),(R Z2644 u123 123),Z4027⟩,⟨Z946,Z1958,Z2859,Z946⟩,⟨(R u85 Z1156 85),(R u110 Z2161 110),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u85 Z1156 85)⟩⟩,⟨⟨(R Z349 u69 69),Z1429,(R u79 Z2424 79),Z3774⟩,⟨(R u79 Z761 79),(R (R Z1760 u97 97) u100 100),Z2753,Z4064⟩,⟨(R Z985 u81 81),(R u101 Z1997 101),(R u57 Z2924 57),(R Z985 u81 81)⟩,⟨(R u32 Z1196 32),(R Z2220 u123 123),Z3322,(R u32 Z1196 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u32 Z1202 32),Z2255,Z3351⟩,⟨Z403,Z1447,Z2435,Z3820⟩,⟨(R u79 Z769 79),(R u36 Z1772 36),Z2768,Z4120⟩,⟨Z995,(R u36 Z2016 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z995⟩⟩,⟨⟨(R u65 Z65 65),(R u121 Z1265 121),(R u101 Z2322 101),Z3475⟩,⟨Z466,Z1544,Z2560,(R (R Z3918 u12 12) u76 76)⟩,⟨Z894,(R u36 Z1825 36),(R Z2803 u117 117),Z4146⟩,⟨(R u85 Z1066 85),Z2052,(R u57 Z3106 57),(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1337 u122 122),(R u110 Z2375 110),Z3525⟩,⟨(R Z507 u76 76),(R u79 Z1591 79),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3950⟩,⟨Z927,(R u37 Z1908 37),Z2839,Z927⟩,⟨Z1128,(R Z2112 u97 97),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z1128⟩⟩,⟨⟨Z284,Z1372,Z2409,Z3689⟩,⟨(R u79 Z648 79),(R u36 Z1724 36),Z2677,Z4042⟩,⟨(R Z962 u17 17),(R u37 Z1970 37),(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z962 u17 17)⟩,⟨(R u85 Z1167 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3257,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1218,(R (R Z2274 u76 76) u100 100),Z3417⟩,⟨(R u1 Z408 1),(R u85 Z1475 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3866⟩,⟨(R u79 Z775 79),Z1782,(R Z2777 u53 53),Z4124⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u36 Z2023 36),(R u121 Z2942 121),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1277 121),(R u110 Z2361 110),Z3493⟩,⟨Z478,(R Z1549 u96 96),(R (R (R Z2567 u52 52) u58 58) u178 178),(R (R Z3929 u12 12) u76 76)⟩,⟨Z901,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2812,Z4152⟩,⟨(R u21 Z1080 21),(R Z2059 u100 100),(R u57 Z3118 57),(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1341,(R u110 Z2380 110),Z3613⟩,⟨(R (R Z533 u12 12) u15 15),Z1597,Z2626,Z3954⟩,⟨(R Z932 u81 81),(R u101 Z1934 101),Z2849,(R Z932 u81 81)⟩,⟨(R u21 Z1133 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3193,(R u21 Z1133 21)⟩⟩,⟨⟨Z290,(R Z1389 u123 123),Z2414,Z3754⟩,⟨Z672,Z1729,Z2684,Z4054⟩,⟨Z971,(R Z1983 u167 167),(R Z2906 u128 128),Z971⟩,⟨Z1180,Z2198,(R (R Z3262 u123 123) u128 128),Z1180⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1227,(R u37 Z2290 37),Z3424⟩,⟨(R u1 Z420 1),(R u85 Z1488 85),(R u110 Z2474 110),(R (R Z3895 u12 12) u76 76)⟩,⟨(R u32 Z793 32),Z1808,Z2792,Z4132⟩,⟨Z1039,(R u36 Z2029 36),Z3052,Z1039⟩⟩,⟨⟨Z88,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u110 Z2367 110),Z3501⟩,⟨Z491,(R u32 Z1554 32),(R Z2589 u122 122),(R (R Z3933 u12 12) u76 76)⟩,⟨(R Z908 u17 17),(R u37 Z1879 37),Z2823,Z4164⟩,⟨(R u85 Z1105 85),(R u57 Z2074 57),(R u121 Z3137 121),(R u85 Z1105 85)⟩⟩,⟨⟨(R u36 Z148 36),Z1358,Z2387,Z3641⟩,⟨Z554,(R u32 Z1614 32),Z2639,Z4018⟩,⟨Z943,(R u101 Z1938 101),(R Z2855 u117 117),Z943⟩,⟨(R u21 Z1143 21),(R u110 Z2154 110),Z3211,(R u21 Z1143 21)⟩⟩,⟨⟨(R u79 Z335 79),(R Z1393 u123 123),(R u79 Z2418 79),Z3765⟩,⟨Z718,Z1755,(R Z2696 u100 100),Z4058⟩,⟨Z982,(R u101 Z1988 101),(R Z2910 u128 128),Z982⟩,⟨(R u32 Z1191 32),Z2214,Z3319,(R u32 Z1191 32)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u57 Z1242 57),(R u110 (R u101 Z2307 101) 110),Z3469⟩,⟨(R u65 Z450 65),Z1532,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3910⟩,⟨(R u79 Z807 79),(R (R Z1813 u97 97) u100 100),Z2796,Z4139⟩,⟨(R u21 Z1050 21),Z2045,(R (R (R Z3101 u122 122) u123 123) u128 128),(R u21 Z1050 21)⟩⟩,⟨⟨(R u1 Z103 1),Z1325,(R u110 Z2371 110),Z3519⟩,⟨Z503,(R u32 Z1562 32),Z2594,(R (R Z3939 u12 12) u76 76)⟩,⟨Z923,(R u101 Z1895 101),(R Z2830 u53 53),Z923⟩,⟨(R u85 Z1109 85),(R u121 Z2096 121),(R u121 Z3150 121),(R u85 Z1109 85)⟩⟩,⟨⟨(R Z162 u12 12),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2399,Z3663⟩,⟨Z558,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R Z2645 u123 123),Z4030⟩,⟨Z954,(R u37 Z1959 37),Z2862,Z954⟩,⟨(R u85 Z1157 85),(R Z2167 u122 122),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u85 Z1157 85)⟩⟩,⟨⟨Z370,Z1435,Z2425,Z3810⟩,⟨(R u79 Z762 79),(R (R Z1761 u97 97) u100 100),Z2764,Z4114⟩,⟨(R Z988 u81 81),(R u101 Z1998 101),(R u57 Z2925 57),(R Z988 u81 81)⟩,⟨(R u32 Z1197 32),(R Z2221 u123 123),Z3323,(R u32 Z1197 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1205,Z2261,Z3352⟩,⟨Z404,(R u21 Z1461 21),Z2444,Z3823⟩,⟨(R u79 Z772 79),(R u36 Z1773 36),Z2770,Z4121⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u36 Z2017 36),(R u121 Z2939 121),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z66 65),(R u121 Z1268 121),(R u110 Z2356 110),Z3488⟩,⟨Z469,Z1545,(R (R (R Z2562 u52 52) u58 58) u178 178),(R (R Z3922 u12 12) u76 76)⟩,⟨Z896,(R u36 Z1831 36),(R Z2804 u117 117),Z4147⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2053,(R u57 Z3111 57),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1338 u122 122),(R u110 Z2376 110),Z3545⟩,⟨Z512,Z1592,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3951⟩,⟨Z928,(R u37 Z1911 37),Z2840,Z928⟩,⟨Z1129,Z2117,(R (R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64) u190 190),Z1129⟩⟩,⟨⟨Z285,Z1373,Z2411,Z3690⟩,⟨(R u79 Z657 79),(R u36 Z1726 36),Z2678,Z4043⟩,⟨Z967,(R u37 Z1971 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z967⟩,⟨(R u85 Z1168 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3258 u123 123) u128 128),(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1220,(R (R Z2275 u76 76) u100 100),Z3418⟩,⟨(R u1 Z411 1),(R u85 Z1482 85),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3868⟩,⟨(R u79 Z776 79),Z1784,(R Z2778 u53 53),Z4125⟩,⟨Z1020,Z2025,(R u121 Z2943 121),Z1020⟩⟩,⟨⟨(R u65 Z70 65),Z1288,(R u110 Z2362 110),Z3495⟩,⟨Z479,(R Z1550 u96 96),Z2580,(R (R Z3930 u12 12) u76 76)⟩,⟨Z903,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2813,Z4153⟩,⟨(R u21 Z1083 21),Z2064,(R u57 Z3124 57),(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1352,Z2382,Z3632⟩,⟨(R (R Z534 u12 12) u15 15),(R u79 Z1598 79),Z2627,Z3957⟩,⟨Z936,(R u101 Z1935 101),Z2850,Z936⟩,⟨(R u21 Z1140 21),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R u110 Z3194 110),(R u21 Z1140 21)⟩⟩,⟨⟨(R Z298 u69 69),(R Z1390 u123 123),(R u79 Z2415 79),Z3755⟩,⟨Z703,Z1730,Z2686,Z4055⟩,⟨Z972,(R u101 Z1985 101),(R Z2907 u128 128),Z972⟩,⟨Z1182,Z2201,(R Z3263 u123 123),Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1230 u96 96),(R u37 Z2291 37),Z3425⟩,⟨(R u65 Z434 65),(R u85 Z1490 85),(R Z2486 u128 128),Z3896⟩,⟨(R u32 Z797 32),Z1809,Z2793,Z4133⟩,⟨Z1041,(R u36 Z2030 36),Z3098,Z1041⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u110 Z2368 110),Z3505⟩,⟨Z492,(R u32 Z1557 32),(R Z2591 u122 122),(R (R Z3936 u12 12) u76 76)⟩,⟨Z920,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2824,Z4166⟩,⟨(R u85 Z1106 85),(R u57 Z2076 57),(R u121 Z3138 121),(R u85 Z1106 85)⟩⟩,⟨⟨(R u36 Z151 36),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2388,Z3644⟩,⟨(R u79 Z555 79),(R (R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64) u160 160),(R Z2641 u123 123),Z4025⟩,⟨Z944,(R u110 (R u101 Z1939 101) 110),(R Z2856 u117 117),Z944⟩,⟨(R u21 Z1144 21),(R u110 Z2156 110),Z3231,(R u21 Z1144 21)⟩⟩,⟨⟨(R u79 Z343 79),Z1422,Z2420,Z3769⟩,⟨(R u79 Z756 79),Z1757,(R Z2697 u100 100),Z4061⟩,⟨(R Z983 u81 81),(R u101 Z1995 101),(R Z2911 u128 128),(R Z983 u81 81)⟩,⟨(R u32 Z1193 32),(R Z2217 u123 123),Z3320,(R u32 Z1193 32)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u57 Z1245 57),(R u110 (R u101 Z2310 101) 110),Z3470⟩,⟨Z455,Z1533,(R u121 Z2516 121),Z3914⟩,⟨(R u79 Z812 79),(R (R Z1814 u97 97) u100 100),Z2797,Z4140⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2046,(R (R Z3102 u122 122) u123 123),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u1 Z104 1),Z1326,(R u110 Z2372 110),Z3521⟩,⟨Z504,Z1566,Z2610,Z3943⟩,⟨Z924,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2832 u53 53),Z924⟩,⟨(R u85 Z1110 85),(R u121 Z2100 121),(R Z3155 u117 117),(R u85 Z1110 85)⟩⟩,⟨⟨Z173,Z1368,(R Z2404 u15 15),Z3665⟩,⟨(R (R Z640 u5 5) u15 15),(R (R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64) u160 160),(R Z2646 u123 123),Z4033⟩,⟨Z956,(R u37 Z1960 37),Z2875,Z956⟩,⟨(R u85 Z1158 85),Z2170,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u85 Z1158 85)⟩⟩,⟨⟨Z400,(R (R Z1441 u76 76) u96 96),(R u79 Z2426 79),Z3813⟩,⟨(R u79 Z764 79),Z1765,Z2765,Z4115⟩,⟨Z989,(R u101 Z2000 101),(R u57 Z2926 57),Z989⟩,⟨(R u32 Z1199 32),(R Z2222 u123 123),Z3325,(R u32 Z1199 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
