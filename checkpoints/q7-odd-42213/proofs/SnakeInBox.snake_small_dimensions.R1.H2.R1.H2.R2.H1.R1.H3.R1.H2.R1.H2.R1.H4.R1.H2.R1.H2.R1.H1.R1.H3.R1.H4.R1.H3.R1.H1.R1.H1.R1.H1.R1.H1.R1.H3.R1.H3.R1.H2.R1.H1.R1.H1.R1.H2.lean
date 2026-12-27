import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2753263 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123155772080156) (lf 57349) (lf 57349)) (lf 4228243495) (lf 1531274456545771588) (lf 141304224768189)) (node (node (lf 918828891648401540) (lf 2064508) (lf 918828891648401540) (lf 918828891648401540)) (lf 105015777091735) (lf 68725987057693) (lf 3162391)) (node (lf 103914654638235) (lf 140200551866551) (lf 141302345441441) (lf 3440961)) (node (lf 56628540203047) (lf 7315529805) (lf 139104127393965) (lf 3539297))) (node (node (node (lf 9463472261) (lf 139649252048936) (lf 9463472261) (lf 9463472261)) (lf 3288719401) (lf 1540278906820018198) (lf 1720444884832075838)) (node (lf 7674638256168252850316) (lf 1531963) (lf 123709890928797) (lf 3326245)) (node (lf 14966595727) (lf 6778626117) (lf 1603340847750594628) (lf 3424585)) (node (lf 22542605918217) (lf 6376005711) (lf 1007667) (lf 3244397))) (node (node (node (lf 13355786375) (lf 138550679928886) (lf 13355786375) (lf 13355786375)) (lf 12282405043) (lf 136904298930389) (lf 1148555359906676926)) (node (lf 434181) (lf 4094124085) (lf 69825364451415) (lf 3309867)) (node (lf 123705863938193) (lf 6912860231) (lf 61029808136231) (lf 3162451)) (node (lf 8560081976655523119240) (lf 16040714383) (lf 3080313) (lf 3424633))) (node (node (node (lf 2751602697) (lf 125359358771296) (lf 2751602697) (lf 2751602697)) (lf 103366442524850) (lf 14967070875) (lf 3318163)) (node (lf 118209782145171) (lf 139100905971885) (lf 17114587355) (lf 3522869)) (node (lf 99517145063557) (lf 180325276237892) (lf 136904835916005) (lf 3195229)) (node (lf 4094009381) (lf 5839167571) (lf 17114833147) (lf 3441023)))) (node (node (node (node (lf 1106053) (lf 136349911810076) (lf 1106053) (lf 1106053)) (lf 7449600047) (lf 121510599237829) (lf 141304224522429)) (node (node (lf 113809185431687) (lf 139654889193596) (lf 113809185431687) (lf 113809185431687)) (lf 855785096552530086) (lf 68725718491165) (lf 3326231)) (node (lf 121508719763613) (lf 17114325175) (lf 9445746397716005126304) (lf 3178821)) (node (lf 10847144912193109417990) (lf 100344827939109294114897932) (lf 69826438291535) (lf 3391845))) (node (node (node (lf 13221601413) (lf 126455917625396) (lf 13221601413) (lf 13221601413)) (lf 3288670225) (lf 119311441649815) (lf 141304358985951)) (node (lf 679955) (lf 4228341811) (lf 139103053717709) (lf 3309863)) (node (lf 12819062927) (lf 6778560517) (lf 130307766132933) (lf 3162443)) (node (lf 1333091880732508196) (lf 5302181903) (lf 1666398938913718322) (lf 3211631))) (node (node (node (lf 13355901063) (lf 125358553464916) (lf 13355901063) (lf 13355901063)) (lf 12282388627) (lf 136354476007636) (lf 141304224751841)) (node (lf 10182981059645553131524) (lf 4094074925) (lf 12913288357382577635406) (lf 3211569)) (node (lf 55528357437477) (lf 56630687948871) (lf 1612349146650951718) (lf 3391829)) (node (lf 385069) (lf 53331750412305) (lf 141303956054201) (lf 3539321))) (node (node (node (lf 92918464454791) (lf 138553498501216) (lf 92918464454791) (lf 92918464454791)) (lf 1499191) (lf 1810525) (lf 3449251)) (node (lf 118209782145159) (lf 1135011022429913260) (lf 17114587343) (lf 3473719)) (node (lf 125906229502117) (lf 180325276221448) (lf 128108541542568) (lf 3342685)) (node (lf 12685025453) (lf 5839151123) (lf 17114816699) (lf 98965710602256)))) (node (node (node (node (lf 1089541) (lf 100066832859176) (lf 1089541) (lf 1089541)) (lf 16040468655) (lf 120960574963908) (lf 1139548160517701820)) (node (lf 13892706439) (lf 855784546461073558) (lf 123709890978005) (lf 3473689)) (node (lf 990895282651873420) (lf 175926021685296) (lf 6913040483) (lf 3162439)) (node (lf 127005875314855) (lf 14832738501) (lf 140203773452495) (lf 3539301))) (node (node (node (lf 1543577607) (lf 139650057355316) (lf 1543577607) (lf 1543577607)) (lf 97318457409704) (lf 999917878962176198) (lf 141304358756543)) (node (lf 945853788618670227) (lf 12685107355) (lf 8265136760400524181660) (lf 3424553)) (node (lf 999887088542466190) (lf 125908377247941) (lf 1062977070778040516) (lf 3293515)) (node (lf 101716168335525) (lf 14027448519) (lf 1859795) (lf 3342703))) (node (node (node (lf 1140924423) (lf 138552693194836) (lf 1140924423) (lf 1140924423)) (lf 3557187621) (lf 8255152219) (lf 141304157634784)) (node (lf 3691175943) (lf 8389107757) (lf 123710025162959) (lf 3195187)) (node (lf 55528894341157) (lf 118211393151111) (lf 128108608413863) (lf 3539285)) (node (lf 1433773) (lf 12396644407632502292496) (lf 140754200232120) (lf 3391869))) (node (node (node (lf 92368641532036) (lf 136354743648356) (lf 92368641532036) (lf 92368641532036)) (lf 1396149973036711974) (lf 68725718605909) (lf 3383707)) (node (lf 10537361555) (lf 8523341883) (lf 1585320401457348688) (lf 3440955)) (node (lf 1026919682631073957) (lf 181425459019852) (lf 68726792429613) (lf 3293535)) (node (lf 15906218149) (lf 14295916691) (lf 68726792364093) (lf 126453501706256)))) (node (node (node (node (lf 106501) (lf 126455112319016) (lf 106501) (lf 106501)) (lf 16040583343) (lf 47834326425623) (lf 69827243663423)) (node (lf 10035389073414974177288) (lf 136901614280873) (lf 121510733455517) (lf 3326235)) (node (lf 14966595739) (lf 21475344432) (lf 1876069) (lf 3293511)) (node (lf 819750800968704134) (lf 15906480269) (lf 131407076245678) (lf 3457383))) (node (node (node (lf 4764917767) (lf 125356540198966) (lf 4764917767) (lf 4764917767)) (lf 3557187603) (lf 999917328870719638) (lf 1153061709118554334)) (node (lf 3557007379) (lf 12550824091) (lf 69825498701915) (lf 3162411)) (node (lf 999903581216882830) (lf 116561924366468) (lf 1062977070777794724) (lf 3178833)) (node (lf 128105521160357) (lf 14966972615) (lf 2039929) (lf 3506547))) (node (node (node (lf 1140924421) (lf 126458199326806) (lf 1140924421) (lf 1140924421)) (lf 101716973740197) (lf 16846135515) (lf 3227907)) (node (lf 47832446984199) (lf 103916399665309) (lf 15101321423) (lf 3391797)) (node (lf 10773348927599370608644) (lf 117661570228358) (lf 1071984270166999206) (lf 3473751)) (node (lf 1417261) (lf 114912791199888) (lf 8389615707) (lf 3539325))) (node (node (node (lf 95118293082253) (lf 136354877866086) (lf 95118293082253) (lf 95118293082253)) (lf 11437260579116744491030) (lf 68725987057749) (lf 3227925)) (node (lf 981886983818403986) (lf 69823216705591) (lf 141302345490649) (lf 3277119)) (node (lf 56628003282983) (lf 14631420108) (lf 1639378441399271468) (lf 3408225)) (node (lf 1433647) (lf 1744981) (lf 14020088513050138345532) (lf 98966515908636))))) (node (node (node (node (node (lf 155653) (lf 125354795368476) (lf 155653) (lf 155653)) (lf 3154436111) (lf 121510599237843) (lf 139105067180253)) (node (node (lf 918828892453707908) (lf 2080894) (lf 918828892453707908) (lf 918828892453707908)) (lf 101717107859607) (lf 68725718556749) (lf 3227927)) (node (lf 121506840682651) (lf 17114325179) (lf 9445746397716005191888) (lf 3506497)) (node (lf 56628540137479) (lf 6241755205) (lf 130307430383788) (lf 3309923))) (node (node (node (lf 11074084997) (lf 100067638165556) (lf 11074084997) (lf 11074084997)) (lf 3288719377) (lf 1540282755446259734) (lf 1720444884831944766)) (node (lf 7674638256168252850312) (lf 4228358203) (lf 139103322218701) (lf 3162407)) (node (lf 10403111055) (lf 5167947781) (lf 1603340847750594596) (lf 3457353)) (node (lf 26940786663433) (lf 7449747535) (lf 811091) (lf 3309933))) (node (node (node (lf 11208351879) (lf 139650191573046) (lf 11208351879) (lf 11208351879)) (lf 12550840499) (lf 123159866687700) (lf 141304359002361)) (node (lf 696325) (lf 4094124061) (lf 69825364418639) (lf 3326251)) (node (lf 1351717) (lf 6912925767) (lf 1612349146651181126) (lf 3277139)) (node (lf 8560118005452542083208) (lf 8781650092566125265038) (lf 3080313) (lf 3449251))) (node (node (node (lf 139273) (lf 126458870415456) (lf 139273) (lf 139273)) (lf 101167217918116) (lf 14698569883) (lf 3326211)) (node (lf 12282159239) (lf 139100905971869) (lf 140202699579599) (lf 3359031)) (node (lf 125906229469349) (lf 1477224662940811272) (lf 128108608659625) (lf 3244381)) (node (lf 7315234853) (lf 6107603027) (lf 16980599003) (lf 3506559)))) (node (node (node (node (lf 1204357) (lf 138548935098396) (lf 1204357) (lf 1204357)) (lf 91277957943850287122137102) (lf 990910679573217476) (lf 1153060609606910172)) (node (lf 11745239183) (lf 855785096552530070) (lf 105180088500219139439820828) (lf 3375385)) (node (lf 846764701413228684) (lf 17114325167) (lf 9445746397715736690848) (lf 3227973)) (node (lf 100617059377319) (lf 14027432133) (lf 69826438291503) (lf 3424613))) (node (node (node (lf 13221798021) (lf 1474612) (lf 13221798021) (lf 13221798021)) (lf 11215841098488869093392) (lf 122609976631495) (lf 141304358985919)) (node (lf 1812127763) (lf 8254906427) (lf 121510330736797) (lf 3326247)) (node (lf 14966841499) (lf 55531042086981) (lf 130307766132901) (lf 3195211)) (node (lf 1333088032240467976) (lf 7449862223) (lf 2056419) (lf 3244399))) (node (node (node (lf 13356032135) (lf 126458065109076) (lf 13356032135) (lf 13356032135)) (lf 12550824083) (lf 1794139) (lf 141304291885304)) (node (lf 1237015) (lf 4094074909) (lf 123710025195735) (lf 3244337)) (node (lf 29139809902597) (lf 56630687883271) (lf 13208364209366475784230) (lf 3424597)) (node (lf 483373) (lf 6510223437) (lf 136904835801273) (lf 3187075))) (node (node (node (lf 92918464454789) (lf 139653010145376) (lf 92918464454789) (lf 92918464454789)) (lf 34638307680295) (lf 53332555817045) (lf 3482023)) (node (lf 188425) (lf 1135011022429847708) (lf 9371954918371161194702) (lf 3506487)) (node (lf 125905692565637) (lf 647245) (lf 136355080077480) (lf 3211615)) (node (lf 15906250925) (lf 12470404365078758055954) (lf 1144052860663316666) (lf 100065222246416)))) (node (node (node (node (lf 73733) (lf 117659019165736) (lf 73733) (lf 73733)) (lf 12819226791) (lf 120960776315076) (lf 1153060608667254972)) (node (lf 13892968591) (lf 101717107974313) (lf 139103322218715) (lf 3490073)) (node (lf 990895282853224588) (lf 175926021685296) (lf 194620404039779) (lf 3211591)) (node (lf 127005875364007) (lf 15906480325) (lf 140203773452463) (lf 3359079))) (node (node (node (lf 2617319431) (lf 116560447045686) (lf 2617319431) (lf 2617319431)) (lf 1466419) (lf 999917878962176150) (lf 140204578824415)) (node (lf 237587) (lf 16845873339) (lf 9298167940976811278492) (lf 3457321)) (node (lf 999903581619568790) (lf 117111747289221) (lf 1062977070778040484) (lf 3342667)) (node (lf 101716705222823) (lf 14966989007) (lf 1859763) (lf 3482023))) (node (node (node (lf 2751537159) (lf 139652204838996) (lf 2751537159) (lf 2751537159)) (lf 4094074917) (lf 6376087635) (lf 3162371)) (node (lf 5838659591) (lf 8389107741) (lf 140202833862871) (lf 3227955)) (node (lf 55528894275589) (lf 127007486173319) (lf 127008828350631) (lf 3359063)) (node (lf 1532077) (lf 123709085573265) (lf 136904768684216) (lf 3416479))) (node (node (node (lf 86321394720901) (lf 138553766936676) (lf 86321394720901) (lf 86321394720901)) (lf 1396149973036711958) (lf 51133398294557) (lf 3326223)) (node (lf 12550643867) (lf 4228309039) (lf 193520556818524) (lf 3244349)) (node (lf 1026915284316102788) (lf 1695949) (lf 68726792233005) (lf 3318163)) (node (lf 12684992653) (lf 14698602707) (lf 1711436586065690716) (lf 1179664)))) (node (node (node (node (lf 303109) (lf 1376296) (lf 303109) (lf 303109)) (lf 16040452239) (lf 52232641372183) (lf 69827243532351)) (node (lf 6493974569610265067656) (lf 101717040857256) (lf 139103053766813) (lf 3178789)) (node (lf 10805764239) (lf 21475328048) (lf 59930162520101) (lf 3342663)) (node (lf 1035923583082487942) (lf 8707854109071898083468) (lf 139654017433774) (lf 3506535))) (node (node (node (lf 4765048839) (lf 126456051843126) (lf 4765048839) (lf 4765048839)) (lf 3959873587) (lf 123709622509781) (lf 1153061709118554302)) (node (lf 237573) (lf 16845856923) (lf 53332690001999) (lf 3195179)) (node (lf 10805813393) (lf 125358017388676) (lf 1892455) (lf 3211601)) (node (lf 128105521225897) (lf 16040714439) (lf 3080313) (lf 3252619))) (node (node (node (lf 2751537157) (lf 1753174) (lf 2751537157) (lf 2751537157)) (lf 103915996995749) (lf 14832853147) (lf 3252619)) (node (lf 10256777044238822162438) (lf 139100906021045) (lf 17114603743) (lf 3424565)) (node (lf 99517413531813) (lf 126457663250566) (lf 1044962122311188646) (lf 3490135)) (node (lf 3288703013) (lf 123159329751184) (lf 8389615675) (lf 3359103))) (node (node (node (lf 112710479126669) (lf 138553901154406) (lf 112710479126669) (lf 112710479126669)) (lf 105015777091763) (lf 53332555767837) (lf 3277077)) (node (lf 1286173) (lf 69823216672815) (lf 123710025179297) (lf 3350935)) (node (lf 30239321546759) (lf 1679437) (lf 139104127590605) (lf 3440993)) (node (lf 3288719399) (lf 6241820755) (lf 1711436585126035516) (lf 100066027552796))))) (node (node (node (node (node (lf 155655) (lf 126454307012636) (lf 155655) (lf 155655)) (lf 7449468967) (lf 119311307530437) (lf 139105067180221)) (node (node (lf 1216014783430647814) (lf 138555109113976) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 105015642841255) (lf 51132995575837) (lf 3277079)) (node (lf 121508719730843) (lf 12819292335) (lf 8302034753247350751392) (lf 3522881)) (node (lf 10846928735012546469894) (lf 7315497029) (lf 138554371571884) (lf 3342691))) (node (node (node (lf 13221568645) (lf 117659824472116) (lf 13221568645) (lf 13221568645)) (lf 3288703017) (lf 119311441748167) (lf 1720444884026638398)) (node (lf 7674638256168252833928) (lf 4094124083) (lf 123709890863261) (lf 3211559)) (node (lf 12819062935) (lf 6778691653) (lf 1603336999258325028) (lf 3490121)) (node (lf 26940786647049) (lf 6375989319) (lf 811059) (lf 3342701))) (node (node (node (lf 13355835527) (lf 117661971955796) (lf 13355835527) (lf 13355835527)) (lf 12148170899) (lf 136354006221012) (lf 141304359002337)) (node (lf 696373) (lf 8389107771) (lf 12913153249393756520526) (lf 3457327)) (node (lf 29140078370853) (lf 5839052807) (lf 1612349146651181094) (lf 3342675)) (node (lf 8560118009301034123400) (lf 1712209) (lf 141303956185305) (lf 3473785))) (node (node (node (lf 2751602697) (lf 1835104) (lf 2751602697) (lf 2751602697)) (lf 103366241173668) (lf 16846119067) (lf 3350935)) (node (lf 14429642887) (lf 139100905906333) (lf 14967038159) (lf 3408183)) (node (lf 125905424130181) (lf 180324605132808) (lf 136904835915945) (lf 3277149)) (node (lf 7315365933) (lf 5704933395) (lf 16980598971) (lf 3539327)))) (node (node (node (node (lf 1204359) (lf 139648446742556) (lf 1204359) (lf 1204359)) (lf 11879702695) (lf 120960776315090) (lf 1153060609606910140)) (node (lf 13892722831) (lf 828762948696850582) (lf 105181121531399715726917660) (lf 3408153)) (node (lf 990879889489084556) (lf 1144019321196298414) (lf 9445746396616225063072) (lf 3293509)) (node (lf 127005338443943) (lf 14832771277) (lf 1648378493358686254) (lf 3457381))) (node (node (node (lf 882795696314450053) (lf 136351522422836) (lf 882795696314450053) (lf 882795696314450053)) (lf 97318524493969) (lf 118211661586583) (lf 141304358887647)) (node (lf 14161207443) (lf 94905178124558541550665754) (lf 139103053717661) (lf 3375401)) (node (lf 12819030159) (lf 55531042021381) (lf 128108474179749) (lf 3244363)) (node (lf 1333091880732508168) (lf 7449731087) (lf 2056403) (lf 3285391))) (node (node (node (lf 7305658333200028598407) (lf 1736788) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 837769598330101906) (lf 6376104027) (lf 141304291885280)) (node (lf 3691175955) (lf 8389107765) (lf 140202833862875) (lf 3309873)) (node (lf 55528894308389) (lf 12027736550504854511622) (lf 131407277777095) (lf 3473749)) (node (lf 483375) (lf 53331750395921) (lf 140754200363224) (lf 3219847))) (node (node (node (lf 92368171745412) (lf 126459138850916) (lf 92368171745412) (lf 92368171745412)) (lf 30239992635415) (lf 68725987057755) (lf 3514795)) (node (lf 18790662152) (lf 1564735) (lf 1843297) (lf 3522871)) (node (lf 125906229436549) (lf 745549) (lf 1941613) (lf 3244383)) (node (lf 12684992677) (lf 14430150867) (lf 2072701) (lf 123154966773776)))) (node (node (node (node (lf 2483101701) (lf 123156577386536) (lf 2483101701) (lf 2483101701)) (lf 11745419407) (lf 1761367) (lf 2089087)) (node (lf 927837190414786694) (lf 136901614297269) (lf 123709890977949) (lf 3522841)) (node (lf 10805797007) (lf 21475344444) (lf 15504023779) (lf 3227975)) (node (lf 127005338427527) (lf 13758931085) (lf 131407143362735) (lf 3408231))) (node (node (node (lf 4764803079) (lf 117659958689846) (lf 4764803079) (lf 4764803079)) (lf 3691421747) (lf 972895731106496662) (lf 140204578824383)) (node (lf 434195) (lf 12819325083) (lf 1826911) (lf 3506473)) (node (lf 999903581619568782) (lf 125907840311429) (lf 1044961022799544484) (lf 3391821)) (node (lf 97318121824393) (lf 16040730831) (lf 1728691) (lf 3359091))) (node (node (node (lf 73735) (lf 123159664394326) (lf 73735) (lf 73735)) (lf 1387141674136125476) (lf 8255168603) (lf 3187075)) (node (lf 5838921751) (lf 68723570810925) (lf 15101321431) (lf 3309875)) (node (lf 10773132750418941878276) (lf 127008023044231) (lf 131407143297191) (lf 3408215)) (node (lf 1532079) (lf 123709085556881) (lf 2056315) (lf 3441021))) (node (node (node (lf 95117487743109) (lf 139653278580836) (lf 95117487743109) (lf 95117487743109)) (lf 1396146124410372118) (lf 68725718605853) (lf 3522833)) (node (lf 14698127515) (lf 8523341879) (lf 193520556818512) (lf 3277117)) (node (lf 1368103) (lf 1794253) (lf 1639378441399468076) (lf 3342687)) (node (lf 15906349229) (lf 14430134419) (lf 1711436586065690684) (lf 138548129792016)))) (node (node (node (node (lf 565253) (lf 136350717116456) (lf 565253) (lf 565253)) (lf 8781505959783715618958) (lf 1540282755446358086) (lf 69826438225983)) (node (lf 7674566190327676371080) (lf 136351858475176) (lf 123709890928845) (lf 3227941)) (node (lf 12819112087) (lf 1613893) (lf 55531981545509) (lf 3375433)) (node (lf 1384489) (lf 1695823) (lf 1007715) (lf 3539303))) (node (node (node (lf 10134560903) (lf 1490998) (lf 10134560903) (lf 10134560903)) (lf 3691405331) (lf 136903762043093) (lf 1153061709118423230)) (node (lf 434205) (lf 9224227824150620029082) (lf 69825498701911) (lf 3244331)) (node (lf 15100813469) (lf 1630279) (lf 61029808365639) (lf 3293521)) (node (lf 6789194545579406164104) (lf 13893165199) (lf 3080313) (lf 3375481))) (node (node (node (lf 73733) (lf 136353804124246) (lf 73733) (lf 73733)) (lf 103916265447589) (lf 14967070931) (lf 3260675)) (node (lf 12282159251) (lf 139100906021021) (lf 140202699612375) (lf 3473717)) (node (lf 95119098552453) (lf 4765294601) (lf 1071984270166769830) (lf 3539287)) (node (lf 4094042157) (lf 123159329734800) (lf 8523833435) (lf 3383707))) (node (node (node (lf 95118293049477) (lf 139653412798566) (lf 95118293049477) (lf 95118293049477)) (lf 101717107957927) (lf 68725987057741) (lf 3293461)) (node (lf 4093878285) (lf 11732696719070832541742) (lf 141302345474265) (lf 3375425)) (node (lf 56628540153895) (lf 5436448837) (lf 139104127590573) (lf 3490145)) (node (lf 4228259887) (lf 5704933445) (lf 141304224768237) (lf 116558702215196))))) (node (node (node (node (node (lf 141838207991812) (lf 1277980) (lf 141838207991812) (lf 141838207991812)) (lf 4228243471) (lf 121510330785989) (lf 141304224653533)) (node (node (lf 9731956871) (lf 139654620758136) (lf 9731956871) (lf 9731956871)) (lf 105015642742935) (lf 68725718556701) (lf 3293463)) (node (lf 121506840682637) (lf 140200551833775) (lf 9445746397716005191840) (lf 3547567)) (node (lf 10847144907794660253702) (lf 7315628109) (lf 1957999) (lf 3375461))) (node (node (node (lf 11074117765) (lf 123157382692916) (lf 11074117765) (lf 11074117765)) (lf 3288702993) (lf 122610110881991) (lf 141304358985967)) (node (lf 188435) (lf 8254890043) (lf 139103322218653) (lf 3227943)) (node (lf 14966546583) (lf 5704818693) (lf 1603340847750348836) (lf 3539273)) (node (lf 10920688686960707141640) (lf 7449731143) (lf 679987) (lf 3162479))) (node (node (node (lf 11208417415) (lf 123159530176596) (lf 11208417415) (lf 11208417415)) (lf 12550856883) (lf 136354476007638) (lf 141304358969569)) (node (lf 5704491013) (lf 68723570860085) (lf 12913288357932669026382) (lf 3178801)) (node (lf 24741763391493) (lf 6912794631) (lf 1612345298024710182) (lf 3375445)) (node (lf 8560118009301034107016) (lf 6510223439) (lf 141303956185273) (lf 3506553))) (node (node (node (lf 335881) (lf 136354475212896) (lf 335881) (lf 335881)) (lf 103366442524836) (lf 9224371956933029675162) (lf 3416479)) (node (lf 14429905047) (lf 851282596235411612) (lf 17114587351) (lf 3424567)) (node (lf 99517413499013) (lf 180325276237832) (lf 136904835899561) (lf 3293533)) (node (lf 11879686309) (lf 6107619411) (lf 17114816731) (lf 92368640737296)))) (node (node (node (node (lf 9798992004) (lf 98967321215016) (lf 9798992004) (lf 9798992004)) (lf 12819243183) (lf 118761551708356) (lf 1153060609606779068)) (node (lf 11745222791) (lf 855785096552431766) (lf 105181121517887267174711324) (lf 3424537)) (node (lf 990895282853224602) (lf 4228358193) (lf 1859683) (lf 3342661)) (node (lf 100616656707719) (lf 15906513101) (lf 1648386740299874350) (lf 3506533))) (node (node (node (lf 1105927) (lf 138550545711156) (lf 1105927) (lf 1105927)) (lf 97318390276241) (lf 122609976533143) (lf 141304358887615)) (node (lf 14161240211) (lf 12819341499) (lf 139103053652125) (lf 3408169)) (node (lf 855771900466610318) (lf 11953940565911115702276) (lf 130307497435301) (lf 3260747)) (node (lf 1333091880732491784) (lf 100949364644900102929432590) (lf 2056371) (lf 3309935))) (node (node (node (lf 1122313) (lf 136353669906516) (lf 1122313) (lf 1122313)) (lf 1482805) (lf 6241869907) (lf 141304291852512)) (node (lf 5838659603) (lf 4094009373) (lf 15101321435) (lf 3326257)) (node (lf 55528088969221) (lf 127008023109831) (lf 131407277777063) (lf 3490133)) (node (lf 163831125229612) (lf 6510223377) (lf 140754200363192) (lf 3375485))) (node (node (node (lf 92368641532038) (lf 1867876) (lf 92368641532038) (lf 92368641532038)) (lf 34638307581975) (lf 53332555816989) (lf 3547567)) (node (lf 1270064574820999186) (lf 4228341815) (lf 53332690051153) (lf 3391803)) (node (lf 810742502202318980) (lf 745551) (lf 68726792429645) (lf 3277151)) (node (lf 11611185293) (lf 14698586323) (lf 68727732019293) (lf 125353990062096)))) (node (node (node (node (lf 4630585349) (lf 125355600674856) (lf 4630585349) (lf 4630585349)) (lf 16040452263) (lf 52232641470535) (lf 69827243663455)) (node (lf 44533509398537) (lf 136901614297257) (lf 139103053766869) (lf 3162395)) (node (lf 12819112091) (lf 175926021685296) (lf 15436906723) (lf 3260743)) (node (lf 127005875298439) (lf 15906611405) (lf 140203773255855) (lf 3424615))) (node (node (node (lf 2617434119) (lf 123157516910646) (lf 2617434119) (lf 2617434119)) (lf 3959857203) (lf 999917878962077846) (lf 140203773386943)) (node (lf 696339) (lf 16845889723) (lf 53332690034775) (lf 3522857)) (node (lf 999903581619536014) (lf 125908377182341) (lf 1062975421309026468) (lf 3359055)) (node (lf 101716168335497) (lf 14027448463) (lf 137454121795762) (lf 3391859))) (node (node (node (lf 2751537159) (lf 125358687682646) (lf 2751537159) (lf 2751537159)) (lf 103916265447603) (lf 14967087323) (lf 3195139)) (node (lf 47832446984211) (lf 95509714816837451367415836) (lf 140202833862863) (lf 3375413)) (node (lf 10773348923201055662084) (lf 126458200178887) (lf 1071984270166999238) (lf 3424599)) (node (lf 12483674284) (lf 123159329751244) (lf 8523849851) (lf 3506557))) (node (node (node (lf 112709673787525) (lf 1884262) (lf 112709673787525) (lf 112709673787525)) (lf 1396149973036613654) (lf 53332555767885) (lf 3178773)) (node (lf 12550627475) (lf 8523341871) (lf 193520556802128) (lf 3211583)) (node (lf 30239724216359) (lf 1794255) (lf 1639370194458083372) (lf 3375457)) (node (lf 15906218125) (lf 981902380739747986) (lf 1711436586065559612) (lf 92369446043676)))) (node (node (node (node (lf 4630814725) (lf 138549740404776) (lf 4630814725) (lf 4630814725)) (lf 1450033) (lf 1540282755446358038) (lf 1720444884832075870)) (node (lf 7674638247921714299016) (lf 136351858458792) (lf 139103322218709) (lf 3309861)) (node (lf 14966595735) (lf 5704884293) (lf 59930162274341) (lf 3408201)) (node (lf 26940786663461) (lf 5436465223) (lf 1007699) (lf 3178861))) (node (node (node (lf 11208302727) (lf 136351656640566) (lf 11208302727) (lf 11208302727)) (lf 11289668611578937106450) (lf 136904298930391) (lf 1153061708313116862)) (node (lf 696349) (lf 1548349) (lf 69825498701903) (lf 3260715)) (node (lf 15100813457) (lf 5839118407) (lf 61029808365607) (lf 3342673)) (node (lf 8560118009301034123428) (lf 16040845519) (lf 3080313) (lf 3408249))) (node (node (node (lf 2751537157) (lf 138552827412566) (lf 2751537157) (lf 2751537157)) (lf 846777897163571364) (lf 16846151899) (lf 3293443)) (node (lf 14429642899) (lf 103915996946589) (lf 14967070935) (lf 3506485)) (node (lf 125905692598437) (lf 5436399625) (lf 1071983720075411622) (lf 3178845)) (node (lf 7315267629) (lf 1728595) (lf 8523833403) (lf 3408255))) (node (node (node (lf 112711552966797) (lf 2031736) (lf 112711552966797) (lf 112711552966797)) (lf 105015777091751) (lf 53332555702301) (lf 3326229)) (node (lf 6241624093) (lf 12819325111) (lf 141302345441489) (lf 3408193)) (node (lf 56627600613383) (lf 6241787981) (lf 130307497500845) (lf 3514795)) (node (lf 7449485359) (lf 6241820741) (lf 141304224768221) (lf 117658213859356))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dea445c3430839 0x223e347888d8f86 0x59e0b382df04cd 0x99a448c2410515) (w 0x175c311489382c2 0x225e1f0841e912b 0x22662f9859f0801 0x1e2244dc59f0c45)) (q (w 0x1d4c211489d8fa6 0x227e076868b0ce2 0x1d4a450c4e30861 0x229638e88a38fba) (w 0x229e2a385a504e9 0x1a2c454c7dd0dc5 0x22b63e987d09157 0x13cc2f988af8ef2))) (q (q (w 0x9c2458c56f08fa 0x55c0e782fb02ee 0x195432d869b0d7a 0x22ce00386530cb2) (w 0x160a45ac5b30ab1 0xe4c132816302b6 0x22404f48b78b6a 0x18e2041c3790106)) (q (w 0x168413948b98b5a 0x1f8437588bb8c46 0x1d5c3ad86690cda 0x13642678378917b) (w 0x23062d3841e917f 0x230e30585ad0819 0x182a462c23504e5 0x1f743ed48c78bc2)))) (q (q (q (w 0x232e45e841e9193 0x2336124824701f1 0x150a467c643118d 0x1f743de48d18a22) (w 0x1d1a469c5bf0fb6 0x1bfa46ac7530fba 0x1f3439548d78fa6 0x236e2f0860e91b3)) (q (w 0x1f6c46ec7dd0eed 0x16a2470c4f511bf 0x183a3dac6710f6a 0x238e32285e105c2) (w 0x1b6a472c6430b99 0x1ecc3ac46db8f86 0xc2414748e78f32 0x23ae184828a91d3))) (q (q (w 0x1d4a476c7d30e91 0x1dfc3be48dd91ba 0x1b62478c70311df 0x1f0c3a548f391ae) (w 0x23d62cf861e8e97 0x178430648f7883a 0x23ee12088ea91f3 0x188a47ec15b03ad)) (q (w 0x1f7437e48ff85ea 0x240e32288da9203 0x9c2482c8a90df9 0x1842101c2070406) (w 0x1b8c13842078732 0x19863308686920f 0x1df42df866d0f8d 0x1b043b987308d0f))))) (q (q (q (q (w 0x9823bec1cf06e2 0xeb447b4909848a 0x199436143a98752 0x1f4c3df43ad839e) (w 0x1032361c5bf0db2 0x226c20e490b87da 0x243e2d28524921b 0x75a488c2e30c1d)) (q (w 0x1eec34149138bca 0x2456256840c8d07 0x245e24c84ab06f1 0x1b62344c6650d11) (w 0x6442ae49198fa6 0x247617182609237 0x75a48fc18b051d 0x24043ed43018602))) (q (q (w 0x9942da84109203 0x1d3e3bf874e9243 0x173a491c6430b9d 0x1f0c3e049258532) (w 0x24a62de89278e02 0x1f743c9492b8632 0x24be2ee8622925b 0xde2498c5b50519)) (q (w 0x1b040e749338936 0x24d625389108d83 0x115c49bc39106f1 0x24ee44d841e9273) (w 0x93248ec2411239 0x241418a493d83aa 0x19c43718274927f 0x250e48b840c9283)))) (q (q (q (w 0x12ca4a2c7c30fa9 0x10344a1833308b2 0x24e42064947881e 0x18a42f54939881e) (w 0x19324a4c1d508be 0x3c4a3894b8c82 0x10be1f6842f01be 0x168421984b511fd)) (q (w 0x1f6c13b82710196 0xc6437e86710dc6 0xbd4138494785ea 0xbd449f8270929b) (w 0x235e46b87d0929f 0x1f0c3804951862a 0x255618d89538d62 0x13aa4abc3930b09))) (q (q (w 0x4bc1dc846188c2 0x17fc2064959826e 0x9f414d495b8b6e 0xdc446c87a892bb) (w 0xbdc4b0c58d12bf 0xd641f6894292c7 0x1d6c48649658096 0x1bac334866d0fc2)) (q (w 0xbd425e82710dce 0x1d5e3e18756921b 0x25a620e89678fc2 0x24342d085a711fe) (w 0x1f0c390490d897a 0xd9c4b6c77b12d7 0x1944b8c4f512df 0x25d62f0863892e7)))))) (q (q (q (q (q (w 0x1b9e3f087c30dcd 0x19624bbc62304e2 0x1c35e89798f76 0x14d40f8858492f7) (w 0x7c40e3497d8a62 0x75a4bfc58503d6 0x1f0c358498185c2 0x260616d89809307)) (q (w 0x25e4396498584c2 0x23324bcc371000e 0xa2c09b81390276 0xa2c15b85ea919b) (w 0x17aa4c3c2490b6e 0x22bc2fb49898576 0x98a4c6c4f71317 0xcdc4be498f91fa))) (q (q (w 0x264e11a82549323 0x10724cac24104c5 0x19c44834997897a 0x3d424d8466920f) (w 0x266e12181d69333 0x14ca4cec2f50631 0x17942db499f8af6 0x268e2d282709343)) (q (w 0x75a4d2c23504e1 0x24ca4d3c2dd05ca 0x237c3114933895e 0x198e33286629353) (w 0x99a332c2450161 0x7ac4ab49ab857e 0x58c29981c70a6a 0x168c29049ad8532)))) (q (q (q (w 0x199c3a487890802 0xbfc0f681d68f13 0x904448826304c2 0x26c612385b6935f) (w 0x1d6a4d9c16b0a69 0x26de37589b58efe 0x75a4aec25912b9 0x1ddc27949b9848e)) (q (w 0x26f63a986711377 0x11e41f089bf883a 0x270e2eb85f29383 0x16da4e2c2f51349) (w 0x110c2e649c78bc6 0x272e45784f69393 0x23c627988f10629 0x110a4e6c3e10839))) (q (q (w 0x13b44e7c5cd084e 0x17da4e8c3f90aa2 0x20ac166895192a2 0x23cc18a49d388f2) (w 0x66414c89d291e7 0x175417682130b9e 0x12c4e886390c7e 0x13ca4e8c5550aa2)) (q (w 0x273c31f498b9316 0x173c1fc84ed04fe 0x273e2aa855113a2 0x17324e8c4270c71) (w 0x17324e9c63f084e 0x269441e49d5887a 0xc5437e86710dc6 0x1e404f49d7859a))))) (q (q (q (q (w 0x18c16987e90ff2 0x1a2c37e80ed062a 0x35413b86e30ce2 0x20aa3f4c9d71046) (w 0x5d42e7829913ae 0xd624ebc04b0332 0x84c4eb49d98772 0x6cc0cc49d785da)) (q (w 0x276431f41b3841a 0x105402589d713b3 0x276413f85ce93af 0x1544025841513ae) (w 0x275442649d78aaa 0x27762f481d693b7 0x273c4eb89db10b5 0x235c2fa49cf8aa2))) (q (q (w 0x8d4166894e93af 0x27864db827493bf 0x278e06a82350846 0x243441e49e5897a) (w 0x5d44f4c33d13cf 0x201c09d87f293d7 0x13cc1e7848113db 0x16da4f7c77709ea)) (q (w 0x10741ef89899312 0x4e44f786710ea6 0xcf41ac83770772 0xef427689590bda) (w 0x9fc141827d06b2 0x154c02584bd13d6 0x22b434649eb90b6 0x1dfc39249ef8bf6)))) (q (q (q (w 0x220a4f9c6b513e3 0x27a444149eb93d6 0x1a56337869493eb 0x27ae2a889db13d5) (w 0x27aa4fbc4df0865 0x19c1b349eb939e 0x27ee06580ec93f3 0x27ae2a889eb0b9d)) (q (w 0x1fe24fec3250801 0xa6441547f9817e 0x28062a885cf13ff 0x28023a5c74b0fa9) (w 0x19640034a01818a 0x3144f546598cb6 0x17ac23280b08cb7 0x9640b685b7001e))) (q (q (w 0x17b40cc829b03aa 0xa544154a038b9e 0x20f44a68882940b 0x10042d3882b052a) (w 0x19c433386e30e92 0x19c1b2871d0e3e 0x5d443783251036 0x255c29a4a0788f2)) (q (w 0x66450181d10a66 0x4ca501c5ed0096 0x2814501413381e6 0x173422184250852) (w 0xcf450384ed07f2 0x273c4f58a010cb6 0x15442e785510aa6 0x273e15f85f68cb7))))))) (q (q (q (q (q (q (w 0xd924e0c4bd1381 0xeb43d84a0180ce 0x1ea43e686569407 0x12fc503c58d000e) (w 0x9dc47f862101a2 0x282e1c285f29413 0x64c4dcc9b90515 0xce41ba8986941b)) (q (w 0x14c4299802b001e 0x19a43908360930f 0x75a507c4f70ef6 0x9042db8891056e) (w 0x90412f4a1182e2 0x13dc44686b09427 0x91c15b85b68d63 0x22360c981d7141a))) (q (q (w 0x1bb235bc66f0d6d 0x91400746ed8cde 0x75a50ac2611126 0x13b43264a17831a) (w 0x286630a865b0bda 0x174c2148425130d 0x19be33786e0930f 0xce2370c97b039d)) (q (w 0x14d4012897b8726 0x26b60b189ad0a66 0x7540cc8295130d 0x9141ba85b70bd6) (w 0xac007833907ea 0x261e02585310a66 0x13da50dc2951329 0x1ac40d34a1d92da)))) (q (q (q (w 0x19c3f98229079e 0x287e04f881b0d63 0x75c510c215041a 0xe542db89870bd2) (w 0x1b41fa82450716 0x58c0b4800f0672 0x14c4299802b0286 0x28824c3c04b02ea)) (q (w 0x16140eb8399071e 0x16dc44181750bd2 0x3c03683f5048a 0x12c0a1816902da) (w 0x7442c24a218bda 0x14d41c98a1b0332 0x12c4c389ad1442 0x31441549878bda))) (q (q (w 0x154450c8987135b 0x261e23c83f90aa6 0x148235ec6bd039d 0x1cb41b84a218b3a) (w 0xb7c16c81d68e5b 0x289614c8a151447 0x263a513ca23100d 0x28524c7c5af0566)) (q (w 0x12c0c68299144e 0x10a42128a10944f 0xa5450d85d303da 0x287a508c04b0332) (w 0x199c3bc84f7078a 0x9c2ea85f70fa2 0x96c0b985b70046 0xafc23c81750286))))) (q (q (q (q (w 0x2844106821503a2 0x10042cf85f684b7 0x287e33387490fa2 0xc9403383650e3e) (w 0x16da514c8751042 0x109c21585d304ae 0x19c40d42578c82 0x32c516c0ed1457)) (q (w 0x172433384330d1a 0x96c2fb82630fa2 0x16b42d785d51292 0x28441098a2904ae) (w 0x11e42f6833d057e 0x10cc2e4826684af 0xf7c25a80cb0286 0x100427980ed0356))) (q (q (w 0x1d243bd86910d6a 0x199c334866b0cda 0x1c7c39087230e4a 0x5d443783251402) (w 0x95c23c881b00ce 0x15542a8833d144e 0x286441580bf0aa6 0x95e32d8987018a)) (q (w 0x220c12dc6431101 0x17844e885cc8cd3 0x1c8633488831102 0x2444392c5af04c9) (w 0x3d4233474985c6 0x1c824c3c5e709c2 0x1a32390c5550aa2 0x5ba36cc6d90fa6)))) (q (q (q (w 0xe44309825d03da 0x2746298802b0672 0x1ac24aec1b112b9 0x184c234838d013e) (w 0x149c44e871e871b 0x15b443783251402 0x5cc0118027071a 0x15ec4e8438d8286)) (q (w 0x8341c6881a93a3 0x160430281d7042a 0x201a1c6c5e502ea 0x28464998581817e) (w 0x5c612e81ed02e1 0x27441c68a110c26 0x25742db85e306f2 0x173c0d883f9067a))) (q (q (w 0x154c2a885cd084a 0x1adc0d5438d869e 0x26b24e8ca010e4e 0x1b404f4a19852a) (w 0x289e015838b072a 0xc94514c9f106c1 0x27c0d583c50d6a 0x5cc4378023004e)) (q (w 0x8a43f98a270a62 0x50c033883d128e 0x854106881b067a 0xde450c819903a2) (w 0x154402585b70bc6 0x95c390834f0aa6 0xe340d8895d0b92 0x2844308494782ea)))))) (q (q (q (q (q (w 0x3c015853102e2 0x12c4a385ad07ea 0x6c41a785530aa2 0x251e44e86ae82e3) (w 0x19c19281ab0a4e 0xde42bd881b10de 0x15b42fe85b707e6 0x5d40d8895d02e2)) (q (w 0xe340a1834f0aa6 0x6c6011806c82e3 0x27424aec1ed04c1 0x2746033886f064a) (w 0x17f40cc893d0b6d 0x5ac298816d111a 0x98249ec00b0056 0x26b412285b70c02))) (q (q (w 0x206c4e8893d001e 0x154c0258175067a 0x1094214838d0286 0xe362a881710ba6) (w 0x56c12289a103ad 0x12c007818d135a 0x5844d6493d8aa6 0x174c212838d127a)) (q (w 0x201a0b8c55102e2 0xa6405f8a1505c6 0x16da1c6c04b135a 0x1c8a49ec25f0c02) (w 0x284634889a18f66 0x23fa3fcc0c50ff1 0x1b8c3ed894d0b42 0x1ddc513c6711433)))) (q (q (q (w 0xa545094a2f89ea 0x28ce38083189463 0x1f9a51ac0f30579 0x224251bc06700c6) (w 0x15f42994a39852a 0x21bc0a689d09477 0x267c40d882b147b 0x16dc2f18a3f86f2)) (q (w 0x5d419e829504fa 0x20ac120893c9483 0x28ec43789d1029a 0x29042e7881b111a) (w 0x154c2a88175067a 0xa5451f49d1869e 0xcf41f984250ba6 0x17f42998a3c884b))) (q (q (w 0x9f440d882b0b6e 0x5d42e685d3052a 0x28f421489d0947b 0x15440ba833d084a) (w 0x253a212c34f0aa6 0x20ac49e82331356 0x5d42e7883d018a 0x201c4998748927b)) (q (w 0xd3c2e4829b017e 0x5c41c68425127a 0x15442a982570e42 0x24f62d086228e93) (w 0x11ac4bc49ab929a 0x13cc05b80c301a2 0x19c4345877701da 0x28bc1e583c71432))))) (q (q (q (q (w 0x9dc45580ec93a3 0x12d421980cb145f 0x206c17a806713a2 0x10940ba8749107a) (w 0x5c41c682570e42 0x168411e8a088e93 0x19c437187db129a 0xc9417a8a010e3a)) (q (w 0x267c437883d1036 0xfcc00783790022 0x6640fc874907ea 0xcf40b8838d084a) (w 0x154402581750a76 0x95c390834f0aa6 0xe36476868c82e3 0x109632a8653000d))) (q (q (w 0x5c612b81711101 0x19c412bc68b01d9 0x35421086538ea6 0x173c17a86688cab) (w 0x19c40f47219082 0x1bac13b87210532 0x354210875b0cda 0x15440ba833d1082)) (q (w 0x288c130472187c2 0x274612082950e93 0x174a504c0ad0b6d 0x154427682950886) (w 0x195251ec17107f2 0xcf451e88410e42 0x19560b8885f07c2 0x1a44359c7b30d65)))) (q (q (q (w 0x28f6062882e8e43 0x11ec27946558caa 0x27864f08420947f 0x108a520c0d5046a) (w 0xc243204a438196 0x17dc0f2877c948b 0x168411d82f30be6 0x9dc25d84b706fa)) (q (w 0x100427984f704ea 0x1d1c3bb87cf0dd6 0x1d4c3ad86710cda 0xf8423c80d50842) (w 0xcf40ba883d0cdb 0x90414a82608eb7 0x90414a88ea948f 0x2b422e83f69493))) (q (q (w 0xa1c4ee85b70c82 0x291c50d81ed1492 0x64c41583f90482 0x11762a985550eb6) (w 0x27443adc0bf1019 0x117441888430326 0x11760ba833d0cda 0x1172336c9cf04c1)) (q (w 0x216c062833d1382 0xc5222ec1710caa 0x28940cc465585a6 0x289606880ec939f) (w 0x1a3a524c5ed0cd1 0x292e380868f8f86 0x293614a891d100d 0x5d452689e90cd1)))))))) (q (q (q (q (q (q (q (w 0x1174062882b0bda 0x12f44de899688bb 0x216c05f845c93d3 0x178431d445d82e2) (w 0x154422e89c8949b 0x5c627683f902e2 0xd6222ec34f10b5 0x5c4025845d13b6)) (q (w 0x64c52689f50aa2 0x27262aa81750426 0x269c15881f505cd 0x16dc201860f0c16) (w 0x16341788a028807 0x276e30f86230412 0x13d405e83cf13d9 0x276c3ed86710eee))) (q (q (w 0x17542f281d703b2 0x12f409b81390806 0xef41dc88831056 0x14ec2218359073a) (w 0x10542e6855309da 0x293413e8283052a 0x12c4e4819904fe 0x100e2aa85510b9e)) (q (w 0x220a4e4c0bd100d 0xee44f18975097a 0xcf441e882b06b2 0x100c0c88299082a) (w 0x173c2aa804b02ea 0x10f442d44038aa2 0x5c4201884d13db 0x9d2201c5510b9a)))) (q (q (q (w 0x5c442649f5846a 0x294625e885a949f 0xde2529c4690819 0x10341c88a55892e) (w 0x12a452a4a57881e 0x10f41f68a5694b3 0x2946528834f14af 0x216c52dc3ed0865)) (q (w 0x29762a885d30506 0xf7c0658653132d 0x91c17f85b7141a 0x194e0c981d70bca) (w 0x269c03c813b0225 0xf3c23488070fe6 0x1ddc27a84f3017a 0x265c2cf89da94bf))) (q (q (w 0x297c33887530fb6 0x19c32987db83b2 0xe7442d881b1056 0xcf42e4843d06b2) (w 0x29442a9804b0a76 0x64c0c88403149e 0x75c07989c88ca7 0xee441581390fb6)) (q (w 0x10541ac839d077a 0x256a3edc53b067a 0x1f6c52e885b0856 0x293c52885530096) (w 0x9fc14181930806 0x154432985d304fa 0xc54165882a8857 0xbd450c86710dfa))))) (q (q (q (q (w 0x5d45288807107a 0x10341f6885a8ca7 0xcf44f38653095a 0x194e2158a4f02ea) (w 0xcf441e890d10b5 0x5d42158653087a 0x100c2f68669149e 0xa644c08a148857)) (q (w 0x295c1ac4653831a 0x1b8c4a6883c8fb7 0x13cc2d387770ce2 0x216c25e846913d2) (w 0x1c74500495b867a 0xc744cb87530ce2 0x256c206841307be 0x5d442d85d3052a))) (q (q (w 0x64c4f3495b867a 0x26124f3c175067a 0x279c4c2c1990482 0xd3c42d895b0b92) (w 0x292402585510fb6 0x6742018a4f0856 0x100c329881a8807 0x3a201c04b0856)) (q (w 0x16d41228411004a 0x56c0f48263038e 0xfc4007442b942a 0x266c13185b702c2) (w 0xddc4e784b30856 0x263c21e835906e6 0x63414c8a150ba6 0x12c2a985510322)))) (q (q (q (w 0x10842d382748857 0x100c215881a8ca7 0xcdc29a47db89da 0x263e4f5888092b7) (w 0x194a4e7c5af1295 0x3b24f3c6e30ea6 0x19c434589eb80ce 0xcf442d80d513ce)) (q (w 0x4e250ac7db02ea 0x285441e4a198202 0x250c1754a158326 0x28541a7843d07da) (w 0x28560ea81d10806 0xfb449c842f0865 0x13b41a789d5087a 0x12c20185550aa2))) (q (q (w 0x17244c7442f8426 0x3a4c7c40302e2 0xfc41328a498056 0x294620684130b6a) (w 0x16d41228a490821 0x29444c7826104ce 0x982528ca150096 0x27a52bc5cf139e)) (q (w 0x6c435880a3020e 0x17344e782650286 0x11a42598a57131e 0x15542a8817514a2) (w 0x1f6c27684030856 0x28541068213042a 0xee41d8837706e6 0x41e025842f06b2)))))) (q (q (q (q (q (w 0x6c618d8a4b01d9 0x252a0d3c953034d 0xee40eb82b3055e 0x9840f6843d06b2) (w 0x90450d85cf0ba6 0x10ac0838199052a 0x15542a8804b09da 0x3544f341078806)) (q (w 0x7d415982ea8857 0x175c17a8950885f 0x5c4083884c8d63 0x199c3e885f2820f) (w 0x1f6e16685f482e3 0x26924a5c14d0355 0x2f43fd498f927e 0x202a4e7c3ed1286))) (q (q (w 0x277c4a782cb1286 0x10f40ba89cf046a 0x293c201834f07da 0x217c4f288408597) (w 0x2796078810e939f 0x100c16589df139d 0xd62165c33d02ea 0xb2c41e49cf8096)) (q (w 0x277e03c80a08597 0x1a5a50ac5a10bed 0x10f44b246978f96 0xb344c74965939e) (w 0x19c4215845c931f 0x10ae19e85f70f9e 0x69410f81c71035 0x95418d804f0286)))) (q (q (q (w 0x1a2c36b86fd01da 0x8d406a89e70ce2 0x10342e4885b059a 0x16b42ea842b08d2) (w 0xcf44c782ed0c82 0x293c2aa855102ea 0x19341dc834f059a 0x293c20184ed12ca)) (q (w 0x19a405e8807107a 0x19c44f41c78596 0x108c46e84f48597 0x117650880ec8857) (w 0x23343fa83cf12e5 0x26cc43947f5867a 0x1d4c33886ad1296 0xfc42028997001e))) (q (q (w 0x17ac0eb85b707be 0x174c3fa828505fe 0x12f40258175067a 0xcdc209428590be) (w 0x1ab44a58873080b 0x3c3a984690ce2 0xf7c1f8899713d2 0x4e44c48067067a)) (q (w 0xa142e4827f04fa 0x19a425e889f0196 0xef41dc806704b6 0x12c0ba833d06ee) (w 0x64c52785530aa2 0x217c0e38191103e 0xa1602583590806 0xd3c4b280bd1015))))) (q (q (q (q (w 0xa165278403050a 0x174c14189390865 0x15441a7843d07da 0x13aa3fac1c7149e) (w 0x13ae1dc862908be 0xa2c0e9862b0bd5 0x18a62d785ad111a 0x216c21184ef06c1)) (q (w 0x19c433587530e46 0x32c19e868b0d22 0x16b42348411063a 0x32c2ea85f7145a) (w 0x199c3468a2c8c57 0xb34065862b0fa2 0x4e408181368c57 0x172413f840d0966))) (q (q (w 0xddc1de862b0c52 0x16b427589cf06e6 0x293c201855309da 0x1fd414281c70322) (w 0x13b4522864c850b 0xee42018555050a 0x12f441041c7838e 0x9242db42859026)) (q (w 0x3c405844eb87e2 0x41c0e3882a8aa7 0x71c32d8880838f 0x27541ac41c78806) (w 0xd643fa882a8807 0x293c0e38403020e 0x98a083c04b0aa2 0x1f7435641c78466)))) (q (q (q (w 0x952314c6e30807 0xae42db462b91e6 0x23643b542b98576 0x196e26482bb86e2) (w 0x252158c2b105d1 0x8a418d4095842a 0x199e4db842085d3 0x7b4175427984f2)) (q (w 0x19c62eb88fe8cd7 0x84c371c9d313b1 0x2092391c04b0332 0x20d23e8c7e9131e) (w 0x18fc17687d10fd2 0xd641dc83b1077a 0x29041f088508fa3 0x20bc420885f0882))) (q (q (w 0x27742e687d110d2 0x12c19e81750bc2 0xc6448282768fa3 0x1f4426d86388fd3) (w 0x1c8c492818d036e 0x15542a881070366 0x278c41347f58096 0x12d43fa883710aa)) (q (w 0xcf40ba87d10c72 0x634492804b0366 0x15540838723036e 0x10fc43241b38aa2) (w 0x15440d985cd036f 0x9fc37141b3820e 0x15542a8804b0366 0x6ce44185510b9e))))))) (q (q (q (q (q (q (w 0x1412371c2950b9d 0xe4c299472389aa 0x1fd618e84128fa3 0x2192417c2cd0635) (w 0x6cc441888d8c8e 0xfb420741b3820e 0x2366169831a919b 0x148a479c7dd0f0d)) (q (w 0x10f42e949058b4a 0x259603381ac9273 0x25ce21085a30a85 0x14da4c4c0bf0ff5) (w 0x24c09a498f8b66 0x26de04580a29367 0x17424e7c7c30fc1 0x14542ad49d38882))) (q (q (w 0x44a4f3c56113b3 0x164c0eb49e980f2 0x29064a2878a9423 0x10c2527c4d10861) (w 0x10d2528c3f30996 0x3a52bc0e107ea 0x100c3a94a5d81c2 0x298626d863c94bf)) (q (w 0x298e2a488e70841 0x2996024804b0519 0x1df2533c3bb0b35 0x151a534c5890b16) (w 0x14542ac4a6b8b46 0x1e2e3e1878a94db 0x1832537c77f0f1d 0x273c3cb4a718ada)))) (q (q (q (w 0x1e663d98798939f 0x1e4a286c4a50a19 0xcf42af44038806 0x29042fc47938b0e) (w 0x32c14645f98a4e 0x1ecc3c64a4182ea 0x29ce2b085d28f1b 0x98c13082af0cd5)) (q (w 0x29d60c982888cd7 0x17dc3e0c9450f81 0x29de2eb89458b76 0x1ef253cca6b0841) (w 0x16ec2118a7b9146 0xcf42a34a7d8686 0x16ec53d841e94ff 0x234c44a4a8187c2))) (q (q (w 0x296e21d8a5a9507 0x43a542c31d0a49 0xd0c42d4a8781e6 0x149447987529513) (w 0x14441a183250842 0x23ce020855a8ea7 0x98a545c5ab0c75 0x198c0034a8d8b66)) (q (w 0x2a3e26984368cc7 0x4da548c1970519 0xc1c1804a938116 0x2a560ea82ea8603) (w 0x18ea54bc16d04c5 0x85c1444a998b0e 0x1784183863b1537 0x2244109828c953b))))) (q (q (q (q (w 0x17940eb8a9f8482 0x2a8e28885449543 0xa3a4aec95d04c5 0x1fca552c17505da) (w 0x1c1c3824aa78452 0xc5e3f283170e0b 0xc141478215026d 0x2aae18088909553)) (q (w 0xd0c556c5110a8d 0x2ac60f38230955f 0x17da4d7ca9f135d 0x2a744c04ab38bae) (w 0x29bc3494a9d8482 0x2ad6023828894df 0x10323cbc7c30f2d 0x175c31047c3893e))) (q (q (w 0x75c181863c956f 0xc944394ab993ba 0x9c0f781729577 0x2560218094957b) (w 0xea2217c605085d 0x197c00343a98986 0x195e32b80068cbf 0x73a003c65d000d)) (q (w 0x1aec0e7465d8d72 0x73e35f81ce8d73 0x8fa105c6c50415 0x1b4411f46bb8da6) (w 0x8fe36a823e8d7f 0xab2362c6ef0559 0x1ca41b842ad8de2 0x1b4e39583708da3)))) (q (q (q (w 0xdc236ac72f06e1 0x1ccc1b846ef8e62 0xe2639a838886e3 0xfaa1d7c737075d) (w 0x1d141f546f18e86 0xfae3a083ea8e53 0x144a395c7850a25 0x1edc2d445138f06)) (q (w 0x16a63dc85a88e5f 0x1b121d7c7dd075d 0x1f4c1c446c58fa6 0x1cbe3e9872e8713) (w 0x1a4a105c7b30415 0x1c1c33a46938efe 0x1a063e586808ceb 0x1c42351c7cb0d45))) (q (q (w 0x1f2c3d347078f96 0x19763e5865c8e23 0xfaa368c7cb0da1 0x1f343b043eb8f96) (w 0x195e3e686568e63 0x1afa35cc7cd0d71 0x1f3436946bf8f9a 0x19e63dd86788da7)) (q (w 0x1a9a34ec7bb0d39 0x1eec38546a78f76 0x1c563dd87148e17 0x1c5a35dc7bb0d75) (w 0x1eb400347178f5a 0x73e3d681ce800f 0x19f236ac7ad0da9 0x1dcc386467d8ee6)))))) (q (q (q (q (q (w 0x1c663b987188e1b 0x1d9a399c7730e79 0x1dcc3b847358ee6 0x197e3b9865e8e6f) (w 0x19ca377c7730ddd 0x1bec35046738df6 0x1a6637d86988d43 0x19fa355c6fb0d55)) (q (w 0x1bec367467f8df6 0x1bee506828e8d9f 0xc6a041c0090105 0x534293473d9252) (w 0x53448782548e83 0x257401181728e87 0x22743a1474584c6 0x6442ad47439232))) (q (q (w 0x1f9437682728ec3 0x1dc633582888ecf 0x1dce26684d706f1 0x160c3bfc1f50c1d) (w 0x1e161c985ad0f07 0x127c461840d0826 0x257417582608f4f 0xa2a3d6c5af0bd2)) (q (w 0x249c18a47b38602 0xe143be47b78b7e 0x1ee6291852503be 0x19623ddc3431051) (w 0x108c1f487cb868a 0xc9443a47cd883e 0x9040b082628fa7 0x1e0e3c1860a8fbb)))) (q (q (q (w 0x243e36e878d0a45 0x23fa493c31d0821 0x2af408949298bbe 0xf941f18978941b) (w 0x287650e836887cb 0x168c13381430a49 0x7c42c14abf8802 0x23b444e8abe9583)) (q (w 0x183c0f589129587 0x10f42e849138c26 0x5e40bf86e0958b 0x2b262f0863c958f) (w 0x2b2e30785af04c1 0x24ba566c0cd0cb1 0x2ac077492f8972 0x160c2d786108157))) (q (q (w 0x2af403c807b04ca 0x16b421a40ef8226 0x2b460be8aa2959f 0x2b4e003868501b5) (w 0x18e256ac2431469 0x1b8256bc587096a 0x6ac138814f0476 0x137c1f9899895b3)) (q (w 0x37c05849998bc6 0x3c41228adb87ea 0x2b7e003868495bb 0x30c05b80d10cc5) (w 0x14c3314ae181da 0x2dc5708ae380b6 0x2b9e46f84f295cb 0x2ba623584b9125e))))) (q (q (q (q (w 0x198c11d80cd04e5 0x5240bd8177075a 0x2bae0d781ad029e 0x334576c23d04e5) (w 0x2bbc5718aea95df 0x2bae35987c495c7 0x11ac2004af18b86 0x2bd625c84f295e7)) (q (w 0x14743974af788d6 0x2be62d382728a3b 0x99257dc4e70c81 0x17943074afd8286) (w 0xb5c0e786f495ff 0x44c55e82648deb 0x1c33d4b01895a 0x2bd62378af49607))) (q (q (w 0x2c161c9802b0675 0xdc2583c17d0a8d 0x1adc5714b0995c6 0xe5c3074ae38dda) (w 0x2c36059865e9617 0xda2587c5a104e1 0x9d2588c067064a 0x3445664b1382f6)) (q (w 0x68e0d180ec959b 0x22ea58ac8c90d15 0x1ddc37688bb9192 0x11e427b4b178f02) (w 0xe54014833a9633 0x17da58dc1130822 0x3940074b1d8bb6 0x2c860748a5c963f)))) (q (q (q (w 0x2c8e0fe81ff0c41 0x99c13282410539 0x2c9e01b81aa964b 0x1adc34a805301da) (w 0x1b443cf85789653 0x2cb60ef83811657 0x2cb4597c3e313f9 0x2cc627b84f30742)) (q (w 0x23bc59883250f11 0x170c3df88ed0f8e 0x2cae0ef8b2a9663 0x7f40fd8b0f1645) (w 0x2cd600e85269667 0x9c239cc6d10e71 0x148429385a5033e 0x1efc44e87c90dda))) (q (q (w 0x2ce60ef8578966f 0xdc259dc3091591 0x1f2459480db0d12 0xdc417883ac8d13) (w 0x2cfe1108315167b 0x2cfa5a0c1931301 0x50c0ed8b25057e 0xf2c07680a70d12)) (q (w 0x1a54382819d00ce 0x12e41d085c30f92 0x2cdc19489788d13 0x2cb405380d105ea) (w 0x1a2403383cb01da 0xe842e187c90d2a 0x147c50046898972 0x1a0406d8b290072))))))))) (q (q (q (q (q (q (q (q (w 0x27c40ef85790f3e 0x19c07680a70f8e 0x2b7a340c7c90d2a 0x2ca429380db0652) (w 0x3b405387bf113a 0x2b7e3e4869500ce 0x1aee15486bb0d79 0x260259bcb4110f9)) (q (w 0x14745004b3f842e 0xc5435d8ad30072 0x50c0a78b25057e 0x196c229845515be) (w 0x29c3408221044a 0x93c03383cb01da 0x1f2434a8705033a 0x170c3e389f10f7e))) (q (q (w 0x109228ec6890742 0x2b441a68a010652 0x1c1c38882210b1e 0x24b40ef85790f3e) (w 0x1f1c4f883a10f7a 0x19c07680d1014e 0x3222bcc7c90d2a 0x197c33d86c10586)) (q (w 0x9bc1948315000e 0x1e05381ab0a4e 0x197c340c2ef0d81 0x1c0cf814f15b2) (w 0x3442bc8221044a 0x19c1e580ed014e 0x1c1412786890a3a 0x1f2435b86950dda)))) (q (q (q (w 0x13cc59887bf113a 0x170c3e388ef09ee 0x14762c68620800f 0xdc22bcc5a50a8d) (w 0x7ec13b46898d9e 0x53c0d5471183fa 0x2c8c162877c95b3 0x17cc2b781dd0bae)) (q (w 0x23242eb8a770972 0xe843df88ad0f7a 0x170c3e388ef09ee 0x2cc60ee85fa95bf) (w 0xcac3c44b418ae2 0x2cbc32d4b438ade 0xb1458e4b2f8742 0x23b459784f6968b))) (q (q (w 0x1efc5a187c711de 0x2b441a64b2f8b86 0x419480db1402 0xdf451085f2968f) (w 0x2d1c0644a218ade 0x29c2ec85f705a6 0x163c03380ed0efa 0x19f433087190f62)) (q (w 0x1f2434a86c1075a 0xe844f887bd125a 0x1f1c47784f71442 0x1efc4568b45113a) (w 0x2d0412782210b86 0x19f62e187bf115a 0x19f2581cb030191 0x1e0038adf165e))))) (q (q (q (q (w 0x13ca33ec1431649 0x170c3e388ef000e 0x2b7e01c8546800f 0x2cbe0ff81fb1545) (w 0x1704291878d0f89 0xeac2a14b418a22 0xdc56f4b47874a 0x3b434a87c895bf)) (q (w 0x19643654b498b82 0x2d2e1c08b388d97 0x14825a6c2ed04e1 0x53c59a4b4f8a22) (w 0x2d461e3872c966b 0x2d4e1c183870a4d 0x1d9405b80b3091d 0x2d5639686d50cb2))) (q (q (w 0x2d5e13285af0c1d 0xd9a5acc3871655 0x3b40538ad30072 0x2d6e27781a5029e) (w 0x1b4c17887a90a39 0x148c5a0859d0efa 0x23243df889d16a6 0x71a28ec5c30f7a)) (q (w 0x2d6c134894d053a 0x2d6428e8143033e 0x1c0ce844d097e 0x27c43e486950dda) (w 0x89411085c30f8e 0x14761d687a4838f 0x11bc0644b5b9672 0xf1c3be4b5d88d6)))) (q (q (q (w 0x73c33d8b5d16bf 0x2c9415f831505e2 0x6940a780ed014e 0x1c140ce824f0286) (w 0x89411087c90d2a 0x1f1c47784f506fe 0xbc4497467b8b86 0x276a5aecb5b16b2)) (q (w 0x2d742918b410b3a 0x1ef446487bf113a 0x2d6c2914b5d8b86 0x189430f82f10b3a) (w 0x1efc44e8b5d0746 0xdfc2e187bd1192 0x1c0e384f50cf6 0x8842e187c711de))) (q (q (w 0x177c31141c7844a 0xe1c290467b85e2 0x2d8634a89ea96bb 0x2bea5b1c51115bd) (w 0x9041488b37167e 0x180418a82ed107a 0x1042300cb25057e 0x18044288afb87da)) (q (w 0x2d8c500831d07fe 0x11a40ce8ad30072 0x1ef449687c90e0a 0x32c2e187c713e2) (w 0x3b40a78143014e 0x170c3e48695034a 0x2cdc59f8a4c8c03 0xafc18a82ed0522)))))) (q (q (q (q (q (w 0x20f4440824116ae 0x18040658ad316c6 0x1ef4496870508d2 0x3b4053814f0286) (w 0x170c3e48695034a 0x1f220e3c1c7000e 0x622300c5c316c2 0x1e943528b391682)) (q (w 0x6ac05386630cae 0x1f2459486b700ce 0x170c3df889d16a6 0x62259bc2210c02) (w 0x2ce4288879f0d46 0x740d585270a4a 0x2ca45a98b3700b6 0x1adc1108007038e))) (q (q (w 0x170c3df889d0f92 0xc5417786bc838f 0x34432c8267057e 0x6940a780ed019a) (w 0x1a8e11282210286 0xc5416183ff1605 0x2ce429386c105de 0x884331865f0f4a)) (q (w 0x280259bcb53044a 0x1cd4247836f069a 0x2ce43cf87a30e0e 0x6ac293817d0176) (w 0x2cdc02d80c3003a 0x2ca45a98601019a 0x71c134829d0d46 0x1c14003819d049e)))) (q (q (q (w 0x22743e486b70d2a 0x170c3e389f10f7e 0x13d41d1861e838f 0xbc418a4601897e) (w 0x17bc28d87b48d47 0x1c1e1e383668a37 0xd9c59bc3c70da1 0x32458186770072)) (q (w 0x6940a780ed014e 0x1a54236847d049e 0x170c3e389f10f92 0x2c0a0d2c4790902) (w 0x198406d4677814e 0x149428881890d52 0xc02d801d0356 0x227435b824f0cee))) (q (q (w 0x2ca423c84810f7e 0x1a544f585c30f92 0x2c0a001c5c30f92 0x17c418a4b3f819a) (w 0x740d5852704de 0xc5b08b3f00b6 0x1c1412782211652 0x1efc44e87c90d6e)) (q (w 0x69423c84810b86 0xda2001c007038e 0x5f406d4007879e 0x1c5400d834d0356) (w 0xe405386770d0a 0xf1c07686d50e5a 0xc74033836906ca 0x1a5435b89f115f6))))) (q (q (q (q (w 0x170c42487c90f8e 0x11e423e846d0902 0x6962348003049e 0x674171813b1601) (w 0x17c60c98290838f 0x1a1605380bb15a5 0x5641b38b370d35 0x402980391652)) (q (w 0x11bc23f89eb0d0a 0x1a544f881c71006 0x170c3f787c90f8e 0x9041278229044a) (w 0x4ec58d41c79072 0xc52342c3ed05c6 0x2ec07f865f0d02 0x33406886851006))) (q (q (w 0x1f24382869513d6 0x88411285c30fde 0x71e0e384690452 0x2b4a340cafd1651) (w 0x1a044f580c3016e 0xb8c2e187c90d2a 0x904439847b1006 0xfec3da46859072)) (q (w 0x9c4153817d0a26 0x1b04177823b062a 0x28921fdc2250442 0x197c1fd4a2580a6) (w 0x1a5406180b7144a 0x1f243de87050dda 0x71c42486850b82 0x69600181a510e6)))) (q (q (q (w 0xf2c1b2801d065d 0xfb421c833d00ce 0x32c4f541c79092 0x564594866287f7) (w 0x1a84076801d014e 0xcf4387806706ca 0x93c1fd8439038e 0x71e42483ed0d2a)) (q (w 0x71a342c01b0355 0x1f1c4f887c9044a 0x56459441c78b86 0x1b0435e865f0d3a) (w 0xb8c05f880295fb 0x2d144398ad30d02 0x30c12780b715fa 0x8844f588390482))) (q (q (w 0x1322340c695044a 0x16343da862107c6 0x9c4153817d0e56 0x1ec4177823b062a) (w 0x2dc5728afd0eea 0xe840e380c30d02 0x23bc27984f7096a 0x1bb434a88ad1192)) (q (w 0x1efc3de87c70e0a 0x88411285c30f92 0x77c59841c7849e 0xc0d281c68993) (w 0x53c02d81ae8007 0x6964f887c680b7 0x18020e3c5c306d2 0xf1c1a646818b3a))))))) (q (q (q (q (q (q (w 0x2bf60cb82908eeb 0x6ba580c67d035d 0x28345924af195e2 0x2ca60738290941b) (w 0x2c02598c4b5086d 0x1e22580c19d0d6e 0x2cc259bc37d0702 0x1eac2c64b31867a)) (q (w 0x2d9625f8622967f 0x12ca5b3c5df0c41 0x1f125b4c40f0722 0x2c025b5c5c10f32) (w 0x1f2439e82bf00ce 0x2262001c0030b86 0x15da44cc37d0702 0x16323d1c6ef0f46))) (q (q (w 0xb443704b018f62 0x13cc44780ec96db 0xe001885a911f 0x1b02351c2c50d45) (w 0x2c925b7c221044a 0xbdc18c4b7185c6 0x13d44b6836896e7 0x2dd638286a292db)) (q (w 0x2dde37e88c90c45 0x21fa37cc6f905f9 0x254c0d640038006 0x2b6432c4b798632) (w 0xbbc066826f0d7a 0x1adc18a8a2501da 0x17dc3ec87050d2a 0x5dc1798b7895b3)))) (q (q (q (w 0x2df62d5864096f7 0x10e25bfc7050629 0x25bc27b4b8187da 0x2dde5bb831492df) (w 0xbc42ef848f0586 0x2e0e368877d0ebe 0x10025c2c67b0ef9 0x1a545724b8787c6)) (q (w 0x2e141b88b830fca 0x2c225c1c2250442 0x1842584c8a91306 0x22a445d4b898bca) (w 0x2e2e18c86fd1177 0x6aa5c6c32906c9 0x14440be8525128e 0x2e3e2c3861e928f))) (q (q (w 0x2e46052811b013d 0x2e4e065833d086d 0x103420783910675 0x22525cbc00b172b) (w 0x22ac5774ae795ce 0xdc432c8ae51733 0xc741b24ae58e5a 0x1a444d0840f1737)) (q (w 0x10c4065833d01da 0x2e761f6843d0866 0x52416885710bf1 0x4a609480a08bf3) (w 0x103a5cfc5d71315 0x1e7249bc40d126e 0xb4c4a84ba18dda 0x275c18a4ba38902))))) (q (q (q (q (w 0x12fc25c86ee93af 0x2dee1108b7a974b 0x2e9e25f84b90e59 0x2b3432c8b9901d9) (w 0x23245b38b6e9733 0x2804393871d15c6 0x1ebc38a858d069a 0xbd45d28ba706e2)) (q (w 0x17e238ac4b9097e 0x198c36083710bb2 0xf2c05b80c30cbe 0xc9423c8a1d078e) (w 0x2ea656680ec95c7 0x1bbc579c3e315e5 0x2c445b783c70796 0x23b435989a1035a))) (q (q (w 0x2eae192868d0d22 0x2b8c16285db15b1 0x2c4256ccb7b08f2 0x22744d085211696) (w 0x8ec13886e50dd2 0x53c5cc87a10d7a 0x3441928511128e 0x241c35647a1945e)) (q (w 0x1e8435e81ad0476 0x251c0a78b990292 0x1e8651780d1064a 0xb5c0d689530621) (w 0x1bcc3d081cd0442 0x251c0a781491732 0x1e8651780d1064a 0x1ae45b78149035d)))) (q (q (q (w 0xf1c1a687130e32 0x1acc4d08b1106ca 0xbbc13780ed0d22 0x5ec0bb817d064a) (w 0x2b8c0e58ad88e33 0x25b41e38b82920f 0x241c19284770e2a 0xf2c0618ae4928f)) (q (w 0x2b665748a1d078e 0x1bf438083c71611 0x251c38a831912da 0xc945748ad908ee) (w 0x251e21e840e8e2b 0x10324d5c8c91355 0x189256cc3ed087a 0x2ea435e4ae38fca))) (q (q (w 0x190c47c4ae59756 0x1c8639080ec9613 0x27ec1464b4b835a 0x2de438081750d1e) (w 0x39c4d74b838632 0x2e66001883d052a 0x241a5d6c6431591 0x2eb45d58881144a)) (q (w 0x1c6617682ef0e32 0x287408583c50251 0x183455c846903ee 0x1784171830b0c1e) (w 0x19a4440813b1592 0x2fc4038a25120e 0x87c4418b7b064a 0x5ec5724129954e)))))) (q (q (q (q (q (w 0x11e44838b450002 0x15b42348788943b 0x22042f08b090c1e 0xc5415f8a1d0cd2) (w 0x1a3434788ad0e02 0x2dec19282250252 0x1c6c3ba41299106 0x25ac5708b1106ca)) (q (w 0x1c040be817b0d1e 0x1c64094831916f2 0x4a65bd83251106 0x241c38a817d0f41) (w 0x28ba38ac2f5017e 0xbd438a80d102f6 0x93c5bd81290e2b 0xc4378b9d109a))) (q (q (w 0x24da094cb9900ce 0xfb421e84df09ca 0x220a001c003109a 0x93c5bd871509ce) (w 0x2e64033886f0006 0x11e427940038252 0x137e1e684f68253 0x98a38ac48109e5)) (q (w 0xcf421c47198b5e 0x11e442047758196 0x2b0c15f8a1e8f13 0x1bf445482728f43) (w 0x287646b831a920f 0x66245dc2f51175 0x2b962ad8557042e 0xc62519c68f1465)))) (q (q (q (w 0xbd45c54b7b8dfa 0x2e660be8b789717 0x25d45cec2190b31 0x2c2c5844bab9592) (w 0x29c615f8a709617 0x187a5d7c3f5001d 0x187a5d8c4f311be 0x2a745234bb38bae)) (q (w 0x29d25dbc295176b 0xc42d4bb9860a 0x2eee043809a8007 0x6aa5dbc643176d) (w 0x1c6c1a646298c52 0x1e0318006977b 0xf1c1b083a509e9 0x2f06168873c977f))) (q (q (w 0x13da5e1c68709e5 0x2cbc18c4bc58d0e 0xc842b78520978f 0x2f2e1c9833a9793) (w 0xd325e6c511168d 0x13d25e7c36100aa 0x2f3c1b44b47968e 0x1e3c3a78400979f)) (q (w 0xbcc0c082708e9f 0x2b340c1827497a3 0x2f4e36086bd0cbe 0x2f561d1839f0a85) (w 0x1ea42c74b47968e 0x89e113831a97af 0x10c25ecc18b0511 0x78c0aa4bdb89ba))))) (q (q (q (q (w 0x2f7e3df85be97bb 0x6ce2ab81b30ab1 0xeec1ad4be18c2a 0xde25f2c54d17c7) (w 0x2fa624e8be78922 0x13d25f5c0ad07ed 0xbd418a4bed879e 0x2fc632485d097df)) (q (w 0x104a5f9c6470ba1 0x1e845ef4bf5893e 0x2f9431c47a1864a 0x2f96192836497bf) (w 0x107a479c03f11e5 0x237420f4bf78b3e 0x15b429048dd89e6 0x2fee2cf898a97f3))) (q (q (w 0x5ca5fec3e111b9 0x17ea5ffc02b0a5a 0x25740b949cb9396 0x29ac4454c0184c6) (w 0x155c08385589807 0x301e3de85ba980b 0x30262b085150a61 0x3a54dc2191535)) (q (w 0x303606e8c0b81c6 0x279a607c3ed0869 0x2ad451c4c11832e 0x26a42794ab58482) (w 0x158428a8c049353 0x30562b085ce9827 0x305e06780d30cc5 0x306639683710f9a)))) (q (q (q (w 0x151a1d4c3a9075d 0xdcc25843af91ce 0x18f454d89dc8963 0x242a60dc3010c7e) (w 0x24b44b94c1d8876 0x273c31049739146 0x307e4518420939f 0xa32607c0e9181d)) (q (w 0x14442914c2181c6 0x47c093810c9847 0x49e1f388dc823f 0xc6a612c46d096e) (w 0x30a61688c278992 0x30ae2eb88d30c41 0x16fa616c0d50841 0x22a43de4a7b94f6))) (q (q (w 0x9cc618c5bf185f 0x30d628a85b69867 0x292261bc8ed0801 0x10441338261048a) (w 0x12f417a88bc9873 0x28fe25e8a3e9877 0x99261ec21b026d 0x29ec210498f931e)) (q (w 0x16fc0d2836494f7 0x310626b863e987f 0x30de2df8c370f7d 0x1042621c1f102dd) (w 0x12b43084c458a5e 0x31261768272988f 0x150a625c5e11269 0x192449a4b6b96d6)))))))) (q (q (q (q (q (q (q (w 0x10cc1dc8434989b 0x314621e8432989f 0x314e2068391081d 0x31425b4cb690819) (w 0x241c18a4c5189c6 0x150a62bc2cd18ab 0x8a418c4c598b0e 0x1e6c4f88a0098b7)) (q (w 0x317617a86208f37 0x173262fc5610b99 0x1242194c618c8e 0xe4c2c14c638862) (w 0x3941a8843698cb 0xfb421e8c6298cf 0x6541df859a98d3 0x10e2635c55b0aae))) (q (q (w 0x31ac21b4c6d81ca 0x156c023843f151e 0x15fc0b74a8f86aa 0xd944528c2c98df) (w 0x141a638c067114b 0xbd41394c73827a 0x2f8263bc23518eb 0x14a42e64c798b56)) (q (w 0x3b263dc8c317ea 0x2e7431e4c7d80c6 0x1bb44a64b9d8c72 0x5f44864c7f8f3a) (w 0x30ce2d08c32921b 0x183a1a8c3510871 0x116c2064c818b5a 0x16b4631445b88c6)))) (q (q (q (w 0x32163e385be9907 0x1612643c3f10819 0x145429a4c8983ee 0x129409e85049917) (w 0x323e06a8c76991b 0x318a648c1f50b09 0x124c3c14c9387e6 0x325e2b285d2992b)) (q (w 0x2b8a64cc2cd0bf5 0x23843124ae38dda 0x327615f87b69937 0x27da64fc35b0861) (w 0xfcc21949f787e6 0x70e0c881c29943 0x163a651c3090521 0x190c2e84ca5840a))) (q (q (w 0x32a6128872e994f 0x231a655c229035d 0xa32656c49f0c8a 0x1a9c0c44caf8322) (w 0x32ce0f7816e9963 0x265265ac29304c1 0xc5265bc29302c6 0x230413a4cb9859a)) (q (w 0x2b561818ad49977 0x10dc2198355175d 0x32f6108859a975f 0xd9253dc3e114f5) (w 0x68655783430342 0x32fe1c3844d06e1 0x5ba660c4410b99 0x8140c24cc38056))))) (q (q (q (q (w 0x1d82662c5430a8e 0x175c5d84cc78a2a 0x269c5c44cc988f2 0x11e450f4b8983ae) (w 0x332e1f88664943f 0x9ca666c3011499 0x228c45480d51182 0x7d415781d6999f)) (q (w 0x20aa668c60f0c16 0x334e4c089a71392 0x31440384ad1099 0xfcc5ed4cd5817a) (w 0x335e2bf853697b7 0x27741bc816b066a 0x158c663416b8bce 0x33660f185fa998f))) (q (q (w 0x336e10d83c10b31 0x246416a8cd904a9 0xec2104cd9915a 0x1ef437688a304ea) (w 0x24ea66ec0d90f92 0x149266fc2f5097a 0xf843a94ce1864a 0x2abc47384228ea7)) (q (w 0xb4c4c54ce38686 0xb4c3db4ce58902 0x33a6182828e99cf 0x29b2542ca850821) (w 0x23d420f4a6d8326 0x33ae2da826291eb 0x33b62e08c2f04e9 0x108a677c16d0671)))) (q (q (q (w 0x5a451d4cf181aa 0x33d60ce829c99e7 0x2dea67bc38506c1 0x1b543784b7b9152) (w 0xbd4373862099f3 0x33f62d6843899f7 0x10fc5f94cff8c82 0x340e32385ce9a03)) (q (w 0x34162eb84bd0c3d 0x1564683c3bb06b1 0x174a685c7611a13 0x7dc2c14d0d852e) (w 0xd0c4f14d0f8732 0x16b420849e3897a 0x1b0e36182549a23 0x1cba689c4bd09e5))) (q (q (w 0xdfc2474d158bba 0xe7c2cf89969a2f 0x91c51a4d198c02 0x30c661889a4946b) (w 0x1f0e1f6843b0f85 0x2ad2644c3991911 0xa4c3ee4ab5852a 0x31461f68c509a37)) (q (w 0x2d0a3d6c5e10f59 0x17845854b438906 0x5ae2d5816a9617 0x1be037800900e1) (w 0x1c61ee837307b5 0x2c2a1edc3f1172d 0xdfc59b43dd8c86 0x28861bf8a209617)))))) (q (q (q (q (q (w 0xdc244cc4831131 0x2c3259bc46b08ee 0x16b46224b0d8176 0x12b4307861316ae) (w 0x2c142084b9785c6 0x24445ab86130b5a 0x44a582c4ad05c6 0x34763098d0f9a1e)) (q (w 0xa8c0538adf0dc1 0x9d40d4825503fa 0x1bb435b866f134a 0x95268fc17d046a) (w 0x19bc68f81a903ba 0x4c0be82350d6e 0x1e441ae85249a3f 0x5f42a381ab1a3e))) (q (q (w 0x14c0d54d1f8a22 0x19144ba4d2182fe 0x349614b85ce9a47 0x349e55e813d0225) (w 0x34a62f1849b1221 0x26843c681a10a49 0x27f43a3874d125a 0x184a695c51107c2)) (q (w 0x228c65d4d2d8726 0x33c2104cbb9152 0x141a697c34307d2 0xa941384d31888a) (w 0x268c2a24d338546 0x34d60ff81fd1347 0x14b6015852d0675 0x144469bc3430a85)))) (q (q (q (w 0x34ee2f085b69a73 0x25e269ec0cf083d 0x225c20e80cf0692 0x1b4c3b584c69a7f) (w 0x350e1a184209a83 0x35165578ba104e9 0x351e06b823d04e9 0x23b42418a0b0801)) (q (w 0x745b64d49915a 0x22b447684010bee 0x352e1d0836696db 0x15726a6c1db02b1) (w 0x189c2db4d4f8b26 0x354e1e787f29aa3 0x157a6aac5930c81 0x190c4ba4a119422))) (q (q (w 0x356625386109aaf 0x1bc26adc4d30871 0x90465a46f188a6 0x357616885f6996b) (w 0xc4a4d9c30b1365 0x241e17a8235120e 0x357e2ee84c10c3d 0x18826b0c13f0261)) (q (w 0x130c3be4c339866 0x28a43e34d638982 0xf4c1bc4a298b7e 0x2cea6b3c3d51acb) (w 0x15f43054d698c8a 0x16c42084d6b8f06 0x13d41bf84f29adb 0x35c62b38d0c9adf))))) (q (q (q (q (w 0x61a6b9c58910ed 0x1d926bac65f0d52 0x35e668b8d778daa 0x35ee32f86a90309) (w 0x265c1d38345140d 0x22d41464a079116 0x6442b185589afb 0x2dfc3f24d7f8a2a)) (q (w 0x55c32f869e96ff 0x1af435381849b03 0x2fc621f8bf09b07 0xc5418d82ef16dd) (w 0x9d42d285449b0b 0x1f243de86ed125a 0x44408c81129b0f 0xe461c88d2c8233))) (q (q (w 0x34b60e28023037d 0x44a6c4c5af0c15 0x15726c5c1f703ea 0x1d7c2454d8d942e) (w 0xd6c21b4d8f8da2 0x6c6c04d91975e 0xcfc20e4d8184aa 0x7541734d938986)) (q (w 0x73c37c4d9583a2 0x1be61498a12839f 0x365e25d84b70e59 0x19026ccc1ff0b19) (w 0xc7c4bc4d9b8602 0x8d406a82729b3b 0x368602083589b3f 0x6b2636c35518d9)))) (q (q (q (w 0x2692575c5c115d6 0x29bc2904da382fa 0x34ae1928d2a94df 0x290a6d2c33d0ab9) (w 0x157c521c291067a 0x14cc66185309b4f 0x36a606a8a7a9987 0x2e2e25e80d51715)) (q (w 0x36ae25e8c3b0845 0x26aa6d6c4a10a11 0x26ae3e487bd0dda 0x35457ccaf91859) (w 0x1ef445187c90dda 0x36c621f83589b5f 0xa226d9c2f30ef9 0x106c13b4db58482))) (q (q (w 0x36e6095810e9b6f 0x228c464889b1115 0x5f42bc894c9b77 0x1ef449687c90dda) (w 0x36f60a581ae8af3 0x29e2601c3431805 0x17ca53cc34b01b2 0x29826dfc5d908e2)) (q (w 0xf844fe4dc18612 0x39c49884389b87 0x371e03381ae9b8b 0x170c3de88a31a85) (w 0x372e6d785be9b93 0x1bb46db4dcd8686 0xbd43e485791356 0x6d40cd4db782fa))))))) (q (q (q (q (q (q (w 0x24b4601403f807e 0x24fc6cf41b59146 0x300e2eb85f4927f 0x30ec46087670c49) (w 0x373e25e80d505ea 0x33146e8c65f0d51 0x23042a089769ba7 0x373c25e8c3b1b56)) (q (w 0x34da4bbc0d505ea 0x1d5c3cb888b0b46 0x375625e8d050fc2 0x19c445e88c10ecd) (w 0x375e17a80d50ecf 0x1d2e2f9874b13f9 0x2e626ecc14d04a9 0x254c0d74b9985ea))) (q (q (w 0x1141ad49538636 0x377600e8b029bb7 0x33c26efc0b517a5 0x11e43d04cf1897a) (w 0x14945ee85208f43 0x378611b825497bb 0x187a6f1c23b04e1 0x14126f2c4bf0b12)) (q (w 0x379e25084d50876 0xc945c3c471170d 0xf9c260841c9bd3 0x8940d74deb8686) (w 0x1ce41e84ded8292 0x106c06a8cc48e73 0x154a6f7c51116c6 0x154e1f8824901ba)))) (q (q (q (w 0xcb60a7832d0a49 0x37c60bf834b1559 0xf2c1b4838309ed 0xc845ae84f69be7) (w 0x1543654df58796 0x2d9a365c22b00ba 0x19c1b44df785e2 0x1af40bd86589bf3)) (q (w 0x176422685f29bf7 0x176c16385f49bfb 0x380614988909bff 0xd82701c04906b1) (w 0xbd43db4e058642 0x382623b84f69c0f 0x194e01a80330ca5 0x1ae43524e0b81aa))) (q (q (w 0x383e17683149c1b 0x296a706ce0d030d 0xbc43604e1181ce 0xf846a44e1385ee) (w 0x38560ba82769a93 0x151270bc1db04a9 0x11b45af4e198b3a 0x11f41e584f696bf)) (q (w 0x137e23e84de9c37 0x3876189819f1349 0x151253cc18314f1 0x100270fc2010412) (w 0xec0d64e2186ba 0x1cf41678e129c47 0x35a626d8d689c4b 0x1b02713c6451591))))) (q (q (q (q (w 0x197c10082a303c2 0x24ac39e81ad035e 0x1082714c0eb01a6 0x38ae60b86630696) (w 0xd2c0d6803114f5 0x17043e486b702fe 0xaa415283129c5b 0x32fc29042a9847e)) (q (w 0x1154396832b0802 0x38a444b8421074a 0x23b43e486b707c2 0x1ef445187bf113a) (w 0x1ed405b80c30b82 0x38ac32f86590552 0x228c3e4870507c2 0x2dc06185c10f7a))) (q (q (w 0x21f2154c5111c5a 0x218c402887b1896 0xcac5ae84009897 0x2ab41d3858e96bb) (w 0x2ce45a0819f1546 0x2cbe59787a50f62 0x38b61b884c10cf5 0x67c55185890d82)) (q (w 0x1e945978b391682 0x8841128e2b0cbe 0x232449688a31be2 0x2d7405b80c30f7a) (w 0x1efc476889d0a22 0x2a8a597c3e10b82 0x1cb469f819f0756 0x2d141ff84710a4a)))) (q (q (q (w 0x88411283e10d82 0x30c32c865f0a22 0x2cbc49688a3016e 0xf842888df116ba) (w 0x1efc456889d11da 0x2cbe2e087bd125a 0x2eca228c4510f69 0x130c20e8b39874e)) (q (w 0x1b543b2848c9a7f 0x2cbc12782a8891b 0x10840298e228553 0xc423b2cc170cc6) (w 0x6240e6820105ae 0x225c0758ded035a 0x1bcc3528471089a 0xcfc32c865706e2))) (q (q (w 0x27f45858a01068a 0xf843b28b11064a 0x1f2435b8705049e 0x1ef445187bf11da) (w 0x2fc2e087c713e2 0x25120e6c0b70186 0xf4216bc4710bb2 0xd1419f86630e7e)) (q (w 0x2c441928b0b1402 0x17043e389f10f7e 0x73411480b70186 0x2c2c2268b54839b) (w 0xf8458889fd068a 0x1f1c4f887bf11da 0x732379c3a50186 0x14c07641cd8552)))))) (q (q (q (q (q (w 0xe7c235872c8553 0x13d420e8d6f09e6 0x2c2c5e2446b87c2 0x11ac25d8d97166e) (w 0x228c0698c170cb2 0x1a543df89eb08d7 0x1f1c47787bd0f92 0x2dc06181cd0b82)) (q (w 0xb8c2538a0c839b 0x1d966f483708e7f 0x23b41f0841d067e 0x28363de88a30f7e) (w 0x283420d8d4b0ec9 0x4f439f881f1686 0x14642dc80eb182e 0x1f1c4f887bf11da))) (q (q (w 0x30c05f87f70b82 0x4f439f4a0d839a 0x198c3b2473f8b72 0x2cbe2b885f48ecb) (w 0x207c5a183450ec9 0x225c21083a50e7e 0x14641f08815141a 0x1ef445187bf11da)) (q (w 0x1fdc05b80c30b82 0x10020e6c1cd017e 0x198c59b83710656 0x108401a84bb096e) (w 0x73423580ed112e 0x1a541f080c3016e 0x228c3df88ed0f92 0x17043e388ef0f7a)))) (q (q (q (w 0x1bcc5858764839b 0x27c43df88ed1622 0x2dc06183a50f8e 0x30b43e48695144a) (w 0x228c06a889707c2 0x207a235c5c10f7a 0xdc440a8b430e7e 0x198c4fe844d166e)) (q (w 0xf8461683a50a32 0x2dc06180d5112e 0x1ef445180bf0fee 0x11ac2e087bf11da) (w 0x7346168345039a 0xf842e087bd1146 0x6bc0fd8188839b 0xec0d5446b8356))) (q (q (w 0x1bce06980530842 0x6222edc5db0be9 0x35340ac81ad0392 0xbf4188418988d6) (w 0x5640e581c903c2 0xd0c0c441c99a9a 0x195c32f86a50d3e 0x73412780c301d6)) (q (w 0x33c06a87c90d6e 0xf8420e8a8101a6 0xbf62e087bd1146 0x305c4fc83a106e1) (w 0x14fc3da43118836 0xd9239fc2a516ce 0x17043e389f107fe 0xc523b2c41b01d6))))) (q (q (q (q (w 0x6ac17885df0e7e 0x131c7148d4d16de 0x1d963b282fc8e7f 0x7240d7822907a1) (w 0x365c1b784c113f2 0x1bdc32c841b0622 0x195c32f869f0e76 0x72612780d501a6)) (q (w 0x6243b588c90e7d 0x195c352865f0d3e 0x93c06a80d301d6 0xdac1b6837d178a) (w 0xf843b284010392 0x1adc38287bd039a 0x27c43df88ed0f92 0x30c17e85c10f8e))) (q (q (w 0x1f245b080eb016e 0x35340d641898b82 0x150413b41c98356 0xd1433141cd9866) (w 0x62440d42fd86e2 0x2dbc712892a8313 0x8fe32f823e8623 0xdc21b7c13d1a61)) (q (w 0x130426185d71a92 0x1cfe6ae85768def 0x2cba0c4c1891359 0xc2c526476585a2) (w 0x67c55147f78b26 0x176e16285da833f 0x2836193833f12f1 0x1ed2588ccb10d79)))) (q (q (q (w 0x65c2ad4b2f854e 0x11cc242897896c3 0x4c34240c7818e 0x1fec322893488e7) (w 0x6ba342c5e1106e 0x5144594cb183be 0x132459c14d046a 0x35a443a4d31810e)) (q (w 0x1cb26a5c83910c2 0x200a6a6c48308e2 0x37826aec861094e 0xc045644de1858e) (w 0x1784305883d0afa 0x389632288649c47 0x283618f83451419 0x1522659c0271965))) (q (q (w 0x164c6914e2982fa 0x35e06b8aec9c5f 0xc52576c3a106c1 0x8ec59740ff81fe) (w 0x38c6071828e965f 0x622719c2f30d81 0x23b44fe4e35833a 0x38de1f085bb0f7e)) (q (w 0x370a71cca9b1b35 0x18e26e1c7bf11da 0x3144184e3b8b56 0x2bb61d28aec9c7b) (w 0x2cba46ac8d51a85 0xc2c0eb4e3f8a7e 0x196406c87109c83 0x390e17980d71256)))))))))) (q (w 0x390c5a28c290d81 0x2b7e56f8cc49c87 0x2102722c0730059 0x108264cc8231932) (w 0x305c0768663006a 0x723c3e1016e 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1026920227353051177),(3,180326417072145),(31,1035925232752582793),(45,1333121018260430853),(55,11275468937),(56,15034097808),(65,4422080338314117699579800034803847),(74,113260906021007),(85,1270064574820999191),(99,3431477246561202880518),(107,1396163717401862163),(119,5132014196879643620484230245752977),(127,175928102076445),(131,1121523314164293729),(140,1004423675800428684),(143,1004423673720004748),(147,3579091739248268337174),(148,1585335794821480533),(153,8191210155471317213334),(179,828761848849604741),(181,9408970007006248550533),(184,1878069772278399068),(196,92367097618517),(207,108202919603131817482592293),(208,886464203846024866999950450725),(209,1261034836450402326),(210,3088713),(211,11843025890646184722440),(216,32988570238984),(217,9187550532977523703934),(218,1860043277261791270),(219,136903762042976),(225,70126220762173494038659208),(227,66525822746632),(228,732948758531360015135107252228),(230,7748648029807154386458399899836438),(231,4648863265240792809516),(257,1396146124410445839),(259,9335178522163913654413),(261,128452426897000134244352014),(275,175925887344657),(287,17531416866987303042596868),(299,27649032200),(301,141304358969468),(316,215426352397781691466688806934),(322,9371909852130196578344),(340,153934379532295),(342,126941712344346214680379418),(344,1135011022027194523),(348,124258908332187),(349,192970331111500),(357,423386198426591254),(363,563016479982395452),(372,175925887311889),(382,27204041026120539034501124),(384,140200551833772),(392,14905541235234339889181),(395,210560637960240),(406,13134536697925339521029),(424,8191322758109539254407),(439,633900261816965561004399952029),(440,224306412503116),(452,126034501605920164077404172),(454,2793753),(456,1153060606586691772),(468,68629144009654251201440942259461283910),(470,224854020571180),(471,1544791303614152742),(493,125358822826131),(494,1148557009912176828),(498,3136320334185749331972),(501,14351972260597132320786),(509,18791718953),(513,2941225),(514,1031445275444158597),(530,213856219611140),(533,3579091736498750930966),(535,138004615635100),(552,15237452008780970213426),(557,120411020501147),(558,22078996488),(560,9371954918370892693659),(565,732949363068065805943653335046),(569,162730472685573),(582,37480242601799905253621788),(600,8265136760400524206236),(612,1711436584051941421),(623,1585335794821341201),(629,1126024165952250003),(646,77379554463061318959366301),(649,222108194734179),(653,1022576255403432186992226877477),(654,200664764760108),(662,128106796458149),(681,117110270566547),(700,13909417045359224873001),(704,1278037),(724,1927607717301207090),(749,208915598770235),(760,8523251546600273993878),(764,37783433323425291303231529),(768,14094897809210108289103),(788,1400642026651025416),(789,279256165802983460),(809,103374594950219899986845703),(810,175930249560093),(811,216055242866692),(812,218254266122244),(813,4649007398023202455628),(814,213858904293420),(815,222652312633348),(816,3318039),(817,224851335888900),(818,945855437886111891),(819,1400667318371532822),(820,141303955308668),(821,9298019301845659697308),(822,114854742080458294190620764),(823,3547445),(824,1720444885033271351),(825,3350799),(826,3547409),(827,3099287206958534279172),(828,3252501),(829,210015244501051),(830,1116996073828974629),(831,3350805),(832,14094897809208564785231),(833,3252503),(834,77078355872688551347273756),(835,2891897),(836,167681563672652),(839,3449113),(841,3514649),(842,3547417),(843,3186971),(844,3350811),(846,3252517),(848,3350821),(849,175930384293947),(851,3252519),(853,3350823),(856,572025878327296055),(857,3481897),(859,3547433),(860,216057927548972),(861,19042574141505591390339090),(862,217707194990636),(863,14499402080404399087634),(864,222105241501740),(865,544968543817842724),(866,126035017979635242799349786),(869,14811038588914363713847305),(871,3350833),(872,213861052039244),(873,216060075294796),(874,220458121805900),(876,2531609),(877,3449141),(880,2140029502323630850052),(881,1153058409375260853),(883,3137847),(886,3547447),(887,222657145061452),(888,14757823148216879308818),(889,103374078441400680801665031),(890,37478951172067865758367772),(891,126045569810015116986081365),(892,846777347407683748),(893,8523251547150365327510),(898,3547457),(899,1477234009393643528),(901,3252549),(902,3318085),(904,1396146124343336982),(906,1585335794821480477),(907,3285319),(908,138001058799780),(912,19931512840),(913,8302025743849005645984),(914,138001327235236),(916,15052948535398095282194),(917,224307217989731),(918,217709342736460),(919,1878068121400131634),(920,3219805),(921,3318097),(922,3318109),(923,3318111),(924,3542180230654153293840),(926,8120664112),(927,940944446718709457690255130700),(928,13134568224770857803817),(929,15385039458423552778281),(930,8412544059460740776073),(932,828761849185288349),(933,37783433354955438108090450),(935,1607835650211070020),(937,3800484190580992409622),(939,3449175),(941,139648446742613),(944,8560329705973257527465),(946,1711436586065633325),(947,38388006882169101574660118),(952,76169115861799012679336092),(953,140202833862860),(954,999917328869679127),(958,3320765255823988736044),(959,9445872513899875238061),(961,9445872513899271258316),(962,77380587575316034992365765),(964,9297978721614351212598),(965,3449189),(966,3481957),(969,1040455769877504071),(971,3449191),(972,3481959),(973,197367035363369),(976,55617265986644105547751509),(977,4021840617514677665836),(979,9445872501804441993429),(982,1148555906038276252),(985,9408668240540568223894),(986,1860053722890649650),(987,8120680508),(988,7220787912409933663545093641322532),(989,1035926876180766772),(992,3121529),(993,139103322169557),(997,1787976885586771972),(998,14648255077280829849604),(1000,8560320698774472663204),(1001,1144039658134085701),(1005,1711436586065690677),(1006,828762948898201733),(1012,279253416688271382),(1018,120960776314949),(1019,1153061709319823535),(1020,12080873557),(1047,175930249486384),(1093,1540287703718486098),(1094,141304358969440),(1095,436900847075639304),(1096,855785096552554646),(1097,846777897163497605),(1098,1720444885033271358),(1099,1540282755446382614),(1100,14021056788617746849869),(1101,1720444882952806462),(1102,3416421),(1103,423386198426435592),(1104,9408812373322977894598),(1105,3383639),(1106,3210102802482377187336),(1107,108210298300744259275636758),(1108,3383607),(1109,2547993),(1110,3416445),(1111,3121505),(1112,4612235513113774637133),(1113,51510160846302823079829717666335080452),(1114,1071984270166614182),(1115,8744707058774215925929),(1116,1153061708313116883),(1117,1860056471401062422),(1118,12655038443398636167190),(1119,15101321420),(1120,1540282755446104086),(1121,9445872506202152960213),(1122,1396149973036736534),(1123,1153061709319864540),(1124,3383679),(1125,38386863152508585411797014),(1126,118761685950660),(1127,1148557009912430812),(1128,1612349146651205702),(1129,3137657),(1130,1535784103621312534),(1131,3121473),(1132,175930249445405),(1133,1153061709319733436),(1134,3579091739247999860758),(1135,3137889),(1136,210562987049040),(1137,9408979012007419617453),(1138,1148557009912398040),(1139,2941271),(1140,1148519072331514006),(1141,1148519072331612310),(1142,3416405),(1143,3514721),(1144,436900847075967036),(1145,1044962122310688903),(1146,115465033918161135642271766),(1147,115465033918161135642271814),(1148,1153061709319864508),(1149,1148519072331636886),(1150,837769048171552933),(1151,1720444884831944759),(1152,3137857),(1153,1148557008301686972),(1154,1603340847750209572),(1155,4685743240939995267094),(1156,103366442524819),(1157,120960776331477),(1158,38387195238940657773371433),(1159,1391671665264181284),(1160,9445872513898734067869),(1161,9445872497403912134830),(1162,1139529467276443805),(1163,121510330744989),(1164,3416373),(1165,8781695141206178586793),(1166,1139511873076895901),(1167,7010591510958125162646),(1168,8117526766917590098084),(1169,1148557009912398008),(1170,1153058409375244457),(1171,120960574963781),(1172,1720444882952609847),(1173,8120680496),(1174,3383655),(1175,1720444883154198590),(1176,950360688727212182),(1177,139103053660317),(1178,9445872513899069612189),(1179,981903480318476494),(1180,1121523864994226360),(1181,115465033918152339079282710),(1182,1720444882952634419),(1183,391847256468676661),(1184,1860016886029533206),(1185,972894631594934429),(1186,563017031751532604),(1187,1121514519011147972),(1188,1157563659545469103),(1189,10920927384338228887560),(1190,1396185707164614694),(1191,571990141716283430),(1192,563017029805129788),(1193,270242368673054728),(1194,19931824176),(1195,138554371514540),(1196,628941247698974383220416757902),(1197,8560320698775009263749),(1198,101167217918125),(1199,201766424133708),(1200,4095636601008770613294),(1201,38387490409365485067534399),(1202,162730942472230),(1203,3137879),(1204,1724930340168548422),(1205,3449161),(1206,436900846270709768),(1207,436899746759098376),(1208,436900846270726152),(1209,15237506057473788264470),(1210,1153061709319880926),(1211,4686022490508124414007),(1212,3320765255821304053764),(1213,130306356584580),(1214,9298203974172413624516),(1215,76171071437359852419358856),(1216,139100905971886),(1217,3449129),(1218,76471347307691621756493958),(1219,1148538865957093533),(1220,100066027806774),(1221,4612235510914550038588),(1222,4612235510914415722556),(1223,8707894634870333677732),(1224,76170886956420413016080517),(1225,1387141674270367780),(1226,101167352160420),(1227,12618144956902162448454),(1228,139102919516317),(1229,99517816225964),(1230,175930383720496),(1231,9335097462319832735908),(1232,3481929),(1233,108210298332287599078989862),(1234,1396149973036736550),(1235,139100905914525),(1236,4686022487209388245054),(1237,13909417040410885677094),(1238,1474645),(1239,101167352160406),(1240,1126024165750956215),(1241,9408839390520346411162),(1242,3514711),(1243,7674638264415596716168),(1244,7010591510958058078358),(1245,226505905651804),(1246,188572754493532),(1247,3579091739247999860806),(1248,4686035998007800537158),(1249,1711437685778645084),(1250,1396185707164639270),(1251,1139534965237235890),(1252,1278005),(1253,4612172460519632535612),(1254,1540282755446382662),(1255,1616862093402554430),(1256,1121496924677324957),(1257,1153058408905744568),(1258,1153058409375523029),(1259,563017030878871612),(1260,1044962122512515238),(1261,115457101795687044351639596),(1262,140204578291884),(1263,62870636653085369849487502),(1264,26297162157928486757777430),(1265,38387195238940656766722086),(1266,990895282853224595),(1267,1121523316177813670),(1268,8117414164280642871441),(1269,18790817814),(1270,136903762026582),(1271,1265580222016356412),(1272,3514697),(1273,2695465),(1274,1396146124611698710),(1275,120411020517526),(1276,180325276237865),(1277,18791718920),(1278,1531279404817883218),(1279,136901614182452),(1280,180324605132841),(1281,201764276387884),(1282,136901614297140),(1283,56827072960676825969641413021031088132),(1284,1126024163603177619),(1285,14020088513049064480837),(1286,3320805793169309999122),(1287,436899746759098436),(1288,77077544414117043620905126),(1289,846777897297813668),(1290,1711436584052031539),(1291,1040433780048076967),(1292,67102393602628779622187150),(1293,136901480063140),(1294,25568968752),(1295,15385147560759206117436),(1296,14021128846212858519629),(1297,103915996954781),(1298,153935319212039),(1299,1860056471401062438),(1300,66525822763076),(1301,1376265),(1302,18791858198),(1303,279253416017051656),(1304,1121499673590669476),(1305,18858098736),(1306,9224227824150620070045),(1307,11275468809),(1308,1121500773102297238),(1309,9335097462319832473764),(1310,138550545711189),(1311,12987079838376353505309),(1312,828762948695810071),(1313,846811137941312940441556729943),(1314,1148555359906676919),(1315,136901815623861),(1316,108312969494662),(1317,2629913),(1318,1153061709319880894),(1319,8302007728900404797638),(1320,1013430327178879174),(1321,118761551708253),(1322,1139532216055480524),(1323,972895730301067411),(1324,139103053717710),(1325,1013431976379195542),(1326,968374535333134468),(1327,2810153),(1328,1153061709118447806),(1329,33249260460539738727956502),(1330,896317493198864519),(1331,139654017376430),(1332,38387490413869084560539692),(1333,1612345297018077222),(1334,8781695141208258961583),(1335,1265570875697807428),(1336,1153060609605869629),(1337,1121523316177961144),(1338,8523251547150365376687),(1339,572025880273715260),(1340,13209409044479287418887),(1341,544983389372465174),(1342,544992186069606422),(1343,1612398074918617126),(1344,544987237797502998),(1345,572025880273731646),(1346,107602515472476604881190948),(1347,990895284665188509),(1348,14362140743),(1349,1153061708313157822),(1350,124806919266468),(1351,75264192600716641195188359),(1352,8523224525002509566087),(1353,8191210148874247389329),(1354,1135011021691650204),(1355,1031425481885761669),(1356,1153061709118161007),(1357,1076461478293684399),(1358,77380661434328480975610037),(1359,828762948898250902),(1360,76473819184913246393303190),(1361,1612349146651205670),(1362,828762946816958503),(1363,9664077865),(1364,8191183131675536392342),(1365,9408668240540769550486),(1366,1612345298226036774),(1367,1612345298226176038),(1368,97318457376933),(1369,1711437685778513980),(1370,1121500773102297223),(1371,1720444885033402430),(1372,1153061707238981804),(1373,1135032458745126981),(1374,125355601207437),(1375,7221379674953011468425913254453316),(1376,130307430383781),(1377,1032498819066746063026261762116),(1378,1153058408234655928),(1379,31131979875570177766735876),(1380,1153061709319749822),(1381,9445872497403912192181),(1382,218256749289476),(1383,1130522268155822230),(1384,13208364209366676987945),(1385,3173083187703512612868),(1386,9408965480865357799581),(1387,1153061709117513823),(1388,136903963369685),(1389,118209446625427),(1390,118209647976595),(1391,886453927976544622506294968343),(1392,1842126184927125512),(1393,1400689310483333182),(1394,70126220951332925597876358),(1395,4686035998008270356542),(1396,572010485097603134),(1397,544961945942671368),(1398,180326282944580),(1399,170428463505427),(1400,544961945942654984),(1401,1531277205727518788),(1402,1585336894333083677),(1403,1585336894333083733),(1404,103374594950228149008785430),(1405,120960709206212),(1406,8523251546600273789063),(1407,1153060607593251003),(1408,1837529677708247086),(1409,3099287206958198734852),(1410,9445872501803636400285),(1411,13208332681418425950249),(1412,1148557009912430780),(1413,1878056575655616589),(1414,27179327494),(1415,1396183508611162150),(1416,30829748465705265861550086),(1417,11437229051169969717255),(1418,3137817),(1419,13023973324872827199510),(1420,1585335794821406800),(1421,68916889244808477129572509),(1422,1711436584052031547),(1423,118207634620548),(1424,118209782145156),(1425,1720444884831576111),(1426,1116996073828974756),(1427,10920657159013529616391),(1428,968378385771675814),(1429,4575283472122610548785),(1430,4575283472122811891761),(1431,15237452002731642806327),(1432,972895727079120967),(1433,14094708658021262041135),(1434,1603340847750127621),(1435,1837521980522930254),(1436,14093884498192559104071),(1437,1153061709319749815),(1438,38386715538020300621201452),(1439,1783486482179801134),(1440,544994935452770340),(1441,1878069770868924493),(1442,208915598639163),(1443,13209454080476299665487),(1444,8120352776),(1445,216195324652470280),(1446,1396220891536703526),(1447,1603340847884836932),(1448,1783478784793124940),(1449,1603336998922854436),(1450,37480131907818066909642756),(1451,9445872497403912167588),(1452,4575283473772683313201),(1453,37480722140567033904218156),(1454,107606942186589563183054925),(1455,309514329703929954547395837996),(1456,8560329705973257527431),(1457,1612345298225651719),(1458,14093884496543492988990),(1459,1720444884026376251),(1460,76170591758970140204089500),(1461,544996034964373574),(1462,69288544883574374349713679558920781830),(1463,222105241526313),(1464,9335169493521698947229),(1465,175930383663151),(1466,238052791263291),(1467,572024229194088508),(1468,279249567927812104),(1469,20871364656),(1470,1148548762098712766),(1471,25703202876),(1472,999917329072046230),(1473,55617340012278741486346248),(1474,945824576877196547209141010476),(1475,1531292598890307652),(1476,9335115471767049961629),(1477,572010484828921904),(1478,1477236207812411397),(1479,1720506457818873950),(1480,7674638251220450508936),(1481,999917878961037335),(1482,1026939476592181380),(1483,9445872502353392214173),(1484,4685936895723636596744),(1485,180333127974920),(1486,9445881521098660233422),(1487,4686035998008270356540),(1488,2941239),(1489,563017030140674077),(1490,1824027674583752780),(1491,1783495277937418316),(1492,1788082987385028612),(1493,9445881522747927675086),(1494,1148557009912316094),(1495,8523395679932774531204),(1496,4686022494356415168604),(1497,1720444885033402462),(1498,77380661434361466324443317),(1499,1148557009911996597),(1500,1040432681274720431),(1501,6493974569610130817159),(1502,15053002578593220976646),(1503,1585447395251576900),(1504,68727597301805),(1505,66526963810396),(1506,66526963794000),(1507,13209309965288424849455),(1508,1603350193599430733),(1509,130307430326404),(1510,1612345298226241615),(1511,99143944944950097314693188),(1512,1396172513025081391),(1513,6287802010311564371225781291073540),(1514,1612345298024800335),(1515,1765480330611507246),(1516,7010591510958326538409),(1517,1148538315999994054),(1518,881501563282706316697627066372),(1519,77380661420841873899577478),(1520,9408961004756541432034),(1521,131407076188294),(1522,1477236208819552264),(1523,1013431426489106636),(1524,123709890928846),(1525,981902380739747991),(1526,193520556818449),(1527,175930383761463),(1528,1139547610023649464),(1529,1148554809278398648),(1530,1139534415280120004),(1531,1540298698834763798),(1532,1603411766250586180),(1533,4612122919274464043068),(1534,3579091739247999885334),(1535,1049447026616762533),(1536,8412544059460740776068),(1537,1711437685778645052),(1538,9187550532977523703905),(1539,3375225),(1540,1121526065091354820),(1541,100615448576132),(1542,12282159236),(1543,7969961830873688367239),(1544,9187519006128649724039),(1545,1121527164602982497),(1546,1153058409308528824),(1547,224855966539780),(1548,103366625970308452287348740),(1549,77380661294714143680905388),(1550,123709823836373),(1551,1860034480363323414),(1552,828762948696850567),(1553,1603340847884836900),(1554,563003285842878486),(1555,14020966716625669029933),(1556,1711543788650594349),(1557,572025880273862718),(1558,1540278906820018231),(1559,3088695),(1560,544969643463712806),(1561,115457101791187840623108118),(1562,1126026915805282482),(1563,544986138151632964),(1564,66498779337639293068157062),(1565,12655038445049581330454),(1566,8818543570815791923350),(1567,66525151657992),(1568,9445881514501254799550),(1569,1067452079008948356),(1570,8744788136213570273445),(1571,9335178530960543547549),(1572,1396220891536703510),(1573,633894820027031418338370387996),(1574,9335178538108174377117),(1575,972895731106570390),(1576,9408960992110882447510),(1577,118761551708365),(1578,279256165937201174),(1579,4611965271844411818006),(1580,1612420065151172678),(1581,175926021529617),(1582,1720444884832075831),(1583,1153058409308528856),(1584,1148554809748234456),(1585,999917878962176135),(1586,130307430326444),(1587,999917878962151559),(1588,1121518367436087431),(1589,76775349875234927529214087),(1590,1040453574143393927),(1591,71637304344289428509073540),(1592,3210102802482377187369),(1593,9445746397716005191837),(1594,1396185707164614678),(1595,1396185707164639254),(1596,9408970018003512787175),(1597,633901773859715322775500161237),(1598,18790662161),(1599,1616862088905768998),(1600,1153060607593439420),(1601,1130525566757953671),(1602,3506297),(1603,120960776315027),(1604,16913375373),(1605,1044962122512498852),(1606,8302034751047790600349),(1607,1396185709312139317),(1608,138554371571901),(1609,999919528296767623),(1610,77380587633862830483792076),(1611,1121523315305283753),(1612,114857250842157016687542326),(1613,4685968444013859700798),(1614,12684566590),(1615,69521425955105635693084806),(1616,999919528296767638),(1617,1148518522240155798),(1618,1648386740299874343),(1619,1148557009912266936),(1620,15385134050509878370341),(1621,1333088032106094600),(1622,1148557009039925461),(1623,8523224525002509721750),(1624,10920963408737201324040),(1625,98967322140813),(1626,103366375415977),(1627,125906363785385),(1628,175930249560117),(1629,15237433991081509568534),(1630,139654017433777),(1631,1837528577726980174),(1632,1153058409375604949),(1633,71335183677961894102401192),(1634,886453927976544622506294968326),(1635,1040457421293019305),(1636,4686036005155297280085),(1637,959366236768223379),(1638,9445881522748464226476),(1639,1860038328989499447),(1640,9445872513898734149806),(1641,16980091054),(1642,16980353077),(1643,8449626711987856973988),(1644,15385147558008279416877),(1645,16040902799),(1646,13909236889828251287559),(1647,115465033918153988346667030),(1648,1603336999258464292),(1649,3800484194429417340950),(1650,563017030140936221),(1651,68727597416477),(1652,828762948495523990),(1653,116010826244260),(1654,544965794837348374),(1655,8449563661043385147557),(1656,12618144956902162350135),(1657,9335097462319832539309),(1658,136351858475049),(1659,1477240606530576454),(1660,27204004159657838140555282),(1661,1400689311288770615),(1662,1130525566690705558),(1663,77077802650529023699435670),(1664,1148554809278390456),(1665,1148554809748234424),(1666,14093884498193632993367),(1667,131406002446470),(1668,70126220951341722831732870),(1669,574474002033391384641664237702),(1670,1121523865061089449),(1671,8744783632612264771741),(1672,138003474981060),(1673,1585336894333091927),(1674,15385156568508619440178),(1675,105181121517887267174752284),(1676,945892588104301574292467490895),(1677,100617462030469),(1678,77380587534779238151618717),(1679,886454532439467932373360123940),(1680,1333122117302255623),(1681,1148557009174143198),(1682,1153058409375260841),(1683,68917073743762315646640285),(1684,1153060607526084765),(1685,3800484193329906098217),(1686,8560118009301034123397),(1687,188023401275411),(1688,7305658333200229924999),(1689,1396149423549374502),(1690,108210298300736012535848998),(1691,1612349146651181143),(1692,1612349146651205719),(1693,1148557008368713906),(1694,1540282755446358035),(1695,115465033918169381509677135),(1696,4649011904371877331020),(1697,1540287703248683030),(1698,31133566489222998084861974),(1699,1396163716931960851),(1700,15385147574503235821645),(1701,9335079391288017813558),(1702,1783494178157273166),(1703,9408884439712303276198),(1704,9482775003198496850098),(1705,9664471121),(1706,9408965504507206680751),(1707,1148557009912447198),(1708,9335178530961348853917),(1709,9408852905719624155286),(1710,9335079443514820132892),(1711,1720444884026613847),(1712,8302034716959037333646),(1713,38386900045993434027507756),(1714,1013429776953213073),(1715,123709689569425),(1716,140204712927415),(1717,9445872513898734256301),(1718,124809335447748),(1719,193520556818509),(1720,1121522215793647785),(1721,126452360929359),(1722,30829305680793252013326340),(1723,191870819483724),(1724,307037240588872628475169177628),(1725,16322195845417701916852228),(1726,71939646596753318401589398),(1727,1071983720276615337),(1728,6247229764068414440926157362839558),(1729,17531416839961858464342022),(1730,1819630175345106985),(1731,13909340484164552802326),(1732,1153060608667254963),(1733,1067474069577007261),(1734,71939646596761015184359593),(1735,29017651170518961356374044),(1736,67103352950438941372235908),(1737,1540300897388216399),(1738,103915929854108),(1739,1783478785128718412),(1740,1648378493358686257),(1741,9408965508355497320620),(1742,27203967239140392348729348),(1743,1396163717401862197),(1744,117661570228361),(1745,11437445230550093045801),(1746,1071984270166507591),(1747,56829324605287432133439569433671221335),(1748,544983389372465207),(1749,4685909891719534927894),(1750,77379554490085665703985309),(1751,1697904892972613687),(1752,9187491977934352736390),(1753,27203708975712865310138412),(1754,855785096552554662),(1755,13909417045360365723689),(1756,8228238753808459759773),(1757,15237582618667923464254),(1758,10920711208807335788549),(1759,1711436585126027349),(1760,1153061709118447799),(1761,1697912591030607957),(1762,8191322751510926254246),(1763,162730942472228),(1764,544992185599803414),(1765,544983388365766711),(1766,544992185599639607),(1767,572017632325853239),(1768,162179173105668),(1769,7261357683376656168054850616082436),(1770,4686036005155699957847),(1771,572025878461734967),(1772,11363649245956354228265),(1773,126457663250575),(1774,3099363781346674753542),(1775,6287802010311564384738779330871300),(1776,1387177408666705956),(1777,1396149973305188390),(1778,14093884496543895789647),(1779,8302003224201131196573),(1780,1531292599561445461),(1781,1540300898462031959),(1782,1333121018059104264),(1783,886453927976558147051287019543),(1784,13208332683068834127879),(1785,1585447395251560456),(1786,13135667103081949831245),(1787,210015244632123),(1788,180325276221481),(1789,143617668984422448746939432964),(1790,1711436585126060123),(1791,1711436585125765173),(1792,855784546662424726),(1793,117661570228375),(1794,1477236208484065350),(1795,69827109027895),(1796,1585320400853270605),(1797,12618969110134265028615),(1798,30829748429675369062522886),(1799,21476401212),(1800,1013431976379195575),(1801,222109872152620),(1802,1396207697866973206),(1803,11363464594523140005933),(1804,1612356293946564646),(1805,193522435891277),(1806,792375319181330021054232731685),(1807,1612345298024652847),(1808,12544200348022960873481),(1809,77380661434350473758605366),(1810,141304359002208),(1811,1148557008301703358),(1812,13208364209364596613161),(1813,123625283092460846325055492),(1814,123324527485169476584439867),(1815,9408979015306290380975),(1816,855785096552431751),(1817,1819488887966720044),(1818,66526292647977),(1819,544991086423760981),(1820,631424986090452986197710332076),(1821,1153061708313157854),(1822,139650057355349),(1823,1022572023941617020918951239719),(1824,140200551858348),(1825,549962275591635408116146872649321483264004),(1826,7231862353554427674757),(1827,15090977037304440987652)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753263,get4 s2753263 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753263 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x622724c5a104a9 0xdf41b84e4b8526 0x1f2434a8bc51c8e 0x100400e87bd1146) (w 0xf842dd87bf11da 0x3882726c4bb096e 0x38861f0842111da 0x131c3b687371c85)) (q (w 0xdb41b5801d115a 0x390e1f088ed0802 0xe8421080eb06cd 0x1ef44518d41074a) (w 0xf842dd87c713e2 0x58c4c74e4f9c9a 0x15b415f8dc31072 0x22b47278dfd05ae))) (q (q (w 0x1efc4768401063a 0x263e0c483e10b76 0x370e06a8e2101d9 0x228c3e48695131e) (w 0xc7c2dd87bf0f7a 0x16ec3df88ed0802 0x158c645498f87c2 0x58c1a1887b1917)) (q (w 0x100418e8e3710e6 0x207c61687bf11da 0x228c4c788411c6a 0x263e1f085bb0f7a) (w 0x14e42a185631075 0x350441c83a50756 0x167412a81430a3e 0x15b42fb82d70b42)))) (q (q (q (w 0x20444118c99059a 0x1f243378e4d1c6a 0xc743de892d115a 0x16ec3df88ed0802) (w 0x1a546e183e1131e 0x1efc3de88a30f92 0x390c64c42d78b76 0x1c1472682d7070a)) (q (w 0x100445687c90dda 0x263c2dd87bf11da 0x76c18942d787c2 0x1b0264cc2551b02) (w 0x28f26e1c2c10592 0x21ba16bc98f05ae 0x62465b8e4f0656 0x16ec3df88ed0802))) (q (q (w 0x19b2195c2d707c2 0x904725832b08aa 0x16ec3df88ad05ae 0x19b606288268657) (w 0x224a195c32b1359 0x3740c5800f1446 0xc24475828901c6 0x32dc439498f8482)) (q (w 0xcac40f82d71c6e 0xb5e1958a3d1c6a 0x1efc4768a0d0801 0x1cba195c3e10b82) (w 0x99432f85130466 0x58c17183450686 0x201251ec8611002 0x200c0b183431916))))) (q (q (q (q (w 0x115451e8645126a 0xcac1f08c2d0bc2 0x393416b8685185a 0x2fc00e87bd1146) (w 0x23b4200831d016e 0xcae1f085c10f7e 0xbcc3548d43030d 0x337413982750cbe)) (q (w 0x58c17182650466 0x210c43a880d01aa 0x1ef445187c90dda 0x7405f80b70656) (w 0x17043df88ed0802 0xb5c71a83e11c6e 0x191460d432b8312 0x24744ae8801101a))) (q (q (w 0x9047258e4d017e 0xcae16b84b50656 0x1a1606c83450841 0x38e249ac5110a49) (w 0x4f42844a3d8bc2 0x306e3058783071e 0xfe4253864506dd 0x1fe425a85b9082a)) (q (w 0xcac71e8e4d0cda 0x1ec2c142d785ae 0xcae089861100f2 0x18fa1b7c30b1aa9) (w 0x269c46d466d8b0e 0x35560618e4699bb 0x1ef445187c90d2a 0xb5c25d8b370b76)))) (q (q (q (w 0x257451e89809c43 0x196251ec241196a 0x30c05b8e378d0a 0x131c3de876d1146) (w 0xf846d483a50b82 0x388441e82d7089a 0x38f616287b69c73 0x218a721c1631915)) (q (w 0x32c0ba819114c6 0x23ac1d283ab0512 0x120c531cd410612 0x90416b844d07c2) (w 0x38d440a8e391c96 0x12145314e479c42 0x391c434891d1002 0x90416b844d07c2))) (q (q (w 0x38d440a8e391c96 0xe9453d44859c42 0x113447580cb1a82 0x90472582d70906) (w 0x29ee1808bd894c7 0x298e71c8e2114c5 0x202c3228a9d1205 0x388606588ea953b)) (q (w 0x392c4c780bf1539 0x11a42428a630312 0x26a16bce3905ae 0x44c09189a7045a) (w 0x3372242c073021a 0x144076498f8c8a 0xb5e16b882a80a3 0xb5a531c30719a1)))))) (q (q (q (q (q (w 0x3cc0eb42d7818a 0x269c089810f00f2 0x55e34d815681e7 0x75a37cc1630df1) (w 0x331254ec30505fe 0x58c1954cc58a22 0xb8c13082670b5e 0xb5e16b88828657)) (q (w 0x184266ec0d51501 0x7b43094e399b16 0x209c65b886083db 0x39362d78a609c8f) (w 0x2a0406588fb1079 0x6443dd48fb85ae 0x32c451841d11d2 0x208c2e08a810f7a))) (q (q (w 0x62416b83e111f6 0x208e725883c8f77 0x288a3ddc7bb1056 0x33743dd48fb8616) (w 0x54412a47bb85ae 0x3143dd4e4f8592 0x13cc6aa8b368f77 0x32bc1a1887c9aab)) (q (w 0x32c4188e4b0482 0x33744218e351042 0x1ef445183e1083a 0x1eec16b8a810b82) (w 0x90465742d7818a 0x269c54381d68f77 0x39461008186950f 0xdc26a3cd4701ae)))) (q (q (q (w 0x2bdc6b78c17073e 0x394e25e80c309ea 0x56c04085af040d 0x99c08982610656) (w 0x305c37b40819126 0xcae15e81d6840f 0x224e4c08a9d123d 0x9dc2a08205030d)) (q (w 0x2c0272ac2f51866 0x81401d81870d56 0x30cc13b85411caf 0x367272cc3e10842) (w 0xd0c4314d9d864e 0x392c3ee8c0d0f76 0x396e16b84bd0312 0x32d44ae8c0d1125))) (q (q (w 0x218a449c2411a36 0x10846f780cb0f76 0x21a437b8e5b0d56 0xf847258e471126) (w 0x24b445187bf1c6a 0x12f40c485bb0f7a 0x1a9472a489385ae 0x9dc061803b0cae)) (q (w 0xbd406a8da915de 0x1bb471a8893106e 0x16ec3de88c90f92 0x198a449c2d7097a) (w 0xd146d4c0b70186 0x1ef445184210dee 0xb5c2dd87bf07c2 0xb8c25380809c8f))))) (q (q (q (q (w 0x18c6b287ea8103 0xdec1bf80f506d2 0xdc42008505021e 0x283409e84a705c6) (w 0xf844c480b71b52 0x1f1c4f887bf11da 0xb5c26184c1096a 0x16e420a8445068a)) (q (w 0x228c210884107f2 0x1fae1f085bb0f7a 0x359643d891d1009 0x24744014e558f76) (w 0x76c39e4e5b90e6 0x1a6c5a9815503c2 0x36a4212840106e2 0x2fc1a28a0d1cb6))) (q (q (w 0x38d41f080b70186 0x16ec3df889d11da 0x392c65b84c30982 0x391c3f5818905ae) (w 0x1ef445183e10842 0x81a0aac8930b76 0xb5c2dd87bf0186 0xa9435f41e182aa)) (q (w 0x187430b87b5062a 0x37bc46885110d4a 0xf8405f8e5b1aca 0x24b43e487051c6a) (w 0x392c20d85bb0f7a 0x32dc3dd81e1019e 0x554065883d1c96 0x39620aac2d70312)))) (q (q (q (w 0x1ef446488a31c6a 0x1f2437682f50986 0x55406a82d70b76 0x7861bf836082ab) (w 0x11c41b880c3182d 0xf8420085d71a92 0x2a042dd87bf11da 0x4f4040420785ae)) (q (w 0x395441b87fb1082 0x31c10380cb1046 0x355401c8401014e 0x23b43e388ef0686) (w 0x2a043e486950f7e 0x228c1f08d93083a 0x20616b85bb0f7a 0x305c11f872b1a29))) (q (q (w 0x33c1938325141a 0x6243df83430102 0x107401c88c90cf6 0x16ec3de88a307c2) (w 0x337416b81551502 0x35fa040c82b02aa 0x202063ccc714ce 0x78c12a4081818a)) (q (w 0x18846cc831282ab 0x2a7409981d68313 0x81e59183128267 0xc1454e89a71c71) (w 0x8fe2d585b30522 0x156453383051879 0x32c65142a58ec2 0xc9e120877085af))))))) (q (q (q (q (q (q (w 0x25745118a9d17b1 0x3a30bc24104c2 0x2a7444846bf81ba 0x2aa4511826702b6) (w 0x2aba395c7dd181a 0x20aa3b8cd4311ce 0x1fae25a813d0e56 0x208e2b28d090ab5)) (q (w 0x224e2ad8a670ab1 0x3032506c0bf1011 0x283450d89af02c2 0x1fae04087eb0ff2) (w 0x185c540c0bf1001 0x1fae25e87eb104e 0x62c14483071105 0x209e12082611446))) (q (q (w 0x16625ecc5670ba5 0x16dc32083f706ee 0x14e4644802c987b 0x3376413882a8a73) (w 0x64428b8a091879 0xc046cd83271536 0x1d6c3d68a3d1556 0xfe41208cb712ba)) (q (w 0x33743fc84b5082a 0x4f439543278fd6 0x22445118db88e57 0x133c1bc84a5153e) (w 0x1f743958c0d09b2 0xb145b6472b827a 0x262c2c58779014e 0xf84664812911ba)))) (q (q (q (w 0x27041a584790bae 0x1f7460687bb10f2 0x2474442872b10ce 0x2045068081064e) (w 0x1f7655a86be8e57 0x286c0b085ed0cd6 0x14923f5c9af0482 0x3252504c8731576)) (q (w 0x145c2db8beb06ea 0x282432486e30aca 0x9041fc85d50b3a 0x188c17687dc9413) (w 0x32dc20a87eb1412 0x185c50d81610286 0x1d5444e89b50fc6 0x1f764d780cb112e))) (q (q (w 0x2acc24384791001 0x202c51f88688fd7 0x62c18282889413 0x1f743f58a091302) (w 0x228c45687770c2e 0xafc06588970eaa 0x9043958261135e 0x1072193c82b064e)) (q (w 0x26d447788971ca6 0x2b4007461787c2 0xa240c885170b6e 0x1eb45558301156a) (w 0x286c4ae81610eb6 0x90465b8827141a 0xc9e193882b0102 0x236a395c08110fd))))) (q (q (q (q (w 0x36840e247dd8c86 0x1d8410c8a668fd7 0x16cc1478565116a 0x15942e74827851a) (w 0x28260af8a3a91b7 0xc9c14b82931059 0x1a146d443278102 0x1b9437586f7136a)) (q (w 0x277456a46f787c2 0xebc6164a3d83ae 0x28fe1c78508875f 0x191426d87830c16) (w 0x13841bc4aab8bc2 0x12f461d88969577 0xf8446a89fc95ab 0x2db62be81d691ab))) (q (q (w 0x2fae2b2859317c1 0x14ca51eca231479 0x25ec2994c3d92ae 0x365a64ac53512f7) (w 0x160c5844cdd8cb2 0x1d3c2924b0987ba 0x375c37b82728e9f 0x1bde44082f501aa)) (q (w 0x8cc06a82f518a9 0x20f41338263057e 0x1bb46244d09864e 0x354616875d14c2) (w 0x16bc43b834307c2 0x220c32382630466 0x340c4414c49907a 0x31266248d158aca)))) (q (q (q (w 0x31226aac2ed14c1 0x312639583271a12 0x2352684c8e71a71 0x354432887708f2) (w 0x21bc6b2c83d1102 0x312422185d30aca 0x1cac193841507f2 0x35344518e369893)) (q (w 0x14943a784c30f0e 0xf8437b85a51bae 0x1bde06180b7064a 0x21da3a7cda906e1) (w 0x1bdc68a80d50ea6 0xc9c41e88810e56 0x1bde4378c490286 0xc9c2e985651ac9))) (q (q (w 0x105437b84430e56 0x21da37bc86f07f2 0x98a46dc64911b6 0x2274290856d1b12) (w 0x23543aa814308d2 0xd0c06a8c2d0ea6 0xf8432488db0a22 0x21923a9c3250e56)) (q (w 0x34e46d483a3166e 0x60c4d0879906c2 0x30b446a87710eb2 0x325c43b834301aa) (w 0xc9441e87530886 0xc9c1f0841507f2 0xc9e43786f70e56 0x14cc37bc1f512ad)))))) (q (q (q (q (q (w 0x159c54682670a6a 0x2494221864902c6 0xfe419385670ba6 0x2492193c72b082a) (w 0xbdc44a47538c86 0x99c12188fc8ee3 0x23f651188db84c2 0xde24abce0b01d9)) (q (w 0x20aa624c495094a 0xa6443f4327864e 0x3b2193c081064e 0x165c3204a339466) (w 0x35962f183789a2b 0x25f2193c3271055 0x129c6394d938672 0x36e62c883789b37))) (q (q (w 0x273255dc4e91575 0x130c19f867112ce 0x81e17b820692cf 0xdc24e6c5870ab9) (w 0x16441ac4def982e 0x4dc66d86409c6b 0x131c32c876c9c6f 0x1c143378c988edb)) (q (w 0x391e0c888229c73 0x32bc147862f1169 0x273c5514e4b8322 0x3426684888a9ca7) (w 0x392a532ca65001d 0xfdc61a4e558aca 0x147628e85769cb3 0x391a72dc3050521)))) (q (q (q (w 0x136c6394e4781c6 0x397607a810c98e7 0x273272fc4430ba1 0x15ec1bc49cd867a) (w 0x398e32f8e129cc3 0x1b82732c9a71a39 0x157a733c2ef05e6 0xbbc7194e6986b2)) (q (w 0x263e253898e9c67 0x2192735c57d11f1 0x1bb463b4e6d8c92 0x124c25183789cdf) (w 0x39ce4d3860e9ce3 0x347a73ac13b0135 0x52c4594d1f925a 0x1e1c35b8d1e8297))) (q (q (w 0x14440a685230f22 0x22ce1df8ac88f23 0x2b9268fc5e10c76 0x115c1bc4e779a0e) (w 0x26047358ab888af 0x1c9255ccac90616 0x86c4ac4725957a 0x11e023855a92b3)) (q (w 0x156a735c5930ab1 0x9f445a81d712b2 0x285c7354959848e 0x126c3074e6b83ae) (w 0x39e607183588937 0x308a51aca3503ad 0x240449e4e7b8f1a 0x253e17a894f062a))))) (q (q (q (q (w 0x29a24e6c1751399 0x39f6311861f05e2 0x2432181c3031c81 0x129c481490d8686) (w 0x39fe54e85f09c83 0x952740c5931999 0x243e15f856d121e 0x2cea741c5991499)) (q (w 0x2a7437d4e85896a 0x2a742d989589d0f 0xf2427a49599d0e 0x3a2e32f8dc29d13) (w 0x3a3635787550de5 0x2db255dcabb1675 0x2a7451a4b3b8bca 0x182a51ac6110afa))) (q (q (w 0x183a5b6c57b095e 0x39da22bc3dd08ae 0xe3c3c14e8f8012 0x183c59d86129d23) (w 0x5fc0d64b3b934e 0x347c741405780ae 0x3a4e15782e69d07 0x396a748ce910c15)) (q (w 0x7b451d4e5b8326 0x129c59d41ed8afa 0x3a5e2c98a6c9d2b 0x95274cc5911489) (w 0x256473f4e9b828a 0x2cee28a81ed1676 0x17c654e85f11711 0xfda5c4c5911171)))) (q (q (q (w 0xaf4057c0af08c6 0x39a215ec2471362 0x23e049808f0436 0x1eea01fc20d007d) (w 0x13a44d940938526 0x1eee09e8de688c7 0x39524d9c1df16b5 0x8540474b5b852e)) (q (w 0x34d60c08d34811f 0x2422002c0051a8d 0x245e54d4785c6 0x16d4208852f1872) (w 0x12b413085af0c22 0x274a61cc2e304ce 0x2e5c58249d38c92 0x28d64d38a34960b))) (q (q (w 0x3082242c13b0909 0xa5448e4b97832e 0x379e5db88829843 0x39561208bb91301) (w 0x39a65648e2f19a1 0x397a73fc4db1571 0x5a454e4e5f852a 0x39ee73d86dc9d3b)) (q (w 0xa42152c1910549 0xeec7014e9f8b5e 0x2a7454981329d43 0x2e865d085469527) (w 0x240c4718e811301 0x25064a0868a91c7 0x2782751c91d0b01 0xebe06a83af0b4a)))))))) (q (q (q (q (q (q (q (w 0x3a8a519c0611465 0x2b544414ea3852a 0x2194751883d01aa 0xb8c0774ad5935a) (w 0x19646f686bc81df 0x2b5656a887e9d47 0x25d2752cbb71079 0x190c5fe84b51b72)) (q (w 0x35422185cd0ad2 0x34a448883dd08d2 0x17841fc841505c6 0x2ff62c08ea50c86) (w 0x397a610cc211079 0x30844c44db98c86 0x5f443b4989935a 0x110c5178c5f1843))) (q (q (w 0xde468f806705da 0x34a420a83f901aa 0x160432185e116da 0x10545fe8db91312) (w 0x262656a89ad07f2 0x206a56ac6431571 0x34524c4c87f1312 0x2f825fec4e90616)) (q (w 0x345628a85610b22 0x2d5a4c4c98910c9 0x192425382e31a4e 0x36e611d86bc9a4f) (w 0x26b44c48d270b01 0x98414a883c9a4f 0x160462682e30b5e 0xde42ca81b29cbf)))) (q (q (q (w 0x15640ba8a2e8367 0xbd403383790b2a 0xeba0d9c0d50366 0x312e625817d0686) (w 0x1422314c62904ed 0x30843144ea587a6 0x6cc62582f500ce 0x13b41f085ed01aa)) (q (w 0x31342d58d2901f6 0x14ac74a881b0c92 0x2d5c30981430af6 0x160432484a705c6) (w 0x349c4d689891cbe 0x44c3928d588367 0x18a617184a71a1e 0x255a0d9c1b310fd))) (q (q (w 0x1c0445488a30d1e 0x2b8c5e847258dfa 0x6ca4abc2f50b16 0x236a0d9c0c5064e) (w 0x16541ac48db9302 0x2b8e11286f49313 0xa2a0d9c0810365 0xbb43124b578b66)) (q (w 0x15742d985870522 0x107c19e80cb0ab6 0x12f445188c9132e 0x260457f81d6932f) (w 0x30862d5860e95ff 0x3602625c219018d 0x26ca693c1cb0582 0x18044b14d818582))))) (q (q (q (q (w 0x1f946b7889b0c3e 0x107a4b1c59f0f02 0x384c18a4e5f81a6 0x3aa63248cc09d4f) (w 0x3aae43f884d10ca 0x16547438e790ab5 0x3a540f6819314da 0x16d45dc4e798a2a)) (q (w 0x303419b8411150e 0xf4c2824ead9d0e 0x3ac674288829d5f 0x1dfe2f0877f118d) (w 0x269a759c19303ad 0x1cc0894eb59772 0x48c6b3809c9d6f 0xecc051412381ea))) (q (q (w 0x14da75cc08d026e 0x209a75dc57b0662 0x209e0c8829716b6 0x12f420f83e712c5) (w 0x3afe10781d69d7b 0x1a2c34a88a31d79 0x1d8472d8a669d7b 0x183c61085af0ab2)) (q (w 0x6446854c218322 0x18440148d109a17 0x127c09e8d0f0226 0x14540b2895a9d83) (w 0x157445a8a429d87 0x226c30f82ed0b0e 0x228c25e89970b3e 0x129c3fe49979192)))) (q (q (q (w 0x5740e14a43893e 0x3740078281153a 0x312c6bf41c381c6 0x263c3bf8e809897) (w 0x48a4c7c49f0c8a 0x1b02091c073027a 0xcea740c2c3059e 0x136c7344ec58716)) (q (w 0xa42734c5e10c8a 0xa22763c301048e 0x161c176855f0b66 0x108c47a889b067a) (w 0x3b2645188c9083e 0x3542df8e6f0f91 0x161c6d28dae9cdf 0x3544648c330b7e))) (q (q (w 0x369606a88a91c2a 0x33c465d89cd11e9 0x12f406a88a31192 0x38562568e72939b) (w 0xe2c1d88d6707b1 0xde41da855e9ce7 0xb941c58e73142e 0x4f4739cd1d0a12)) (q (w 0x104428c84b5100e 0x16ac2d685e50bc6 0x201a765c49f017a 0x3b2c7488509027a) (w 0x146424f84b5017a 0x178c73984109d97 0x3a4416e85ab0b5a 0x4f424f85091a3a)))))) (q (q (q (q (q (w 0x31a766c8031ce7 0xa92767c7fb1b2a 0x14546638d0b0092 0x185441e82a58ac6) (w 0x15641dd83789a17 0x104450b83310ab6 0x14542d685e50bc6 0x4f47674ed18ac6)) (q (w 0x7b46858ed10c1e 0x185476685150ac6 0x2f420a8d0b893e 0x230a765cecb096a) (w 0x12b448a84130f0a 0x2cea3c2c415088e 0x303410d8c211432 0x3b0c6bf80c71896))) (q (q (w 0x200425687850ac6 0x105425a8ecb106e 0x369a063c0bd0c2a 0x16ac2d785d5171e) (w 0x35b41238da69187 0xdcc1c982e70b36 0x182c3c181f51b2a 0x230e30a88c30c1e)) (q (w 0xc1431185d519a1 0x228c46488c305da 0x20240c885bf0f7a 0xccc60648c38ff6) (w 0x16bc24f88bf0be2 0x16b43028411107a 0x20f250cc2e5093e 0x4342da812b0522)))) (q (q (q (w 0xe4c1cc8411023e 0x285c50c860b0f06 0x13ec68e82e505ba 0x4ae3d3849f1ce6) (w 0x127c05e85191186 0x2f4095880285bb 0x3b3c768860e8257 0x158c24f851503da)) (q (w 0xcf42c388f69187 0x22fa47bccc71afe 0x7b46858ed116da 0x230c2b1849f0a2a) (w 0x185405e82dd0256 0x23dc3c2412b882a 0x16fc3de88a31192 0x4ac41b88671002))) (q (q (w 0x3472063c0c7017a 0x2042095c49f027a 0x4ac15f87431d6a 0x2ee409e8e648257) (w 0x104418e812b1072 0x1efc60d85ad0b5e 0x2ee20f6c49f0b7e 0x14244d38e910b5e)) (q (w 0x7b441f813d1a3a 0x2ee474a41ed893e 0xf146fc82dd9022 0x104418e813d0a12) (w 0x22fe24f85ad0b5e 0x177c35e81f919a5 0x11ac12881450e5e 0x197c32c86a50a26))))) (q (q (q (q (w 0x27e403383450cae 0x14ec2da83df05ba 0xb7628c80b50182 0x14a46fc8e791021) (w 0x105416e8411063a 0xf1445f860b0c1e 0x127c25a813d0a12 0x1efc3e386b713e2)) (q (w 0x3ab216ec5bf0f92 0x20fc74a813d03a2 0x127c4e481ed05ba 0x3b2216ec29f096a) (w 0x269c74381930196 0x20e2289c2e51022 0xe54095811f0be2 0x35943028411063a))) (q (q (w 0x347417285ad0b5e 0x136424f87a709f6 0x14a6743883c8257 0x182c3c18399023e) (w 0x13ec68e82e50256 0x27240f6849f0f4e 0x4ae43f85bf0f7e 0xf7c20f80cb0a51)) (q (w 0x228c6fc831d0822 0xf143de87c713e2 0x127c09e85130a12 0x183c5b68d6b0f7a) (w 0x1f1c4f8849f117e 0xb96198837883db 0x10442d68b6d06f1 0x127c26c84cf05ca)))) (q (q (q (w 0x3ab20f6c5bf03da 0x3a540e8849f027a 0x272409581ed107e 0x31c432829f05ba) (w 0x1e12063c1b3109a 0x13b40c889970ac6 0x16fc3de8807107a 0x6444cb412b90fe)) (q (w 0x31c05e812a83db 0xb7627687848257 0x16b42da8bb91469 0xb7422384ad122a) (w 0x2f440384ed082a 0x31c095829f107a 0xbf2063c1b3109a 0x4ae1b483670642))) (q (q (w 0x1fc6ac833b1a21 0x2a1c7608d0f0226 0x3a16ec13d134e 0x2a4c07180dd090a) (w 0xbf602780630fe6 0x32c11f808f026d 0x74418282fd01da 0x6cc05e8a4305ba)) (q (w 0x6442df87c90d2a 0x185409e84b5054a 0x2cfa047c9c9082a 0x108c47a87cd074e) (w 0x8cc72786c0847f 0x32c0698e5b0cbe 0x21bc16e81f9047e 0x30429d867b11ee))))))) (q (q (q (q (q (q (w 0x6cc05e8a43016a 0x228c46487c90cde 0x272404785bf0f7a 0x31c30a864f107a) (w 0x1541a2889e811f 0x23e047887e847f 0x38c152c9890ab5 0x2ee455485b3116a)) (q (w 0x38c02642fd8326 0x1bc1a98091032e 0x1f403c82e5001e 0x178c08989e50822) (w 0x28d44d38a870b5a 0x104419b800e809b 0x2aa42da824901c6 0xb72026c04d1772))) (q (q (w 0x4f4026856b05fa 0xb945dc82dc809b 0x133c48a84130b6a 0x272402684f909b2) (w 0x6cc05e8a43082a 0x20f414f86150c9e 0x6cc426808f018e 0x24bc17b8a06809b)) (q (w 0xf1c60c83e71abe 0x1c24197406f897a 0x23e0658aa480fb 0xd92026c04d1055) (w 0x34c154409186fa 0x8fe069823e818f 0x337a154ce6f10fd 0xaa441542dd81aa)))) (q (q (q (w 0x7b4400404d809a 0x940e142a98ff6 0x208c2d98d6d0512 0xa5c0c88c0d01c6) (w 0x105441b8d25104e 0x20f217ec5651d52 0x7b62b282fd03da 0xbf62b288271a49)) (q (w 0x16cc02781c30511 0x64417e8e4701da 0x1342b28415052e 0x1a2c41e82fd0196) (w 0x26ea0f6c04d03da 0x200415483a7897a 0x3aa40f68469095a 0x21340268565017a))) (q (q (w 0x317c3d341ed8366 0x2194154c6490882 0x1a544b14485809a 0x12f420f83e713d6) (w 0x13ee29d881b1146 0x23bc6f9806f09e9 0x3a9a037c4bd13e2 0x1ad42358253028a)) (q (w 0x1a9432f806f0e06 0x14ec06080b50cae 0x3ac06988c91146 0x28b227dc4fb1036) (w 0x14a627d85138d16 0x16d44ac85cb1229 0x3cc0e88e5b1d0e 0xf3c40387f30276))))) (q (q (q (q (w 0x32c27984f508d2 0x105427d87770a52 0x12f427680bd0c2a 0x12140f6804d107a) (w 0x7b60d9884c809b 0x1b9c49d404d809a 0x12f417a8c771876 0x13406a848509f7)) (q (w 0x126c1bc404d83da 0x126e1788b6e890b 0x20aa294c31b062a 0x263c41e404d809a) (w 0x17c6441880710ca 0x17c2305c191053d 0x39a22f8c0bd009a 0x203440086e7893e))) (q (q (w 0x19c02a8d748f0b 0x367c13a82f301da 0x16ec3e486ed0d2a 0x35405a80c1110e) (w 0x355449f47cd846a 0x17847208645057e 0x35d23e6c53b0f9a 0x9d407682f300ce)) (q (w 0x228c411c6851b3e 0x1ef41ef86ed0d2a 0x111c2dd89150f92 0x10543c287cd10ce) (w 0x30405e804d0a76 0x17c411a80d5016a 0x19145218c728be3 0x214c3fe8847088a)))) (q (q (q (w 0x1340d984150be2 0x1fdc70a45f1817a 0x13444147858bc2 0x47c74c83788f9b) (w 0x104c60680290666 0x328c305828a904f 0x16d42f08309104e 0x1054223891507de)) (q (w 0x1f344e484ad09da 0x8d4411460b8be2 0x1bb434a88a301aa 0x16fc3e487bd107a) (w 0x24541ef80b50182 0x208e20a84ed088e 0x21fa413c59105c9 0x272429d860b1046))) (q (q (w 0x17c60d9884d0be2 0x182e2c884e91aad 0x1f3432187851391 0xf7424247858be2) (w 0x17843fb860b134e 0x1e1442987fd0c86 0x17c405e804d0366 0x12165868e32809b)) (q (w 0x2722f8c04d1055 0x1e1619d8029004a 0x13043e6c3e7083d 0x3ce09d80f28ffb) (w 0x35bc27a8af516a1 0x1e4e3c9841c9047 0x189245fcaa71035 0x2723c9c89b0f26)))))) (q (q (q (q (q (w 0xed41bc489b810e 0x36458948c38716 0x23de4828dd891eb 0x2c023fac7f50e85) (w 0x39ec6ec4905875a 0x8d40be8cec92b3 0x26262da828892c7 0x1d024c7c0d512c5)) (q (w 0xf2c7024997924e 0xf7c2d18a849377 0x4bc2308136940f 0x1702097c08b1d72) (w 0xfbc2db44619b0e 0x5d40658ce29433 0x3762516c2890516 0x1e4611a879114e2))) (q (q (w 0x8cc6c4890f0c1d 0x252a487c2911d3e 0x3512201caaf0806 0x290e421823501aa) (w 0x278e41c89e310e9 0x367c72782ef1bbd 0x1d7402e86ed0cde 0x35411a8423113e)) (q (w 0x11741b34a718686 0x9d42d18ba0950b 0xebe1d785a713c2 0x99c2d78ac10c19) (w 0x2a1e0be8aae93c3 0x2a960a783290a49 0x2d40608e0b0cbd 0x14446ba82749553)))) (q (q (q (w 0x104418e85210b4a 0x3b405d80b31c16 0x1f2434a86ed01aa 0x1ef445187bf113a) (w 0x2aa43604b018b82 0x393c07682f305de 0x1bb411a80d51b3e 0x228c3e4866f0d2a)) (q (w 0xeba554c5c10f7a 0x2c4e0be83af81aa 0xebe0be8343075d 0x16540ca83530abd) (w 0x12d471788769677 0x228c616841f1512 0x170458087bd07be 0x127c20a886f100e))) (q (q (w 0x7e406a8cad0ada 0x166431f4b019302 0x371a59fcd951d26 0x127c63d4b51954e) (w 0xcf457c4b8f8882 0x1a2c2ae88a91146 0x35451780ed02ea 0x2dbc379865e8abb)) (q (w 0x169c11b8239003a 0x2e860a68dd90e86 0x169c60dce4f1b05 0xa7c1474c2196c6) (w 0x31ee7408d849897 0x11fe1e5847f09ed 0xbcc66fc2210631 0x1bbc1884c7b98f6))))) (q (q (q (q (w 0x222c4ed431195ea 0x305a671c3e70bba 0xdc403380ed0176 0x17e02f8dec99db) (w 0x23da032c0651955 0x183c46382bf0ada 0x308a47bc5e1029a 0x9445a0419f833e)) (q (w 0x337a128c73d1366 0xd0c50049b385ee 0x20dc60682909957 0x18fa66fc2ed05ea) (w 0x22744cb4d0b8b2e 0x198c05c8806932f 0xdf42d183710de6 0x5343a08523166a))) (q (q (w 0x2e625b84bb113a 0x1d064378ba11055 0x19bc35b87bf1036 0x1c1418d87bd1146) (w 0x2d5259ac5c30f92 0x37c461183a3029e 0x15b43fb8877033e 0x201c4c088c708de)) (q (w 0x35bc40d886f1106 0x22742f684f309ea 0x23bc3de892d0f7e 0x1f24382831b0f8e) (w 0xafc59a8b050b86 0x161c0cf88769743 0x231c31f87f70ada 0x206c43788831302)))) (q (q (q (w 0xbb459a8ba1096a 0x1f24382831b062a 0x1ef449687bf113a 0x220a0cfc2bf0b86) (w 0x23de437882b11ee 0x220c1bc8d0b1301 0xbb425a881b0e82 0x1efc18d831509e6)) (q (w 0x1f2433786b70e0a 0x23bc15f87bd1146 0x125c25485c30f8e 0x201a0cfc19f08d2) (w 0x1d041888b35960a 0x13d46b78d191036 0x1adc38287bf0636 0x1f1c47787c90cde))) (q (q (w 0x232425e867b1146 0xafc0cf85c30f7a 0x2e4592882a833f 0x160c27984f703e2) (w 0x15b41cb8469095a 0x220c2f088f90c1e 0x1adc3df85b910de 0x23bc3de88a30f92)) (q (w 0x2e640d85c30f8e 0xc442c1cb351055 0x23bc3df886f132e 0x15b42d685c30f8e) (w 0x11a468c86130c1e 0x23bc27984f51ade 0x19ec451881b0f8e 0x1ef446480b9097a))))))))) (q (q (q (q (q (q (q (q (w 0x8c205cc19f0b86 0x111c206419f83d2 0x2aec41e43118b72 0x32ec0d1831a8e83) (w 0x1f243de87050d2a 0x15ec3a085bf01aa 0xafc441881b118e 0xbb468f41a38172)) (q (w 0x125c25488f106f2 0xafc44181a308d2 0x17c44c788768347 0x5f423047419056) (w 0x1fdc31f88770b0e 0x3543a089810616 0x68c25a8eb1107a 0x1bba0d1c81b1106))) (q (q (w 0x35bc7098d1919c6 0x2324477831509ea 0x1f1c11287051146 0x16fc39e87c90f7a) (w 0x68c40d82bf097a 0x20f455c87408347 0x23bc27984b51d62 0x11a440d85c30f8e)) (q (w 0x118644185e10c1e 0x11a430785ad0621 0x118425e841509e6 0x1f1c47780b90346) (w 0x123a05cc8650b86 0x64c6a741a39aee 0x16c59585268623 0x306402dc329029e)))) (q (q (q (w 0x228c68c84f488c3 0x12b4077448f9192 0xdc460b89ea81df 0x1d062df87c90d2a) (w 0x23bc6b780bb078e 0x13d423785bf0f8e 0x16fc3e388ef09e6 0x1f2434a8cec918f)) (q (w 0x231c25b84bb0b7e 0x1f1c477881b08fe 0xf1c27a48c78b7e 0x1adc02d874091e3) (w 0x16fc3df889d0f92 0xe041be852680b7 0xc44079452789ee 0x222c2b587f310ee))) (q (q (w 0x107419e85b917da 0xf9c20f80d5107a 0x17b440384ad08c2 0x1efc44e87c90d6e) (w 0x1f1c47787bd1146 0x193c40d85bf118e 0xc4627680b90b72 0x21dc09d80ef0be1)) (q (w 0xe8c1e488d10fe6 0x3be40384f5073e 0x24b40778d6f0621 0x16fc3e388ef0f7a) (w 0x12ec02d40ef918e 0x17b407784b71036 0x5345b8882a80b7 0x2d4c29340ef8286))))) (q (q (q (q (w 0x231c02d880701de 0x1efc3e3889d11de 0x16e40d85b90b7e 0x3be16782250635) (w 0x163202dc05b10dd 0x1c22167c61f0412 0x2b7c2114311884a 0x118644583430b46)) (q (w 0x149e25b846f09e5 0xc6a01fc03f0521 0x1ec15f8741954e 0xb942bd839b188e) (w 0x20f451a8bfd06f2 0x112c1f3841f01aa 0x201c2f083c71af2 0x6cc2f6881b0c9e))) (q (q (w 0x16c27680b90b72 0x35bc46387c90e0a 0x13cc23487bd1146 0x1f1c47784f5078a) (w 0x2e6c209405b8b86 0x111c03380ed0836 0x1a5427685b9082a 0x170c3e389f10f92)) (q (w 0x16c40d8807095a 0x1cc468b405b918e 0x222c23083e70d4a 0x1cb205cc92d1146) (w 0x167c1f386a71bca 0x24b4451888b08c2 0xcc32c441b9192 0x1b4c1028bd68e63)))) (q (q (q (w 0xcba463cd39155e 0x5e1b38361002e 0xe0c00b870b1b2d 0x1f1c4f88bc506c2) (w 0x381446340178b76 0x27c43de892d0686 0x16ac2af48f98f8e 0x30405a8662931f)) (q (w 0x13d41af8422932f 0x196455cc47f1b2e 0x104a55dc0130166 0x111c2568915116e) (w 0x107c1f38d169657 0x1ef445184f509e6 0x25ca59ac7c711de 0x12ec3de83430b1e))) (q (q (w 0x10943d4875f166a 0xbcc7058d750cae 0x3b413a80c1016a 0x6cc2f680d51b3e) (w 0x1bb430a805b033a 0x1ef445187c90d2a 0x1d7e05e82350b86 0x2cae1718b2b188d)) (q (w 0x23bc3de88a31575 0x1f2434a80ed0f8e 0x2cac4034b358b86 0x16e420a8b351056) (w 0x1bb470585e109da 0x1a5407687bd1146 0x1d7c06a85c30f92 0x385c39e475f80b6)))))) (q (q (q (q (q (w 0x197c6ba8bd31b86 0x2d413a8d2705e6 0x35411a8aa91b3e 0x20c43278b049657) (w 0x4c55d880d1656 0x35416e80ed1c16 0x19bc45188c911de 0x1ef43e386ed0d2a)) (q (w 0x16e43af85c30f92 0xb7602d819d09da 0xa4c1708a7b1301 0x105c2a1475f8482) (w 0x2f405c4a7b8b46 0x16c0ce81b30bda 0x13cc27a87bd05ba 0x2e62e187c711de))) (q (q (w 0xd455d83e91605 0x3b420f84230026 0x21dc05c882a9577 0x2d471540b98be2) (w 0x17043de88a30182 0x29ec65285469657 0x1ea459585a3082e 0x5a20bc6d306e2)) (q (w 0x12ec25e834311f2 0x2e42e181b3096e 0x12ec25e84170796 0x1ef449680b9096e) (w 0x17c443b882b0b86 0x20f41848e00802f 0x93c0d98abb0196 0x1ef445187c90d2a)))) (q (q (q (w 0x5c2e187c711de 0x2aea05cc05b05ba 0x1f243de86951146 0x106c42144178b86) (w 0x1f1c4778d6f05ba 0x67405c85c30f7a 0x247c4c0441b80b6 0xa4c15f87b705da)) (q (w 0x2a84327860e91f3 0xa4c47c8a1302b6 0x32c20d84ed0b72 0x23bc279841708d2) (w 0x6cc05c85c30f8e 0x2e600b824f00b6 0x14840a1831d1241 0x1444308856d1682))) (q (q (w 0x248616e883c8837 0x2484550c75f1969 0x32d255dc05b002e 0x210c68d8c0d11f2) (w 0x16c05c84bd1576 0x105a05cc01705ba 0x93c43b80930196 0x6cc2e187c711de)) (q (w 0x16c00b89210172 0x21f4606809285bb 0x346c16e84bd1542 0x2e400b805b1242) (w 0xe3c1c58530802f 0x22dc2db405b87ae 0x178473582db0486 0xcbc1148dbc8127))))) (q (q (q (q (w 0x1cb439d870b07a2 0xd941b3837d0da6 0xb7626184c10173 0x1edc18d8b0d0935) (w 0x105e2e187c90e0a 0x168c1f38bd50171 0x38b205cc2dd1116 0xca45ea8ac70cc6)) (q (w 0x14446f88aaf1bda 0x34c18842dd86fa 0x200c05d80ed065e 0x32ac4fc837d05ba) (w 0x1a541a180671a5e 0x24b445187c90d6e 0x1f1c4f887bd1192 0x5c432449b8b86))) (q (q (w 0x21bc16e88f68e77 0x22743e4866f0d6e 0x1ef4464892d0f7e 0x34bc65589f90b7a) (w 0x1ef4451834300ce 0x206c2de87c713e2 0x163a445c73b093e 0x2f540bc865f0f5e)) (q (w 0x37c469c8aaf0652 0x32ac4fc8d4b0a22 0xd0c24d83af1a5e 0x1ef449688a30366) (w 0x206c2e187c713e2 0x126e00b888b160a 0x20f46b480b91105 0x2e61a181b31056)))) (q (q (q (w 0x206c1d7806713f2 0x1adc28c80170686 0x1ef449688a30f92 0x126c2e187c713e2) (w 0x305c387488b8e76 0x2ec076832f116f 0x27e41be880711ef 0x27c440d80671956)) (q (w 0x170c3e487c70d2a 0x2c1428c81b30686 0x27e224dc49b1116 0x34bc0338cab05ba) (w 0x1f2435b886f1106 0x1f1c4f888c91146 0x170c3de892d1036 0x1cec24d86450686))) (q (q (w 0x2d440718a9285bb 0x9c0a184f9001e 0x44c5928bf503de 0x201c171813d13ca) (w 0xc741be80b911ee 0x20f40338cab13f2 0x127c00b85b90366 0x1adc34a83430a32)) (q (w 0x27c449688a30f92 0x206c4418db70f8e 0xb742e186450f7a 0x3a0205cc73b0936) (w 0x2e443b41ef961a 0xb761f789868173 0x29f224dc0e30521 0x195a445cd390c3a))))))) (q (q (q (q (q (q (w 0x61439786a50472 0x220a0c2ce1f0c36 0xdcc59f423985ea 0x2aac26d8783027a) (w 0x178432289030efe 0x2b7c445461b893e 0x36ba3c1c5110686 0x35417a81cd839a)) (q (w 0x1ef446487c90dda 0xd2c2d08c1a91f3 0xbc455188d10c3e 0x308420e492185ee) (w 0x1f2433785410846 0x261e3de892d1146 0x29ec1a580c10309 0x144430e8aa311a2))) (q (q (w 0x303448f88da830b 0x1b8248fc2931a36 0x162c7278b63019e 0x189433d893d1276) (w 0x24b445187c90cde 0x24ee06087bd1192 0x23041f48e4f1cc5 0xe141284a7b883e)) (q (w 0x370c0a885251682 0x106432f87b51c26 0x151c1a58a7b019e 0x19bc4908619130e) (w 0x228c3df889d0f92 0x23e43de88c9125a 0xbdc17885110b86 0x2d8c6e841518182)))) (q (q (q (w 0x946697888b0f06 0x9441c2c05d1719 0xd92128c19d0686 0x30432b4419803a) (w 0x29f423080d30d4a 0x1ef44518d2f125a 0x30432f44618b86 0x23441a58d7a8a4b)) (q (w 0xfa469e46199546 0x2d4060861887d3 0x106a30cc5111c3e 0x374a20dc4ad05c6) (w 0x2c023c1c3431a5e 0x220c41589030836 0x127c2e187bf113a 0x106c2f082388837))) (q (q (w 0x2e439d819d1552 0x18647128a988473 0x220c2f082ed1106 0x24b405c819d002e) (w 0x106e11c85c30f7a 0x240c41e875f1055 0x247c4184619893e 0x8e420d86191086)) (q (w 0x8e605c873b05da 0x1cec127861b1105 0x127c64e89028837 0x1edc15f8cb48c33) (w 0x186442188310c37 0x1cec11c841b1b9a 0x54211cc86f0172 0x1ef449687bf030a))))) (q (q (q (q (w 0x34e20a8c5c311f2 0x170c3de892d0b16 0xb0412987b8830b 0x1f2438283190f6e) (w 0x14442e187bf113a 0x24ec26084c3030a 0x170c2f6819d02a2 0x27c4451825082a3)) (q (w 0x1ef449688f90f8e 0x186c41541858b86 0x23e40a88185107a 0xd2c4b941518b86) (w 0x544437418581a6 0x15220a8c2390172 0x8e6496897304de 0x228c4b9861d0845))) (q (q (w 0x3542e187bd1b5e 0xf9c1d5876c84a3 0x30b453e89730182 0xd0c49680d514f2) (w 0x170c3de88a31a5e 0x388c2bd877284a7 0x127c4418cad0c8a 0x106e11b8d268697)) (q (w 0x1cec00b82530695 0x2a4c3f9425382a2 0x187c1648227096a 0x32c2ce841b1b06) (w 0x25cc69b81850a92 0x34bc1a1892d1192 0x7e40e8883d1146 0x38e41648d82830b)))) (q (q (q (w 0xd9230cc66f0836 0x151c30c8055124e 0x169c1ef85a30b16 0x29f46a189730c3a) (w 0x323c3e389f1125a 0x34bc1a187c90dda 0x18662e187bd1146 0x1f243768c8f08c1)) (q (w 0xbb474f44618b86 0x16740ba8a350c42 0x146469b8549030a 0x20f41a188c9125a) (w 0x186e0608782830b 0xc8e191805d06c9 0xb246e18a690cbe 0x187430d85a51c72))) (q (q (w 0x118426081850b16 0x186406580d30836 0xd0c6978807027a 0x228c3378705093e) (w 0x146405e87c713e2 0x24b43e486ed191e 0x67412985c30f7a 0x61605c81510e76)) (q (w 0x35043b583230cad 0x108c1f383ab098e 0x35453c8c2d12e6 0x228c6978343125a) (w 0xc8e58686a884a7 0x1cec00b82530695 0x170c3e389f10f7a 0x20f465b882a802f)))))) (q (q (q (q (q (w 0x170c0c2801711f2 0x5e43b80b902a2 0xbd46d240b98be2 0x1844560826482a3) (w 0x105c06980ec830b 0x11866068e5a8697 0x2032263c6e71041 0x197c6c246199cd2)) (q (w 0x186405980bb144a 0x220a263c49f098e 0x131c15f86199206 0x1f2434a8705093e) (w 0x544263cc390b86 0x2e400b8269053a 0x15ac39d85c30f7a 0x1914471456b8b72))) (q (q (w 0x334a30dc8111042 0x3b4065861d9cb6 0x90430c875f80ce 0x170c3e48695107a) (w 0x127c05c856b0c36 0xd2a2b5c0170e76 0xd2e2e187c90d2a 0xb8c15f8067100e)) (q (w 0x3a043798b0c8c33 0x21bc403834b140e 0x19c0d581af03f6 0x1efc44e87c90d6e) (w 0x186e2e187bd1146 0x2d4430d81410c51 0x206c30c8b250286 0x2e424f85b90ad6)))) (q (q (q (w 0x1cec2e187c90d6e 0x126e0cb849a8ad7 0x19144818b051601 0x2e439d849f1106) (w 0x395a30cc56b033a 0x372c13b8c330986 0x35430c82f51176 0x15ac0ce80170a76)) (q (w 0x1ef446487c90dda 0xa4c6da46198b86 0xb6c50b883d153a 0x32d441e461b85c2) (w 0x2e400b86190c36 0x3114308456b8ad6 0x99230cc5af0b6a 0x260433e452f8a5e))) (q (q (w 0x34c1918e5b08d6 0x14ec2dc80ed0196 0x170c3e486b70d2a 0x982191c24100ce) (w 0x14da235cb250c32 0x381c2634619866e 0x5c2dc8269053a 0x11ac15f873b0172)) (q (w 0x127c2dc8269053a 0xa762b5873b0172 0x1fec373834b1085 0x2e417182bf002e) (w 0xd2c120875e8697 0x1f2434a881b00ce 0x2e414e80170b86 0x5b430c434b8e76))))) (q (q (q (q (w 0x2044120846088d7 0x13ac57e800e88c3 0x75c2f282ff181a 0x145440884610482) (w 0x302a230c0170ad6 0x4fc403829113ca 0x20f41208323153a 0x2d4403381ab02ea)) (q (w 0x170c3e486b708c2 0x2c940a1816902da 0x127c2dc829d0696 0x5c2b5873b0172) (w 0x220c0a88c06853b 0x24c65b883d0ac6 0x2e40b18e430a66 0x145414e85631412))) (q (q (w 0x1e4200bc0170ad6 0x1e74443866f0bc2 0x21e44168a87121a 0x5c4338871103a) (w 0x20a41d7880e8127 0x218c1d788148173 0xa6c2b4892282a3 0x29c2049c09304d2)) (q (w 0x205c142882112ae 0xa7611a84151032 0x5f44868a4313c5 0x35427d432384d2) (w 0x54414e832310fa 0x542049c09302a3 0x5c049887f0c86 0x24b43c140938172)))) (q (q (q (w 0x1743bb80b99146 0xd0c4b884f500aa 0xa7600b887e82a3 0xc2466a8175121d) (w 0x21bc288814d0806 0x19c1a1889f0196 0xa74491829b1d0a 0xa6e2b488771036)) (q (w 0xc8e115865d0d8d 0xc5418c8d811845 0x5346dd86fd0f0e 0x25c41e5840302f2) (w 0x243a1a5c0670686 0x5d444f82ed0196 0x100c25e834b19aa 0x21bc4418511029a))) (q (q (w 0x20f403383430bda 0x3aaa230c81b10ee 0xa6c23084c78ad2 0x24e04980170366) (w 0x370c5b789551bd9 0xd2c32f82f11c26 0x220c25e80b50182 0x19c201817902fe)) (q (w 0x21fc321881b10de 0x21dc04980170bda 0x24e00b81b3098e 0xdc41f3846f137d) (w 0x20aa14dc0bb182e 0x330414e40938126 0xd2c324887e8697 0x24c00b834b8ad2)))))))) (q (q (q (q (q (q (w 0x118606a8daa8127 0xf1c1e5829b100d 0xa6e1a18971113e 0x2c4c41e84bd1bcd) (w 0xa5461c829b0686 0xd0c5898067107a 0x24c14e881b10ca 0xa6e1e38b848127)) (q (w 0x2fda049c09310ed 0x12f406a89771876 0x5c1a58092898f 0x3b21a5c5f10127) (w 0x2c142f844fb9d7a 0x276c2ee8b848ad7 0x384c11b862a8c33 0x17c230dc22516de))) (q (q (w 0x26cc30c4629849e 0xcfc30cc7051192 0x25c43c087770642 0x19f625e84f512da) (w 0x18663c086190eed 0x1b9e4d98e810629 0x13d457a82210535 0x23bc0d78ded08fe)) (q (w 0x1c0438188c91306 0x384c373429b8dfa 0xf2c30c8af50dde 0x186625e867d078e) (w 0x53c037467d81de 0x1c0c14d88a31192 0x1be03384bd0dfa 0x19c27d414f8cfa)))) (q (q (q (w 0x20e40a787fa8537 0xa6c03380cf01aa 0xf7452a860e829f 0x178430587f71302) (w 0x24c14e85f11106 0x182e0a7881a8537 0x12a44f0467d8a76 0x19f2373cacb04c2)) (q (w 0x24c2b586e71caa 0x19f414a860a8cfb 0x15ac14d853b0696 0xa6e4328093053a) (w 0x2ad414481931309 0xd2e2f882950482 0x20420a7c14f1105 0x6122b5c82105ea))) (q (q (w 0x16b42da8c470726 0xb8c2e489150826 0x15aa0c2c4ad1872 0x14ec176834b029e) (w 0x35427d434b8126 0x28ac0a788211022 0x201c0378618829f 0x13ec11280cf10de)) (q (w 0x206c33480671706 0xd2c0a78241052a 0x14ec2f685f1030a 0xa6c43286430126) (w 0xaa4049406f853a 0x952037c29d00de 0x1a940a986b90582 0x36472781871aea))))) (q (q (q (q (w 0x19bc4d280d704e6 0x1662049c2350dda 0x10e410b85550776 0x18f431f85ad1d3e) (w 0xa5c5ad85ce81b3 0x10fc630414f8aca 0x6163e085bc82a7 0xa6e1f6843b0861)) (q (w 0x3aba154c1771bf5 0x168c20e434b89b2 0x9d227dcbd50742 0x2d406082a9159a) (w 0x6047294599846a 0x12c0cc460b85f6 0xf6230cc5590aae 0x4fc281837506ee))) (q (q (w 0xd9a33ec4930a0e 0x1a544f880ed0eea 0xc32373c7c90f8e 0x12c148430d8432) (w 0x252c0fd81ae8de7 0x2d3a39dc14d00ce 0x3864310475f864a 0x1454759855e8ed7)) (q (w 0x1dce1d883788edb 0xb7233ec4cb0cf9 0xd3c2ab42dd8932 0x4c07647838b22) (w 0x89416889528027 0xb441628d628f23 0x3b404b84f48f6b 0x354667868b0eee)))) (q (q (q (w 0x4c39880ec8f83 0x1bb434a8aef04ee 0x12ec1b884df0f02 0x88c35e83ad0f82) (w 0xc5418c82d1058a 0x25e2111c0d5184a 0x4c07684df0066 0x23bc57782770976)) (q (w 0x1c0c4548ccf0d1e 0x309411186fd0e02 0x2d1435e422381aa 0x134c71347319852) (w 0x18442f0864e8f83 0x15842ab47f78c26 0xb5474d480f8a2a 0x205e2da8c529023))) (q (q (w 0x20660b68a8d12b5 0x151a40ec46d06e1 0x2d8c0768033006a 0x92407080b0806b) (w 0x30bc38840b187ea 0x1b82388c92b0b7e 0x4c076823b0066 0x1a54388827304ee)) (q (w 0x16fc3e486ed15de 0x20a64698b329043 0x20b641a81b31065 0x14d22b4c19d0ad1) (w 0x8646be48318ac2 0x1bee0e881930df6 0x228c4b98ad70845 0x234e3238dc09117)))))) (q (q (q (q (q (w 0x2f246a18453118d 0xe8444e88a3125a 0x3b4542868d0d16 0x238e1a18511113e) (w 0x32c4d748f98196 0x944bf490d81da 0x1b0e16686c2921f 0xde248fc0031025)) (q (w 0x6a2490c4e309ba 0x1adc0a48c2303be 0x5263df889d0f92 0x32320d4c6431d05) (w 0x113420e492787aa 0xe0c0f0493b87ce 0x254e1c38d8e83c3 0xd8215dc2bb0989))) (q (q (w 0x14da1b0cbd50682 0x162415d49558af6 0x18442bd8d0e92af 0xe943be44af895e) (w 0xef41e08cfe92db 0xd1c2a44973826e 0xec41ad49778306 0x25fe17c8b6692f3)) (q (w 0x296a4c2cb7b04e5 0x3184533498789a6 0x27862b089e70ab2 0x1e2e3ea878b0ebd) (w 0x397a4f1c4a11839 0x122c32f83e70982 0x30406280bd016a 0x39c54947358e6a)))) (q (q (q (w 0x281e23885f693cb 0x2752504c2d11c65 0x8d462b4a178c86 0x29561208d3a9487) (w 0x29c605b80c30cbd 0x166a53cc43b081d 0x29ee2ad8557042e 0x1df253ec0790215)) (q (w 0x2a1e23e846d0976 0x2fca549c64718e5 0x3545a44a998882 0x318a551c0671543) (w 0x167c2104aa98996 0x16dc23283789557 0x2c92557c515069e 0x32dc0b6846b1922))) (q (q (w 0x10bc29b4abb8a2a 0xfc415c442f84ba 0x179c50c4ac19996 0x2dbc71983189433) (w 0x195e05a8656958f 0x2b2e2888e1f178d 0x14b6629852d081d 0x28546ec4ad784ce)) (q (w 0x2a1a50ac919115a 0x13dc27a81fd05de 0x1e9a543c31b062a 0x2e23d3c441171e) (w 0x371a05cc05d00aa 0x227a57ec7011306 0x27d2580c4bb067e 0xac2094b2582fa))))) (q (q (q (q (w 0x2941db809a9657 0x264c36c80ec876f 0xb3431546d981aa 0x12ec1e3842a8c57) (w 0x60c4a080ec966b 0x7fc2a5494180aa 0x1ba44c285a30f32 0x6045e882f304f2)) (q (w 0xac4a3427981aa 0x13941bc46e987da 0x155c1df8430928f 0xeec1df8436930b) (w 0x15401b80ec967f 0x2d461d884389683 0x2b925adc0670dcd 0x1c844a54047808e))) (q (q (w 0xd3c527472180ce 0x293e5f48b2a9297 0x7960f281df0e79 0x2d8e02a80d11691) (w 0x1b0a5b8cb0d18f5 0x14411546c3846a 0x1ae432f86c901a6 0xc6c18a81fd0d82)) (q (w 0x434158811280a3 0xac61be832e821b 0x20c2197c4cb1941 0xcdc72246b98a2a) (w 0x1cfe39f85f29063 0x226623c88991789 0x2dee4d98ba50d81 0x12ce1b983770965)))) (q (q (w 0x2b925c1c4bd173d 0x273c5684b8d86b2 0x2e263238b88939f 0x1e3a5cdce3b0abd) (w 0x2c3c4e7478f91de 0x2b443ce86ed02fa 0x1bec5338d7c939f 0x1e5c4d146fb8852)) (w 0x1e6c2a349a38dda 0x19243d3479b8a22 0x2b460ee83148f4f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1026920227353051177),(2,93702598165064096694992915),(3,180326417072145),(9,18790662149),(11,139102516093015),(26,13209129821303330324487),(31,69520245214845787398389897),(35,70126220951332925597876375),(38,1139537711398051893),(40,6491064345886884795757063944945668),(43,1333122117772058631),(45,8560320698775747829966),(47,1333121018059104261),(50,162730472669201),(55,1139536064345866327),(56,15034097808),(62,14315123807345938309124),(64,8120885333),(65,4422080338314117699579800034803847),(71,828762940978290711),(72,1477225213166403592),(73,8782535928677774469136868375380008),(74,113260906021007),(85,1270064574820999191),(87,117661972979867),(88,118209782169747),(92,124825391345890242318368777),(99,153937466695687),(107,1396163717401862163),(108,77380661294731186580938902),(119,175924880678941),(121,1139531663682019473),(127,175928102076445),(131,1121523314164293729),(134,76170444013856571874582668),(140,1004423675800428684),(143,1004423673720004748),(145,68007870329103000978653317),(147,3579091739248268337174),(148,1585335794821480533),(149,6652880441089724580999062288924676),(151,42207532655818064223487422742362464392),(153,67102135280663800793243798),(164,13909308957866978517030),(165,6287861431433450082987026082316294),(167,9408961000904961892502),(168,255045270354460631542750691368),(169,1148554809748234455),(170,11363685274753373192237),(171,14315123785353289572356),(179,828761848849604741),(181,9408970007006248550533),(184,1878069772278399068),(194,3121273),(196,7748786737422446591969367220011068),(207,103915728519336),(208,886464203846024866999950450725),(209,37480131907821365579317276),(210,3088713),(211,11843025890646184722440),(212,9408979025202230313134),(216,32988570238984),(217,16979255381),(218,1860043277261791270),(219,136903762042976),(225,70126220793698691430146184),(227,66525822746632),(228,732948758531360015135107252228),(230,63478284034711521827191134588122882070),(231,4648863265240792809516),(240,180326148710470),(242,8121065517),(246,16980279383),(247,33538191892486),(257,1396146124410445839),(259,14094753694022032130095),(261,128452426897000134244352014),(273,4612122915424159850513),(275,175925887344657),(284,124825649622825273462874167),(287,6308945927),(296,4686017986907825815607),(297,124833692506833000094949431),(299,27649032200),(301,141304358969468),(316,3800421130838347235375),(322,9371909852130196578344),(333,1013431976379195590),(334,139104865656919),(338,591805464999363113123002499206),(340,17531453724441157293981700),(342,126941712344346214680379418),(344,11953940565911451246596),(348,124258908332187),(349,3542202753600629358668),(350,619038331847659695132846284983),(357,423386198426591254),(359,945896811412547758550583722047),(363,1148518522240155671),(366,140202431127709),(370,1031444175731146949),(372,175925887311889),(382,1121523313090568342),(384,140200551833772),(385,17114325164),(390,1144045709810942134),(392,178671847522308),(395,210560637960240),(401,2140043014223769698320),(403,92914571714612),(405,75564874335436931207626906),(406,13134536697925339521029),(407,1013430327178879126),(421,8302025743848468381841),(424,8191322758109539254407),(432,13209345994085242626116),(439,1148555359436914863),(440,224306412503116),(450,180326685523973),(452,126034501605920164077404172),(454,2793753),(456,1153060606586691772),(467,1855552871975321687),(468,68629144009654251201440942259461283910),(470,224854020571180),(471,56630687752233),(475,7637744768020833730696),(493,125358822826131),(494,1148557009912176828),(498,3136320334185749331972),(500,188022797295635),(501,14351972260597132320786),(509,18791718953),(513,31133566489221897969254408),(514,1031445275444158597),(523,4686017963265238474758),(524,180324604641285),(525,93090977724882706120196102),(530,213856219611140),(533,3579091736498750930966),(535,621515119063244966279559684252),(552,15237452008780970213426),(555,633902378470293671466279485628),(557,120411020501147),(558,22078996488),(560,572010484829044791),(561,1148531716178313370),(565,8707894651364685815941),(569,162730472685573),(575,193520556679197),(578,283757016047132678),(582,37480242601799905253621788),(583,124834577955048839111696463),(589,1040435979809603719),(599,9335178513916435366045),(600,8265136760400524206236),(601,1135030266232430748),(611,572013784035156023),(612,1711436584051941421),(623,1585335794821341201),(629,1126024165952250003),(637,108211478892374324280942662),(646,77379554463061318959366301),(649,27650228246),(653,1022576255403432186992226877477),(654,4021840609816753848364),(658,222654661541894),(659,1585320401255981085),(660,1819630179841441833),(662,1049457474729033893),(663,8744788123567508594866),(668,76170886956403917052772485),(681,117110270566547),(686,71939646596699983966560264),(692,128108541542441),(693,1144014372185038888),(700,13909417045359224873001),(704,1278037),(705,1153060607122374684),(716,119997324839316664025972777),(724,1927607717301207090),(749,208915598770235),(760,139103724535895),(764,37783433323425291303231529),(768,14094897809210108289103),(773,38387896273771052065546287),(779,15827878425728094232661),(780,71939646596776408078729384),(781,122106193524317386860470308),(782,9335092936727086907542),(788,139103723774005),(789,562984041838952484),(809,103374594950219899986845703),(810,175930249560093),(811,216057591676932),(812,218254266122244),(813,4649007398023202455628),(814,213858904293420),(815,222652312633348),(816,3318039),(817,224851335888900),(818,945855437886111891),(819,1400667318371532822),(820,141303955308668),(821,9298019301845659697308),(822,1153061707239112815),(823,3547445),(824,1720444885033271351),(825,3350799),(826,3547409),(827,3099287206958534279172),(828,3252501),(829,210015244501051),(830,9445872500154771898583),(831,3350805),(832,14094897809208564785231),(833,3252503),(834,1540278906819895303),(835,2891897),(836,167681563672652),(839,3449113),(841,3514649),(842,3547417),(843,3186971),(844,3350811),(846,3252517),(848,3350821),(849,175930384293947),(851,3252519),(853,3350823),(856,572025878327296055),(857,3481897),(859,3547433),(860,1121523316177797284),(861,19042574141505591390339090),(862,217707194990636),(863,100615448477828),(864,222105241501740),(865,563016477566214180),(866,126035017979635242799349786),(869,14811038588914363713847305),(871,3350833),(872,213861052039244),(873,216060075294796),(874,220458121805900),(876,3210003715043231039496),(877,3449141),(880,2140029502323630850052),(881,1153058409375260853),(883,13909844948905871671304),(884,1121514519010779269),(886,3547447),(887,222657145061452),(888,14757823148216879308818),(889,7342659925882862485639),(890,37478951172067865758367772),(891,138554371514557),(892,1031427681043259561),(893,5152306513329225642186313446121638),(898,3547457),(899,1477234009393643528),(901,3252549),(902,3318085),(904,544969643463663638),(906,1585335794821480477),(907,3285319),(908,138001058799780),(912,454892702174330902),(913,8302025743849005645984),(914,1445703312832905223),(916,15052948535398095282194),(917,16643711061),(918,217709342736460),(919,1878068121400131634),(920,14611532850166615474222),(921,3318097),(922,1002834799664640464882311462965),(923,3318111),(924,3542180230654153293840),(925,1333121018596024361),(926,8120664112),(927,114861382656092462492909644),(928,175931524612137),(929,15385039458423552778281),(930,8412544059460740776073),(932,828761849185288349),(933,37783433354955438108090450),(935,405370700942639110),(937,9408979025202364457129),(939,3449175),(941,139648446742613),(943,1603340847884836949),(944,8560329705973257527465),(946,1711436586065633325),(947,38388006882169101574660118),(949,115465624213971494951698470),(950,71939609694265668510605484),(952,1720444885033271343),(953,119860794851527),(954,999917328869679127),(958,3320765255823988736044),(959,1153061709319733421),(961,9408884439714182652111),(962,68916446482411162749247630),(964,9297978721614351212598),(965,1715930838569099349),(966,3481957),(967,2924897),(968,562974695184695304),(969,7748727289405614060789395989651518),(971,3449191),(972,3481959),(973,3800484181234002763814),(976,55617265986644105547751509),(977,4021840617514677665836),(979,139104932864213),(982,1148555906038276252),(985,9408668240540568223894),(986,38388006886672702141603886),(987,8120680508),(988,7220787912409933663545093641322532),(989,1013428127954239645),(992,1148557008301646014),(993,139103322169557),(997,1787976885586771972),(998,1540282755714834454),(1000,8560320698774472663204),(1001,1144039658134085701),(1005,1711436586065690677),(1006,1148557009912299708),(1012,279253416688271382),(1013,574468863360720706075104714918),(1018,1032508491654038715962998825001),(1019,9335169523762027266236),(1020,12080873557),(1022,1540300897656692758),(1031,1121527164602982598),(1032,11363757328498919055401),(1035,118761551667379),(1036,8560320691626237665413),(1038,15053106167432971141196),(1040,544969643463639062),(1041,14611406643272297988125),(1043,77077839584557265688633541),(1044,11437553349376742924335),(1046,1139528367697477686),(1047,175930249486384),(1048,69218862224589580804358277),(1093,1022615853111144877463259627542),(1094,141304358969440),(1095,436900847075639304),(1096,855785096552554646),(1097,9371990951566763212966),(1098,1720444885033271358),(1099,1540282755446382614),(1100,114860497212376374477234253),(1101,7674566190327542120583),(1102,3416421),(1103,423386198426435592),(1104,9408812373322977894598),(1105,3383639),(1106,3210102802482377187336),(1107,108210298300744259275636758),(1108,3383607),(1109,2547993),(1110,3416445),(1111,3121505),(1112,4612235513113774637133),(1113,9445881522748531531966),(1114,1071984270166614182),(1115,178676478173188),(1116,1153061708313116883),(1117,1860056471401062422),(1118,12655038443398636167190),(1119,11275468849),(1120,1540282755446104086),(1121,131406270963909),(1122,1396149973036736534),(1123,886403153092134329877170602060),(1124,3383679),(1125,38386863152508585411797014),(1126,118761685950660),(1127,1148557009912430812),(1128,1612349146651205702),(1129,1148555360644898999),(1130,3800484193329906098198),(1131,3121473),(1132,175930249445405),(1133,1139511872942620841),(1134,3579091739247999860758),(1135,3137889),(1136,210562987049040),(1137,38085775467805539186163720),(1138,1148557009912398040),(1139,2941271),(1140,1148519072331514006),(1141,1148519072331612310),(1142,3416405),(1143,3514721),(1144,193520556818511),(1145,1044962122310688903),(1146,11437373169107428777991),(1147,693276648355415132653110927368),(1148,45641598832965411201015816),(1149,1148522921024987293),(1150,828761848916811933),(1151,1720444884831944759),(1152,3137857),(1153,1148557008301686972),(1154,4095636594410358423596),(1155,4685743240939995267094),(1156,103366442524819),(1157,120960776331477),(1158,1261109063015899144),(1159,623993417214851918167220232325),(1160,9445872513898734067869),(1161,9445872497403912134830),(1162,1139529467276443805),(1163,121510330744989),(1164,3416373),(1165,8781695141206178586793),(1166,1139511873076895901),(1167,8412679167448890220630),(1168,140202699579596),(1169,1148557009912398008),(1170,1153058409375244457),(1171,8302034751047588880529),(1172,1720444882952609847),(1173,8120680496),(1174,3383655),(1175,1720444883154198590),(1176,950360688727212182),(1177,139103053660317),(1178,1603338098971279396),(1179,981903480318476494),(1180,1121523864994226360),(1181,1540282205959020614),(1182,1720444882952634419),(1183,391847256468676661),(1184,463901001544548359),(1185,972894631594934429),(1186,563017031751532604),(1187,122610177990860),(1188,1157563659545469103),(1189,8523409190731657134287),(1190,1396185707164614694),(1191,572008833749540902),(1192,563017029805129788),(1193,32946770778245046251143196),(1194,9335083949870273822884),(1195,314470321470442572765213671500),(1196,267426182052009764086845087780),(1197,8560320698775009263749),(1198,101167217918125),(1199,201766424133708),(1200,4095636601008770613294),(1201,4464575966839457521686),(1202,162730942472230),(1203,4686035992510108131383),(1204,1724930340168548422),(1205,3449161),(1206,28715308972093318854197292),(1207,436899746759098376),(1208,436900846270726152),(1209,77077212323189069018562710),(1210,1153061709319880926),(1211,1612349146650828807),(1212,126457864577158),(1213,70126147164364328347664516),(1214,9298203974172413624516),(1215,1720444884026351671),(1216,139100905971886),(1217,3449129),(1218,574474002033400409435856822470),(1219,1148541614467752086),(1220,950363987329343654),(1221,4612235510914550038588),(1222,4612235510914415722556),(1223,1130534363857469606),(1224,76170886956420413016080517),(1225,1387141674270367780),(1226,101167352160420),(1227,27447959558),(1228,139102919516317),(1229,99517816225964),(1230,175930383720496),(1231,9335097462319832735908),(1232,3481929),(1233,130881752627246259625189414),(1234,1396149973036736550),(1235,139100905914525),(1236,4686022487209388245054),(1237,13909417040410885677094),(1238,1474645),(1239,101167352160406),(1240,1126024165750956215),(1241,175930383654953),(1242,3514711),(1243,7674638264415596716168),(1244,7010591510958058078358),(1245,1477236209624916038),(1246,188572754493532),(1247,3579091739247999860806),(1248,4686035998007800537158),(1249,1711437685778645084),(1250,1396185707164639270),(1251,1139534965237235890),(1252,1278005),(1253,4612172460519632535612),(1254,124830151204862002941583415),(1255,38387453520386983515840553),(1256,1121496924677324957),(1257,1139547610023633080),(1258,1153058409375523029),(1259,563017030878871612),(1260,1044962122512515238),(1261,115457101795687044351639596),(1262,140204578291884),(1263,62870636653085369849487502),(1264,616563963479828844718918582438),(1265,123709488275613),(1266,67103315912816914850881681),(1267,1121523316177813670),(1268,8117414164280642871441),(1269,18790817814),(1270,136903762026582),(1271,1265580222016356412),(1272,3514697),(1273,2695465),(1274,1396146124611698710),(1275,120411020517526),(1276,180325276237865),(1277,18791718920),(1278,1531279404817883218),(1279,136901614182452),(1280,180324605132841),(1281,201764276387884),(1282,136901614297140),(1283,14020088513048997437500),(1284,1819522973162774583),(1285,14020088513049064480837),(1286,136349911810133),(1287,436899746759098436),(1288,77077544414117043620905126),(1289,846777897297813668),(1290,126035128835757662777286697),(1291,9408979025202364735701),(1292,1148542164492001458),(1293,136901480063140),(1294,25568968752),(1295,15385147560759206117436),(1296,14021128846212858519629),(1297,103915996954781),(1298,153935319212039),(1299,1860056471401062438),(1300,66525822763076),(1301,1376265),(1302,470472832268456805746699124823),(1303,279253416017051656),(1304,1121499673590669476),(1305,279249567927681041),(1306,76473782494107423305220253),(1307,11275468809),(1308,1121500773102297238),(1309,9335097462319832473764),(1310,1148517422460141725),(1311,77379997225459182223335584),(1312,828762948695810071),(1313,562984041973194774),(1314,1148555359906676919),(1315,136901815623861),(1316,108312969494662),(1317,2629913),(1318,1153061709319880894),(1319,8302007727800624390277),(1320,1013430327178879174),(1321,118761551708253),(1322,9408979012556504359093),(1323,972895730301067411),(1324,139103053717710),(1325,1013431976379195542),(1326,968374535333134468),(1327,2810153),(1328,1153061709118447806),(1329,77380661434362018496241847),(1330,7342632904285098229892),(1331,139654017376430),(1332,38387490413869084560539692),(1333,1612345297018077222),(1334,8781695141208258961583),(1335,1265570875697807428),(1336,27179786246),(1337,1121523316177961144),(1338,8523251547150365376687),(1339,572025880273715260),(1340,1013428127954256068),(1341,9371990951566763475142),(1342,6936754982421794078865),(1343,1612398074918617126),(1344,123155772080213),(1345,572025880273731646),(1346,43985162911752),(1347,7140200499893041555769981328089132),(1348,14362140743),(1349,1153061708313157822),(1350,124806919266468),(1351,75264192600716641195188359),(1352,8523224525002509566087),(1353,9408960997608910422173),(1354,1135011021691650204),(1355,1031425481885761669),(1356,1148554809278374072),(1357,1076461478293684399),(1358,12819292332),(1359,828762948898250902),(1360,66526292402184),(1361,66526292402217),(1362,1603336999258103813),(1363,9664077865),(1364,8302021240249378291847),(1365,1540298698364862486),(1366,1612345298226036774),(1367,571997517086064444304044474523),(1368,97318457376933),(1369,1711437685778513980),(1370,1121500773102297223),(1371,1720444885033402430),(1372,980554909204157108499370917897),(1373,5111781308203622146360534201966725),(1374,125355601207437),(1375,7221379674953011468425913254453316),(1376,8338887690853832376467),(1377,1032498819066746063026261762116),(1378,1153058408234655928),(1379,14906410395327604817961),(1380,1153061709319749822),(1381,1612464595372122159),(1382,218256749289476),(1383,1130522268155822230),(1384,175926021595181),(1385,3173083187703512612868),(1386,9408979025202163466421),(1387,70427898945374173921738933),(1388,136903963369685),(1389,118209446625427),(1390,118209647976595),(1391,886453927976544622506294968343),(1392,1842126184927125512),(1393,307027568001579957941950554140),(1394,70126220951332925597876358),(1395,4686035998008270356542),(1396,572010485097603134),(1397,544961945942671368),(1398,180326282944580),(1399,170428463505427),(1400,544961945942654984),(1401,1531277205727518788),(1402,1585336894333083677),(1403,1585336894333083733),(1404,103374594950228149008785430),(1405,120960709206212),(1406,176474837819428),(1407,9445872497403442348204),(1408,436896997912526856),(1409,3099287206958198734852),(1410,1153060607123431581),(1411,13208332681418425950249),(1412,9408979025202096079020),(1413,1878056575655616589),(1414,27179327494),(1416,30829748465705265861550086),(1417,463918595073040425),(1418,3137817),(1419,13023973324872827199510),(1420,1585335794821406800),(1421,68916889244808477129572509),(1422,1711436584052031547),(1423,118207634620548),(1424,118209782145156),(1425,1720444884831576111),(1426,11437445226701668032534),(1427,10920657159013529616391),(1428,968378385771675814),(1429,990910679572848773),(1430,4575283472122811891761),(1431,15237452002731642806327),(1432,972895727079120967),(1433,14094708658021262041135),(1434,436896997912920086),(1435,1837521980522930254),(1436,14093884498192559104071),(1437,1040455772629491847),(1438,38386715538020300621201452),(1439,1076479072627450006),(1440,18790801415),(1441,1878069770868924493),(1442,208915598639163),(1443,13209454080476299665487),(1444,8120352776),(1445,216195324652470280),(1446,1396220891536703526),(1447,1603340847884836932),(1448,8191322758109673939094),(1449,1603336998922854436),(1450,37480131907818066909642756),(1451,1022421581367271574),(1452,4575283473772683313201),(1453,13909844948905871671337),(1454,107606942186589563183054925),(1455,309514329703929954547395837996),(1456,8560329705973257527431),(1457,8120623111),(1458,14093884496543492988990),(1459,1720444884026376251),(1460,76170591758970140204089500),(1461,544996034964373574),(1462,9445872513899338244253),(1463,222105241526313),(1464,1441182120080023558),(1465,175930383663151),(1466,238052791263291),(1467,572024229194088508),(1468,279249567927812104),(1469,792320012116512374461324165161),(1470,1148548762098712766),(1471,25703202876),(1472,999917329072046230),(1473,4686035998008136097852),(1474,945824576877196547209141010476),(1475,1531292598890307652),(1476,77078208519436541124829391),(1477,572010484828921904),(1478,574474002033391397286920388742),(1479,9445872513349582594261),(1480,7674638251220450508936),(1481,999917878961037335),(1482,1026939476592181380),(1483,1040432681274720391),(1484,4685936895723636596744),(1485,77380661366797578859495590),(1486,9445881521098660233422),(1489,563017030140674077),(1490,1824027674583752780),(1491,1783495277937418316),(1492,1788082987385028612),(1493,9445881522747927675086),(1494,1148557009912316094),(1495,8523395679932774531204),(1496,4686022494356415168604),(1497,1720444885033402462),(1498,77380661434361466324443317),(1499,1148557009911996597),(1500,1040432681274720431),(1501,6493974569610130817159),(1502,15053002578593220976646),(1503,1585447395251576900),(1504,68727597301805),(1505,66526963810396),(1506,66526963794000),(1508,1603350193599430733),(1509,130307430326404),(1510,1612345298226241615),(1511,99143944944950097314693188),(1512,1396172513025081391),(1513,6287802010311564371225781291073540),(1516,1121522215793655977),(1517,1148538315999994054),(1518,881501563282706316697627066372),(1519,77380661420841873899577478),(1520,9408961004756541432034),(1521,131407076188294),(1522,1477236208819552264),(1523,1013431426489106636),(1525,9408961000907847622825),(1526,193520556818449),(1527,175930383761463),(1528,1139547610023649464),(1529,1148554809278398648),(1532,1603411766250586180),(1533,4612122919274464043068),(1534,140204511453359),(1535,1049447026616762533),(1536,8412544059460740776068),(1537,1711437685778645052),(1538,9187550532977523703905),(1539,3375225),(1540,1121526065091354820),(1541,100615448576132),(1542,12282159236),(1543,7969961830873688367239),(1544,9187519006128649724039),(1545,1121527164602982497),(1546,1153058409308528824),(1547,224855966539780),(1551,1860034480363323414),(1554,563003285842878486),(1555,14020966716625669029933),(1556,1711543788650594349),(1557,572025880273862718),(1558,1540278906820018231),(1560,544969643463712806),(1562,1126026915805282482),(1563,544986138151632964),(1564,1139527816062607517),(1565,12655038445049581330454),(1566,76170886956420411942076580),(1567,66525151657992),(1568,9445881514501254799550),(1569,1067452079008948356),(1571,9335178530960543547549),(1572,123709890871453),(1573,74960411403112717592346774),(1574,9335178538108174377117),(1575,972895731106570390),(1576,9408960992110882447510),(1577,118761551708365),(1578,279256165937201174),(1580,1612420065151172678),(1581,175926021529617),(1582,1720444884832075831),(1583,1153058409308528856),(1584,1148554809748234456),(1585,999917878962176135),(1586,130307430326444),(1587,999917878962151559),(1588,1121518367436087431),(1589,76775349875234927529214087),(1590,1040453574143393927),(1591,71637304344289428509073540),(1592,3210102802482377187369),(1594,1396185707164614678),(1595,1396185707164639254),(1596,9408970018003512787175),(1597,1819630175009447965),(1598,18790662161),(1599,1616862088905768998),(1600,1153060607593439420),(1601,1130525566757953671),(1602,3506297),(1603,120960776315027),(1604,16913375373),(1605,1040457421158686884),(1606,8302034751047790600349),(1607,1396185709312139317),(1608,138554371571901),(1609,999919528296767623),(1610,8560320698774942154884),(1611,1121523315305283753),(1612,53175367061161308051770947012514693126),(1613,4685968444013859700798),(1615,69521425955105635693084806),(1616,999919528296767638),(1617,1148518522240155798),(1618,1648386740299874343),(1619,1148557009912266936),(1620,15385134050509878370341),(1621,1477237308465381417),(1623,8523224525002509721750),(1624,10920963408737201324040),(1625,98967322140813),(1628,175930249560117),(1630,139654017433777),(1631,1837528577726980174),(1632,1153058409375604949),(1633,71335183677961894102401192),(1634,886453927976558133305177079814),(1635,1040457421293019305),(1636,4686036005155297280085),(1637,959366236768223379),(1638,9445881522748464226476),(1639,1860038328989499447),(1640,9445872513898734149806),(1641,16980091054),(1642,16980353077),(1643,8449626711987856973988),(1644,15385147558008279416877),(1645,16040902799),(1646,29319956398883712532529156),(1647,67706413686979588818468927),(1648,1603336999258464292),(1650,563017030140936221),(1651,68727597416477),(1652,828762948495523990),(1653,116010826244260),(1655,8449563661043385147557),(1656,12618144956902162350135),(1657,9335097462319832539309),(1658,136351858475049),(1659,1477240606530576454),(1660,27204004159657838140555282),(1661,1400689311288770615),(1662,1130525566690705558),(1664,1148554809278390456),(1665,1148554809748234424),(1666,14093884498193632993367),(1667,131406002446470),(1668,4058747622509366665298),(1670,1121523865061089449),(1673,1585336894333091927),(1674,1148554809681158351),(1679,1153061709319626942),(1680,1333122117302255623),(1681,1148557009174143198),(1682,1153058409375260841),(1684,1153060607526084765),(1685,3800484193329906098217),(1686,8560118009301034123397),(1687,188023401275411),(1688,7305658333200229924999),(1689,1396149423549374502),(1690,13209264929289064030255),(1692,1612349146651205719),(1693,1148557008368713906),(1695,115465033918169381509677135),(1697,1540287703248683030),(1699,1139511872942481555),(1700,15385147574503235821645),(1702,1783494178157273166),(1703,9408884439712303276198),(1704,9482775003198496850098),(1705,9664471121),(1708,9335178530961348853917),(1709,9408852905719624155286),(1710,9335079443514820132892),(1711,1720444884026613847),(1712,8302034716959037333646),(1713,38386900045993434027507756),(1714,139105066926284),(1715,123709689569425),(1718,124809335447748),(1719,193520556818509),(1720,1121522215793647785),(1721,126452360929359),(1722,30829305680793252013326340),(1724,307037240588872628475169177628),(1726,71939646596753318401589398),(1727,1071983720276615337),(1730,1819630175345106985),(1733,1067474069577007261),(1734,71939646596761015184359593),(1735,29017651170518961356374044),(1736,67103352950438941372235908),(1737,76170886956420412948971652),(1739,1783478785128718412),(1740,1648378493358686257),(1741,9445872500154973225117),(1742,3320796782121629925382),(1744,117661570228361),(1745,11437445230550093045801),(1748,27448221702),(1750,77379554490085665703985309),(1751,1697904892972613687),(1752,9187491977934352736390),(1753,27203708975712865310138412),(1756,1783455692431409196),(1757,15237582618667923464254),(1759,1711436585126027349),(1761,222105442885678),(1762,8191322751510926254246),(1763,162730942472228),(1764,544992185599803414),(1767,572017632325853239),(1770,4686036005155699957847),(1771,572025878461734967),(1772,11363649245956354228265),(1773,126457663250575),(1774,3099363781346674753542),(1776,1387177408666705956),(1777,1396149973305188390),(1778,14093884496543895789647),(1780,1531292599561445461),(1781,1540300898462031959),(1782,1333121018059104264),(1783,3320805789321354469380),(1785,1585447395251560456),(1786,13135667103081949831245),(1787,210015244632123),(1790,1711436585126060123),(1791,1711436585125765173),(1793,117661570228375),(1795,69827109027895),(1796,1585320400853270605),(1798,30829748429675369062522886),(1799,21476401212),(1800,1013431976379195575),(1801,222109872152620),(1802,9445872513898264248477),(1804,1612356293946564646),(1805,193522435891277),(1806,792375319181330021054232731685),(1807,1612345298024652847),(1808,1148519072331612183),(1812,13208364209364596613161),(1813,123625283092460846325055492),(1816,855785096552431751),(1817,222105577119788),(1818,9408915964910768808070),(1819,77078245408419437501218966),(1822,68727597416507),(1823,1022572023941617020918951239719),(1825,1040457421158785193),(1827,75264155684703895750516887),(1828,1387176309222187044),(1829,636378257774015576790543966358),(1830,1153061707440439475),(1831,1387164214124494893),(1832,10847144917140509089798),(1836,619039843558363570424115511442),(1837,1040432131183337622),(1838,990912325283455116),(1840,1139541013222342862),(1843,2324537475457372700676),(1845,77077581330138582339649705),(1846,141304224751712),(1848,139103322218702),(1850,6493961058811382956168),(1851,591805464999363113123472277638),(1854,945824577910272770929064509484),(1855,9445881522747860590773),(1856,222105442828317),(1860,1585320401457242129),(1861,2250741493062791380996),(1862,15348082927576656674823),(1863,591805464999363113123472277637),(1867,9408884439714383716527),(1870,1031429330310701221),(1871,1130507972356915350),(1872,131406002446487),(1873,6003843324099951761828301179502596),(1874,77379554490089513927573649),(1875,1819630179841441836),(1883,8117414157133615865989),(1885,9335083949870810767524),(1887,105015844151468),(1889,8560329707623531487365),(1890,125358352932996),(1891,9408681751339047633046),(1892,8377207150223629689048501349703702)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753263 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14cc29a8393121d 0x2a2c602490f82ca 0x2c3e11d82a89517 0x18843f289a30fc1) (w 0xc5e18b88949347 0x2e7e5ed8c9306b5 0x19625d0c0e70871 0x228202ec05d00aa)) (q (w 0xed41d88bc79172 0x16400c809897ab 0x10f41f684308033 0xb3e16786228133) (w 0x13c24f2c13b13c9 0x2f6e25f8bd7878e 0xf9606183e50801 0x2fa622980a919f1))) (q (q (w 0xa325fac3550869 0x2fd25fbc24901c2 0x2b6a5fac3ed01ca 0x126472e40f781ee) (w 0x381c0ee831895b7 0x1f2438282f51042 0x2e9c4114c198b86 0x28604380a09837)) (q (w 0x2bea60ec5e71739 0x7744104c21866e 0x334410c89749847 0xd42617c5e10c7a) (w 0x174396435181ca 0x109c3204c338166 0x311610c859a884f 0x315e01483950671)))) (q (q (q (w 0x13ea32bc0c10cad 0x12f424744fb873e 0xabc0f48ebe891f 0x209405e87fe98e7) (w 0x10742d18ade904b 0x2b7e49688a30846 0x15d632e879f0ae9 0x1de19980770735)) (q (w 0x90413082830cc9 0x324e10c82908ccb 0x156a64ec19314da 0xfd400685151a0e) (w 0xabc13f8260995b 0x97464a42af8482 0x2c28a82bd1122 0x2b41fa83f10b5a))) (q (q (w 0xabc6568558815b 0xd62056c515015a 0x156414883bb01c2 0x16dc15b800d0ab6) (w 0x199428a8241015a 0x2b42db82b90566 0x992056c2410a2a 0xabe0b4853303ea)) (q (w 0xabc0eb80dd1939 0x2b61208515015a 0x1241a98c9d0b35 0x9040cb855b0ab2) (w 0xaf6056800f0a2a 0xfc64298081110d 0x26040c982a514d9 0xaf4004816d04ca))))) (q (q (q (q (w 0x75a152c2410a2a 0xabc132858505b6 0x5b429a8533066a 0x15645368197001e) (w 0xaf605682410a2a 0xc0405789810655 0xa9469d85e10b26 0xaf4120851519e6)) (q (w 0x25f46778532854b 0x16dc1fb83750b0a 0x2b4120851513ba 0x1454157432b854a) (w 0x299c2ad46658482 0x3c15e8515032e 0xcae332832b015a 0x14d429983350b09))) (q (q (w 0xa9428a832b02da 0x380c2ad42a58cca 0xa940c98595193a 0xa9615e82410a2a) (w 0x3c0b6895b001d 0x14542ac8197057b 0x3a195c2a5015a 0xabc180485382da)) (q (w 0x12464e829114ce 0x145415e81970ab6 0xcac15280ad0482 0xcae0338c3e854b) (w 0x1612448c35516c1 0xcd4132853305b6 0x29b628a800f1492 0x75c53688530a69)))) (q (q (q (w 0x9042ad81930cca 0x14541528891015a 0x16dc302858494db 0xcd4132837907e6) (w 0x3c0b685350a66 0x224405682410cca 0xa94536834f0a2a 0xfd455780b0815b)) (q (w 0xa961208355001e 0x15fc2bd83010bd5 0x14da302c375056e 0x178c1bc86051d3a) (w 0xa961ba82a48ccb 0xc1c4ee81690a6d 0xa941bc85eb0c0a 0xadc195831d0cca))) (q (q (w 0x3841fa82910b6e 0xcf41208515001e 0x206c1a783550aa2 0x2b42b0887f0ac6) (w 0x16dc1f98378854b 0xc1c180816b0afe 0xcac18e85371652 0x154419e82410a2a)) (q (w 0x158443f816d069e 0x5ae05685631036 0x15b460182bf04c9 0x1efc18e88ad0a6e) (w 0x5ac44185bf0656 0xcf412085151102 0x206c2b0887f02da 0x271a0b5c0ad0ac6)))))) (q (q (q (q (q (w 0xcd44aa466587e6 0x5ac332895586f2 0x90428a82a502da 0x5b44aa416b869e) (w 0x3d42678d60854b 0x2134395885a92ab 0x5ae056856102d6 0x2a7414880490d7d)) (q (w 0x1cae120816d02d2 0x17d472d80cb1555 0x9942b682bf1446 0x23dc403872b0a6e) (w 0xfe412085150a32 0x1efc45687c90d2a 0x27e41be87bd1146 0x1f1c4f88365063a))) (q (q (w 0x5ac00b88810b82 0x206c2a88067067a 0x2b42b0887f0ac6 0xe5c1bc48f790b6) (w 0x1166610846b08b2 0xcc4302872b0a6d 0x3846658291155e 0xfb42db8459001e)) (q (w 0x5ac47b8355069e 0x2b412085150aa2 0x12a427385ea82d7 0x11941f683310822) (w 0x2b0421c8465128e 0x16dc0b580e11996 0x116628a824107da 0x99430183971921)))) (q (q (q (w 0x1546610816d08d6 0xa441df86331889 0x3a40cb84390abe 0x154422c800e8c0b) (w 0x14541f685b70c0a 0x99222cc16b0482 0x324a2a8c16905c2 0x9040eb876d0326)) (q (w 0x2514440460582d6 0x206a395c46910fe 0x1f243a0c7050e82 0x23dc2e1887e91ef) (w 0x321c27f8501014a 0x13a431f86510e56 0x14dc17283090b22 0x7d40f481f300da))) (q (q (w 0x154413285eb057e 0x2b04232860502d2 0x158c2b082411996 0x1754006800b015a) (w 0x1db2036c51509d6 0x7ce15981d71536 0x2842036c0dd00d9 0xddc2cd44658bd2)) (q (w 0x179c413472b8bd6 0x3c0cb855f0e56 0xb7c0fa842f08d6 0x7440e9816904ca) (w 0x1b40b582410a2a 0xdd455d8c0a885f 0x16dc03686050bd6 0x2b42b085150482))))) (q (q (q (q (w 0x23de0b68c0a904f 0xacc15b82650522 0x1b40b58465104e 0xade28a82410b6e) (w 0xacc413c85304c9 0xadc2a781970eda 0x1b40b580ad085e 0xace28a82410b6e)) (q (w 0xb941bc84a90821 0x15443b681d70b2a 0x5ac15985e30bca 0xace28a82410b6e) (w 0xacc4ae81f304c1 0x5ac12085150b6e 0x47c09e8dac83e7 0x12ac1c78413088e))) (q (q (w 0xbac3258c911912 0x47c75d8378823f 0xfbc172825d0a6e 0x47c47b8264823f) (w 0x75c2c98a9b0b2a 0x90428a876d0c0a 0x11640b580ad0ac2 0x21fa08fc1f300da)) (q (w 0x73a0f9c0ad0ac2 0x236467380ef0442 0x170c3e48705100e 0x15b44408c031036) (w 0x99429b82bf05b2 0x22b419882a10a2a 0x216c00b85c30f7e 0x11642b1816d04d2)))) (q (q (q (w 0x1b4120849b001e 0x5a466b42a1815a 0x7cc54e82a08567 0x145419882b3023e) (w 0xde450c8c4483e7 0x220c61588808543 0xadc00b885a856f 0xbb4150859110fe)) (q (w 0x157c2c381f30482 0x11640b58515032e 0x90424d80ad0ac2 0x164450c83788543) (w 0x15f416d811e856f 0x5b42358abb04ca 0x14540f982a1001e 0x1b405685610482))) (q (q (w 0x3c0748a9080db 0x220a08fc241152e 0x161c1768c2b1946 0x90428a855f0522) (w 0x121c5a241f382d6 0x288c34d88070cba 0x88400882650392 0x2594007814303b6)) (q (w 0x5d40c981970356 0xa860338241049e 0xa84594828103e5 0x20442d82410a32) (w 0x1efc45687c90d6e 0x206c036884d0b82 0x220408f80ad0ac6 0x1b4426808110b6))))))) (q (q (q (q (q (q (w 0x17ac2698448823f 0x10e422f80b10572 0x3841fa8a570b6e 0x2134040885b023e) (w 0x2b42b082410a2a 0x158443f806d02d6 0x6cc42d40b1815a 0x39c0f9c84d023f)) (q (w 0xaca140c0b100da 0x18141bc82e10722 0x11242f284f909a2 0xfd452b85b70872) (w 0x1b414081f30cca 0x2c4056856102d6 0xa42150c5150482 0x3c0cb855f188a))) (q (q (w 0xa040f98665054a 0x904058816b00da 0x1842159c2a10a2a 0x2a7215cc60d09fa) (w 0xa444c082b90afa 0x16b4120854f0b2a 0xacc26884370872 0x1b4058828103e6)) (q (w 0x27a15cc0ad02d6 0x209a175c08d07a6 0x157c0c981971302 0x2c40b582b90723) (w 0xae615085150482 0xae42248b3f0721 0x1b414081f30566 0x2c4056856102d6)))) (q (q (q (w 0xace15085150482 0x65c2af86370521 0x199427182a5001e 0x5ac036828103e6) (w 0xa8428a82410162 0x154418042a18566 0xa8421b84490f82 0x2c414081f30566)) (q (w 0x2b42b0816b00da 0xc24726406d8482 0x12741cd84ff1946 0x10e431b8c4a815b) (w 0x279c056844707da 0x14dc65981970abe 0x2b6663806d0a2a 0x2c62db86350521))) (q (q (w 0x38c1bc82e50159 0x24c46ad40ad801e 0x2b42228449053e 0x279c663806d01c6) (w 0xa22056c00f032e 0x75c1808247053e 0x157c2c980ad0afe 0x1b428a8cc713ce)) (q (w 0x2b60078379032e 0x75a0b5c2e50a61 0x322c74b815f1d8e 0xa7c47442818ac6) (w 0x1b422282e50502 0xa860cb83550092 0x2c42d7827b14c1 0x15845f083f7182a))))) (q (q (q (q (w 0x145415084410c8e 0x2b40248355032e 0x310c604427b801e 0xbf4150c2e50d72) (w 0x1b413d84470886 0x3c056804906aa 0x9ee4d6884c815b 0x15fc60442a580da)) (q (w 0xa445328301053e 0x1b415282e5102e 0x1240568379032e 0xb9414042b3801e) (w 0x14cc0af8e6a8573 0xa040588393048e 0xfdc6bf85630a2a 0xd5402482b30572))) (q (q (w 0xa060078379032e 0xb940b58c6f0d71 0x3022159c5610a2a 0x17aa15cc399072a) (w 0x25821c8ca6703aa 0x18840ff83ab089a 0x1f2438283130c46 0x1f6c1c387bd1192)) (q (w 0x22b41668ab30bae 0x8a446c43998f7e 0x7f41c0877c885f 0x2d1418d83150bf6) (w 0x1bb432944459852 0x111e3de88a30f92 0x116605d80c70cb1 0x17d40c4838712bd)))) (q (q (q (w 0x17dc22685d714ee 0x22b43e487050bae 0x16f43de88c90f7e 0x6266158a830756) (w 0x117e2d585e91cd5 0x2342235c5a70d09 0x13d2243caad194a 0x13fe6b784f316be)) (q (w 0x14c61398e5104e9 0x353405b80c30cb1 0x167462c86408a9f 0x20a450145e38baa) (w 0x77c2fa45e59b32 0x33da302c2d10626 0x22b40f089c30702 0x16ec3e389f10f7e))) (q (q (w 0xc4c46b8ab283c3 0x9da31ac2f505a6 0x18de1f080d50cce 0x3842329c5631d85) (w 0x92c07b466789aa 0x92e3248b8e81ef 0x29e2342c3f31551 0x135c5c4476d87da)) (q (w 0x214e2718bd4904f 0x25ca46bc6431769 0xd3c4c248d989d2 0x24c62718bc691ef) (w 0x2782232c5ab08c9 0x178425749478a2a 0x257e19f8b34895f 0x35e24b9c2291465)))))) (q (q (q (q (q (w 0xbcc388437f86fe 0x250606889408e23 0x43205cc0670171 0x89a4c2cc891b16) (w 0x58c4bd422785a2 0x2a524bdc5151c86 0x11342fb49c783a2 0x6cc42449e18bb2)) (q (w 0x1745704a0390ae 0x286625f8ba706e2 0x36a2519c3cb1c11 0x148a52bcae100aa) (w 0xb8c089452383b6 0x11045494a61894e 0xbd44d14a6d8942 0x2a462698c6294f3))) (q (q (w 0x2a5617a8b7f18b9 0xc6254dc299192d 0x28265b78d851412 0x168413586050551) (w 0x212a135c23d0476 0x1412554c1b3002e 0x327a556c3d309a2 0x2abe2d683731906)) (q (w 0x9da1d2c3a51671 0x9ae17a827304d6 0x2aee1d183a11765 0x311a560cd6d0a69) (w 0x8242a44b35934e 0xac41b242018402 0x214c285420986ce 0x2ce633388408563)))) (q (q (q (w 0x3540338ccf04ad 0x36741b2425785ea 0x2d862c989dc96bf 0x29ea188c3110411) (w 0x24b44534b7f86b2 0x229e3e487bd0dda 0x2a457782ab0e5d 0x1a6c32e84250476)) (q (w 0x2d3c00d81e317ba 0x2a644e8511126a 0x78e07a849508cd 0xaae37687051c39) (w 0x12562d8856115c9 0x2b941b980091b25 0x18f25c4c51514f6 0x174a5c7c5e709c2))) (q (q (w 0xc42234bb5852a 0x6d404784228063 0xd0c25e88a31b76 0x1c1462d408f980e) (w 0x111e120828c836b 0x7ba02cc0590455 0x1c14376899d1052 0x381c60c87c901a2)) (q (w 0x3a2a5eac5c3178f 0x1ec46cc4c3f8182 0x37dc5b281870d56 0x61e37a82a71a66) (w 0x30ac1628b650bc9 0x23243e486ed0bae 0x77417a85c30f7a 0x7743de88c9030e))))) (q (q (q (q (w 0x20a460c80d1187e 0x1bb45778705133a 0x381c2e187c905ea 0x12b457d418797aa) (w 0x2dbc15489648bcb 0x30fe6d48bbc9833 0x2f2424185a313f9 0x312e25e87709887)) (q (w 0x1b4c02e809106cd 0x2462c787a90f56 0x1d2a3d4c31d0655 0x71a3a5c56f0906) (w 0x1c1a0e3c3211442 0x12f46eb4707867e 0xb1411d8c549443 0x1c9606a872498b3))) (q (q (w 0x2be645488a315f1 0x104a62dc4b51bad 0x4f42864c6f8666 0x322e53886c08a1b) (w 0x2f7a649c64d0b99 0xfb45ca4bdf8b8e 0x6d60da8780992b 0x2e143be8b750fc9)) (q (w 0x89450e876496eb 0x24044d94a1d85a2 0x26cc4808c4a992f 0x51e0a387909203) (w 0xdc2652c7791465 0x10a46634cad94ae 0xcfc4b8414f829e 0x2dd65ba8cb3878e)))) (q (q (q (w 0x283a652cb431949 0x2b4a507c3c70682 0xf9c4df4cb5868e 0x13bc5424cb7896e) (w 0x305c331805d047e 0xdc42bb8dbe9977 0x7946014ccb8f4a 0x177422689da99a3)) (q (w 0x338e74f864099af 0xda438d839f0699 0x1c6e0758da906ca 0x26c60eb89dd1361) (w 0x155621c85550c81 0x13da676c5e10ca1 0x12041698cef888a 0x7ec0ff854899ef))) (q (q (w 0x1ef449682011256 0x5d467145498b86 0x151e2a185470b0e 0x11f427883810be5) (w 0x338e179865c89e3 0x5f42bc8b9304ed 0x15e63e486ed05ea 0x376a5c9c3771839)) (q (w 0xe0c50543bd877a 0x282e2398b028707 0x1b1260ec5e70c79 0x1b162ef823b05f2) (w 0x359a235c46b11e9 0x315247ac7bb05ba 0x230661d84bd1182 0xaae33782ab1325)))))))) (q (q (q (q (q (q (q (w 0x31ba67cc3af10d9 0x1eb44154cff893a 0x8f611e8b0e8f5b 0x204a587c4dd1725) (w 0x167c4d44d0793aa 0x6aa4d4c4bd11ba 0x1bb435b814b01d6 0x1f2417c80cd01a2)) (q (w 0x5f42e08c3112c6 0x78e26781e28297 0x162c0c08d350415 0x7b2101c2fb0406) (w 0x263c32041ed802e 0xbe626e8ca08417 0x3a2217dc1ed1101 0x300a4b1c3711b2e))) (q (q (w 0x35bc0d14185830a 0x263e55488588347 0x1ae429983310b09 0x2aa60b785610a2a) (w 0xce4299816d1985 0xd641b9897d0b0a 0x15642ab81d1032a 0x4da618c5150c32)) (q (w 0x31146d8821b0092 0x25ea10dc3bb14ce 0x370c294497b8ac2 0xe5c60445299366) (w 0x14542028991066e 0x3144268d0b8ac2 0x2132687c06d1056 0x116c09c4d11818a)))) (q (q (q (w 0x304402280490502 0x343c15284eb001e 0x3014313862f0c5a 0x193468a85610a2a) (w 0x3a22dc4ed18be 0x343e28a84eb1a16 0xa8217ece4705f9 0x13ac39585e71a2a)) (q (w 0x2aa40e981d10a2a 0x172460e42a180da 0xc2447484e189c2 0xd4c0248a67015a) (w 0xa8400781971822 0xbf42218aa903a2 0x145460284ed00da 0x330a056c45b0ac2))) (q (q (w 0x41c21c42a18b0a 0xdcc2cd80b10c66 0xfd464e85b71b26 0x2244590800f0492) (w 0x145460280ad087a 0x18f2056c45b0ac2 0x3442058c28b0b92 0x1b4415845b087a)) (q (w 0x2a9c0d382e8820f 0x206c3f982cd00ce 0x1ae40b281431102 0xcd40ba806d1056) (w 0x241b983590ab6 0x2b408385150ac2 0x46c09080b0834f 0x16d40d380a5013e))))) (q (q (q (q (w 0x26c44ee83011562 0xd642ad8a7b0326 0x15fc0b28023020e 0xcd402d8c090d72) (w 0x158428a83730572 0x2b4004845b09da 0x41e1da83d68163 0x145405889911a21)) (q (w 0x1b441580ad0ac2 0x2c674b89b0815b 0x331c17e814f0df5 0x145414b81911ae2) (w 0xa9441e411b8ac2 0x53e202800e8243 0x330c2fe860709d6 0xfb447b859b03a2))) (q (q (w 0x46c21e89d51122 0x64e28a856100da 0x2b40d3c5f110b5 0x285c0c942a580da) (w 0x14546028121054a 0x2b641e80ad0ac2 0x292412483f51869 0x4862b085151122)) (q (w 0x5bc1b9800916fd 0x302435c897d03e2 0x9ea0c9c5610a2a 0x1ae40f8816f0dd2) (w 0x19f2152c06d1812 0xa4215cc649087e 0x1932202c5b5085a 0xde222dc665065e)))) (q (q (q (w 0x39b42f54335866a 0xe4c2db8cc303a6 0xcd4007833907ea 0x29cc13e845b05ca) (w 0xa94036889118be 0xd3c5f0855901ce 0x6dc28a85610aae 0x2b3c3138a6688b7)) (q (w 0x14cc661812103a2 0x317c03685610a2a 0xe4c4fb83788243 0x116c0db8b3f0242) (w 0x20f405682a501ce 0x16dc05781388243 0x9fc1df83c11a1e 0x166c3958c1104fa))) (q (q (w 0x7440e98a67128e 0x145432482a1015f 0x317c036856114e6 0x21542f8864c84ff) (w 0x9fe1c9827e854b 0x192413f80af1985 0x29cc62f8515054a 0x317c446806d0ac2)) (q (w 0xa0c75089e6815f 0x64a057ca73015e 0x342c1ba83f70162 0x2c2b0851512fa) (w 0x1b460481f102de 0x192442a40b18d72 0x2c6c9416f8be2 0x17ac2db8d0f07ee)))))) (q (q (q (q (q (w 0xdcc1bb82a103a6 0x2f840cb827d06b2 0x2c405785590aae 0x145462f8a7302de) (w 0x9ea005c06d0ac2 0x48400588650882 0x2e41e806d015a 0x2a056c13d0219)) (q (w 0xbf2005c83d0236 0x2be2d987610852 0xa5c725862f0512 0x15946928d0d0322) (w 0xa24057828e8163 0x15946868191052e 0xefc0c88dc4815f 0x2bc10c8a67188a))) (q (q (w 0x193208dc2970162 0x48632688db034e 0x31cc12f81e71539 0x86453387610b66) (w 0x159414b80af0162 0x49408787f882df 0x31cc14b85b3195e 0x343427e8501015e)) (q (w 0x110442685651a4a 0x5bc087c5651a1a 0x1d8469282970242 0x2c4057821914ce) (w 0x1afa08dc11b0aca 0x46c69681c5007a 0x1d842d98caf0322 0x2c4057821914ce)))) (q (q (q (w 0x2092058c2970aca 0x42c087864d0be2 0x2a74532802112ba 0x374092811d0386) (w 0x2bc2148d2518e6 0x862b282971a1a 0xa5c0108d2d0d7d 0xc2402485650322)) (q (w 0x246c2ac8d7d116a 0xa5c0c880af0162 0x26f421140218aca 0x2c60c68d4e815f) (w 0x30405a87cb1975 0x86010883c821f 0x46e2c8834f1261 0x5041ea84a50e45))) (q (q (w 0x10dc2d880468243 0x4961a784d11296 0x30020b7c2d10759 0x110450d84a11656) (w 0x2e5a0c9c241052a 0x21320d3c241052a 0x70e41580c50f4e 0x363a0f8c4a11391)) (q (w 0x37b45598cd716a6 0x1acc3c687d91a7e 0x1b7433788a31192 0x1cec751427d8dae) (w 0xc743a186af1d1a 0x378406080b50826 0xfe40a6888304fa 0x216c05e83df059a))))) (q (q (q (q (w 0x14ec469806707da 0x7c42d6844109da 0x1fd42348a1484fb 0x11040f8840c84ff) (w 0x70c440827b04fa 0x70e437882b1036 0x5d40f8caa71695 0x293c065828905d6)) (q (w 0x26bc3358745157a 0x19c4e3819f1436 0xf6c0d3800f148e 0x90422089d30326) (w 0x64e40d81c3052a 0x2fc4038bb913a1 0x21340e182950482 0x20f4010800b0326))) (q (q (w 0x167c6728b028327 0x1a5446e8013112e 0x1ddc45183e90f02 0x2204447805309e6) (w 0x69e1838a74833f 0x22b4381878119ed 0x27ac34686930d2a 0x3094240819f0976)) (q (w 0x201a0cfc8651102 0x93c0cf81c38e92 0xa541208e21034e 0x206c4328bb70006) (w 0x206c0018864834f 0x175c67281c284fb 0x220c120829510ca 0x6cc037884c8387)))) (q (q (q (w 0x22045dc81c28507 0x220c13e84bd0506 0x219414a8241034e 0x22c42368b74834f) (w 0x12f42eb8b831202 0x1cb408783708387 0x13d46b7846d078e 0x1a341fd410f89e6)) (q (w 0x2204166827f189e 0x2f440384ad122e 0xfb421e886f081a 0x371c2d287b88507) (w 0x376423687070e76 0x28544b589831bc2 0x1bfc3808919113a 0x73a14ac067029a))) (q (q (w 0x37ba150c6db1bc2 0x1a4c38389eb0182 0x1b7c236847d1342 0x73c6f08b450dba) (w 0x32e411082a10faa 0x1e440e182950636 0x13444082cd00ce 0x53413d828310b6)) (q (w 0x219440d81a71056 0x20f4010800b10de 0x139421c400b8326 0xc4154021869e) (w 0x13fc6f98ba48327 0x2dc5388c18834f 0x22045a28c290186 0x1a3445683450366))))))) (q (q (q (q (q (q (w 0x1a4c38186910d66 0xa0e32485cc84f7 0x18603082290361 0x14214ac24504c9) (w 0x12dc3e642a183b6 0xd3c2728098854b 0xfb421e840a8133 0x23f45468bea85d7)) (q (w 0x2ff411687ea85fb 0x23f422f818d0162 0xf562b282fd02b6 0xf521fdcc790c81) (w 0x245c63743d58532 0xa8418d442986f2 0x246434986fd04aa 0x2d437286eb1152))) (q (q (w 0x17da12ac2cd0182 0x2aac1d687db197e 0x76c25d88ad1146 0x6c444f868d0d16) (w 0xcc01d80ed0db2 0xbbc12a82751aea 0x354166893f05e6 0x220406080b5046a)) (q (w 0x13429d800b033a 0x13a41fd4033849e 0x45c08841b18b22 0x446255807f0226) (w 0x8aa08bc2dd06f1 0x197454386c7079e 0xbbc17986950f02 0x2c3498703062a)))) (q (q (q (w 0x1c0c6134255833a 0xb443468693115a 0x17ec457847e8543 0x3b402e872d0ae6) (w 0xb4424080b30542 0x89c5258c7c87f7 0x116c1ea87f288b7 0x10544af83fb100e)) (q (w 0x20ac00580d5184a 0x116e1778c5887ab 0xcf423e84b5015d 0xc2c22f877d0c82) (w 0x56c0fc85930162 0xa642b282fd11fa 0x2c600580d5184a 0x67418d825500a1))) (q (q (w 0x95600580d508b6 0x23bc32c8ab901d9 0x1c0c39288a30d1e 0x2cc12a86fd0e02) (w 0x2c06a82d30176 0x954058880684ab 0x3541ea845b12be 0x1d4c440882b0016)) (q (w 0x220c2b280331056 0x1454487897a8067 0x7ec04940b18aca 0x9cc11e82768127) (w 0x7442cd861884ab 0xf562c88c4085fb 0xaca22fcabf1055 0x74c12682b706ea))))) (q (q (q (q (w 0x9365fe8a2283a7 0x16d45f085911285 0x266c6a842b38b66 0x1f4435c44a58b26) (w 0x8d40a6862a89fb 0x2b0c15f8a1e8b37 0x65450845f188f2 0x17f63218c2e8bf7)) (q (w 0x4d6045830b0269 0x4d451e8a2314f9 0x1e451e40f181e2 0x9aa315c1350216) (w 0x1f3c376826b8186 0x30b457c875d0dfa 0x18be1f082f501aa 0x1fa2319c0c304a9))) (q (q (w 0x2a52332c2f5117e 0x175c403866b85a6 0x1b5e17a89a88cfb 0xe9a36cc2d3100d) (w 0x230c2ab43a7939a 0x103420985b107de 0x205463888548db7 0x220c230891e8dbb)) (q (w 0xeec36e8c0517be 0xd6418e83370772 0x16c41f6841319d6 0x103459585ad07be) (w 0x2a6c005833d001e 0x84c0cc43b9990e 0x11862c8863b0abe 0x35425e8c3b083d)))) (q (q (q (w 0x219440d86df8006 0x171c1bc84611106 0x104c6758ae50666 0xf7c2d883ef092a) (w 0x9a42068b2b0b5a 0x3c1dc8a9b0016 0x35446543b9990e 0x1b7c409856b050a)) (q (w 0x9a41ef83ed10ca 0x2c44185611536 0xee40048b95050b 0x245ca44618ac2) (w 0x17ea24ac5610772 0xb6651182df05b2 0x2ffc08881190c79 0xcec1ca82d904ca))) (q (q (w 0x28ba08cc0090826 0x315403380bb047a 0xc06a86d9100e 0x8f42428806847b) (w 0x201c4af83fa847b 0x3544408c25047a 0x247a11ec81b0006 0x46411ec23d00de)) (q (w 0x16b42da83ed10ca 0x2a6c0058461092a 0x4662b083b9005e 0xb6654d823d0015) (w 0xfee5ca85b51801 0x2454d81190b8e 0x2e5208cc5610772 0xee400481190b62)))))) (q (q (q (q (q (w 0x36cc11141198ac2 0x1f9c22d895f184a 0x7c2111c0d5103e 0x76404f822300ce) (w 0x288c132817303ce 0xdec0ba81950086 0xcec1ca855b11e6 0x104c36d85b50b62)) (q (w 0x1bc06a82d9172a 0x2a6c0058865123e 0x4641dc802f0012 0x14ba0f8c3b917ea) (w 0x193416d86110b6a 0xcc415782b703ae 0x10342d685b50826 0x145440789e7032a))) (q (q (w 0xee408c85cd03e2 0x7c617284128233 0x27c07680670445 0x9940b981e703b2) (w 0x164c32641e781aa 0x156416c81e71446 0x104022802f0b9a 0xe2c1bd85b10096)) (q (w 0x242da8379072a 0x30b43ae869500de 0x7c418e86dd123e 0xee41aa835307de) (w 0x2a6c1ef8119067a 0x23ec31d42238016 0x171c11e828503ce 0x1d7434a82230a9a)))) (q (q (q (w 0x300448f806f185a 0xc741c583950dba 0xbc0048a9b0016 0xd540208045067a) (w 0xdec1ef85b50b5a 0xd4c1f781f106f2 0x103420983b90232 0xb941f7840c8233)) (q (w 0x321c28a82bd06a6 0x1ffa0f3c5610826 0x19920f8c5d70cd6 0x4f404181f101aa) (w 0x10342da82af0462 0xed42c381750a0a 0x279c63583771676 0x220c0f38a7b101e))) (q (q (w 0x23cc1418c611102 0xaf42098331151e 0x321c00585150ac2 0x1f92041c1191536) (w 0x99415f8c5d0e82 0x32f40e8809f02e6 0x12c2ac88930b0e 0x171c4798a7b008a)) (q (w 0x143400488830016 0xcec1b9838b072a 0x2e5420985b50b62 0x220444185d70106) (w 0x2408c8a9b0f4e 0x12d46eb885a808b 0x2204005850317ea 0x220c41581190f4e))))) (q (q (q (q (w 0x1c1432a88068097 0x79e33882f50fca 0x206c42d80670ab9 0x175c1698a950b0e) (w 0x32540f8c80705ea 0x20c005804b0b8e 0x46454d87a71102 0x20ac02280091106)) (q (w 0x140c2e381f0808b 0x3b14209404b8016 0x20c004804503e3 0x4f44e340459056) (w 0x157c2e381990a0e 0xec41d983b50aae 0x2c4158a9b04d2 0x31741c389608333))) (q (q (w 0x22ec45689d713c2 0x1ac437e86ff1192 0x7e417a85d7062a 0x88e1ce82bf1446) (w 0x3541118c5b0095 0x220454d800b0a76 0xde40cc888310b6 0xfbc1f68cff04ca)) (q (w 0x103459585b50b62 0x1e9c6438045001e 0x1032022c82b0232 0x140a025c119104e) (w 0x464323808303e2 0xde20ccc11909b6 0x66420683ef19fe 0x20ac08c80450096)))) (q (q (q (w 0x10345958cea808b 0x20c02283fb0097 0x2b5a022c82b1536 0x128436c4083880e) (w 0x2a08cc49f1102 0x220c23481190d62 0x46624f88810c8e 0x161c2c8867d1105)) (q (w 0x201a0ccc8810016 0xf4c0f8caa70c6a 0x99415f89508447 0x14b417685af0baa) (w 0x220441383d50c72 0x7c20ccc1990b9a 0x206c111850b027e 0x2a6c00581991106))) (q (q (w 0x79c44141999102 0x2c0cc84b509ae 0x127c44084a108d2 0x127424883790232) (w 0x66648f88548233 0x1854326860915ad 0x79e2e985d10232 0x201c00180d5033d)) (q (w 0x11408c800b10ca 0x206c653882b14e6 0x6620cfc82b1536 0x19340f3806f07da) (w 0x46454d819f1106 0x20ac2e88a73008a 0x31ec61286ee833f 0x1e0444088071be6))))))))) (q (q (q (q (q (q (q (q (w 0x1a4c34a89a10e06 0x354076895f0d22 0x2c43280670006 0x2641bc41e79036) (w 0x1bc24b84a90332 0x1be54d811903ce 0x30d20f3c11910c9 0x3024299840704b2)) (q (w 0x158428a85ff0c0e 0xfbc1cb816a83e3 0x5a412c84a5056e 0x27bc076416b8a2a) (w 0x216c03382d301aa 0x15b40058881100e 0x1454234816b0a66 0x5ae60981f10ac2))) (q (q (w 0xfb400782451869 0x18b4313816b18d2 0x193425981e71826 0x317c0f88d0b0232) (w 0x67c54d881b00de 0xb92037c82b008a 0x317c4be864d1a2a 0x9920b5c5150ac2)) (q (w 0x2e54207802b049a 0x16445f085ab0b62 0x67e2e6864d0566 0xac04187190499) (w 0xde40cf85c707f6 0x12ac3268a9b02d6 0xae08c84ad0932 0x16b42da8bfd0e91)))) (q (q (q (w 0x171c326802b081e 0x12ac0b58379033e 0xae08c84ad0932 0x994082810908c5) (w 0x2ff42d685af0a5a 0x12ac0b58379033e 0x20e08c84ad0932 0x22e42d7852d04c9)) (q (w 0x20c51184e90c72 0xde40158591033e 0x12b424c84ab02d6 0x35436b402b8232) (w 0x2c0cc88650107 0xde401588830132 0x12b424c84ab02d6 0x114234811900de))) (q (q (w 0x206a015c82b1536 0x20aa022c4150006 0x1584037c41504fa 0x1172082c82b1536) (w 0xe34076410980ce 0x11e4437811993fa 0x3540d9888107c2 0x206c432884d00ce)) (q (w 0x2a6c00581050332 0x4162b0802b1056 0xd1432c8d4d0231 0x30c05b88a5067e) (w 0xf8443783250233 0x3542b081b31102 0xac42680670016 0x201c6248a9282d7))))) (q (q (q (q (w 0x191c08d884d017e 0xde41c7850c8237 0x129c30985ad1296 0x192415c82e3189a) (w 0x1c044b5871a8333 0x1fcc4b9899d01a2 0x9aa0cfc2f5154e 0x1c7c38286ed115a)) (q (w 0xcf406583650e4e 0x19c2658a511942 0x2ab4090837883cf 0x1bb431941218282) (w 0x10dc20080cb0ea2 0x252c1a784d107be 0x4842348c490bf2 0x22042eb819f03ce))) (q (q (w 0xc9405f88070332 0x2c44182f50a76 0x486426885b10de 0x5ac2b0885b0236) (w 0x206c082882b0056 0x364a082c82b1536 0x46e28a8c311d1e 0x27ac345827b183d)) (q (w 0x216c23c83e101aa 0x206c0058865109a 0xac440882b1536 0x21320a0c02b03e6) (w 0x1d2c3a7416b8056 0xcf41a28b8910de 0x259c6eb84c10c5e 0x2a6c40d800b04d2)))) (q (q (q (w 0x20ac63088830bae 0x4140a082831102 0x216c0b583e10056 0x5ae02384368283) (w 0x6660b683350d71 0x67e68a82f9175e 0x1a444d08d5306c5 0x2e4451b886501da)) (q (w 0x32240f5831d004a 0x91429986b9001e 0x10b42528d5102d2 0x67c19e83550196) (w 0x2f8402d862d02d6 0x9a454d86471a2a 0x16e28a85cd0016 0x30d44a483910c31))) (q (q (w 0x3c6c8824507ea 0x4942e6832f0332 0x2a3c54d800b04d2 0x75430c416b8a2a) (w 0xdd461a83910bd6 0x14540078d93048a 0x67e00582691712 0x14cc1ba82fd0b09)) (q (w 0x10b40cf816d0332 0x2e240928a8f02d6 0x9a428a805b0c9a 0x16e2e68a9b0016) (w 0x2a6c40d84150241 0x114432805b18c2 0x4140a08a9b00b6 0x1ba02dc82b0056)))))) (q (q (q (q (q (w 0x173432481411536 0x1be082805b1056 0x28641b883c71935 0x2dea090cae914ae) (w 0x25fc3128319044a 0x1a2c34988c90e06 0x334090412585ea 0x48617a812513d6)) (q (w 0xc544d9897f15c5 0x2fc38288c90632 0x48451987810eee 0x17b46098587109a) (w 0x2c17a802b00de 0x41402d88e51106 0x16c2e6864910ca 0x20ac54d881b020a))) (q (q (w 0x16e1d582ba8057 0x1be2b0851509f9 0x30d45b083911711 0xfdc037816904b2) (w 0x39dc006811b06ea 0x9a42b085150532 0x97430941058016 0x46e4cf857b0946)) (q (w 0x2bfc30785951ac9 0x124c3018e58824b 0x302412c825d024a 0x33cc08d83390d72) (w 0x39dc0068009020a 0x158428a800b04d2 0x7cc61841058532 0x9a414c85c9020a)))) (q (q (q (w 0x110c2b0882b0016 0x86c61841058056 0x140427c80b11712 0x41460a8d030c92) (w 0x20ac00582690886 0xaa058c5610056 0x2c60588105836e 0x2bbc51280c30dc1)) (q (w 0x1bb434a86a31366 0xaa08dc2f50e0a 0x462092c1050886 0xf8406a811980ce) (w 0x153c4fe4141864a 0x5ae1a2833f07c2 0x50429885a517b9 0x30c538869f0d52))) (q (q (w 0xd1419280d50a76 0x1d343c687510dda 0x31720a0c00b02d6 0x175c6eb84c312c2) (w 0x23f468181f91106 0x206c2c085650532 0x2804415800b0a76 0x2d0c4d087e31bd2)) (q (w 0x1d543ac89b511da 0xf8406a81410842 0x50642d800b064a 0x50408fc11f1101) (w 0x414058812510de 0x138c4ba40b1909a 0x169455241058b22 0x2192092c27304aa))))) (q (q (q (q (w 0x2c601580b10882 0x220a0a0cd5309ed 0x107c25a84bd0c7a 0x35405885ad07be) (w 0xbcc092416b8016 0x116c6f68c250efa 0x257c440881b10de 0x26843c08df3024b)) (q (w 0x1a5444e88a90d66 0x3b4346868b0d22 0x2c460a800b01aa 0x35428941999456) (w 0xdec092419f8016 0x2274359837905ca 0x10443468691171e 0x206c48b806713d6))) (q (q (w 0x27344418a8b0b22 0x5ac454800b01aa 0x6642e5819f1146 0xac20a8443160a) (w 0x49641580b109da 0x1c0c1bd86ef1411 0x6c416e869306f2 0x309422d881b13d6)) (q (w 0x273444180d512be 0x2c427684430016 0x105401581250b8a 0x4942e48c391102) (w 0xac20a84431056 0x35428980b109da 0x172458241258016 0x1854326416b9872)))) (q (q (q (w 0x5ac2b289250066 0x2c427684150886 0x496092882b0056 0x295c5128bbd06c5) (w 0x1e043bd869512d6 0xdac51983cb063e 0x304c2c3884d0242 0x14ec40d800300ce)) (q (w 0x5ac058800b1056 0x31720ccc02b1056 0x4842eb8a3311be 0x10f42c38881109a) (w 0x20ac001885b1826 0x486058800b0056 0x67e09281991036 0x190c1ee8d2906f1))) (q (q (w 0x99c27083788363 0x288c51e816900de 0xc6098d150b26 0x2c4015882b1036) (w 0xe0cf8883024a 0x3a0cfc2e30c99 0x368432683551a8e 0x164c696855b038a)) (q (w 0x23f40c682110b2a 0x9842c9819e836f 0x13b40db85b311fa 0x159441589250532) (w 0x216a0cfc0b10006 0x3634171864d084e 0x23f44ae826103aa 0x67c60285ab0b66))))))) (q (q (q (q (q (q (w 0x49405884ed0056 0x159441589250532 0x86447e40038006 0xb8c185864c824b) (w 0x30142d988fd04c2 0x159414c8925024a 0xc05884ed1056 0x20ac0228442824b)) (q (w 0x49405884ed0056 0x247c515855c808b 0x20ac6098045087a 0xc17680b10056) (w 0xde20cfc00b024a 0x44618182dd0222 0x247c6e788830b22 0x2c40158045087a))) (q (q (w 0x288c2c3800b024a 0x6de41580030432 0x20ac10c8a230221 0x4460cf80030b22) (w 0x4ec3f981b50281 0xde40fb80f50216 0xc0c0b4806f0a66 0x6c4440884d08f2)) (q (w 0x288c09282ed1036 0xc28a85910432 0x444415819f036e 0x1934683406f8162) (w 0x3540cc81211712 0x4c409d8a37145e 0xf041df804702ea 0x31145338893056a)))) (q (q (q (w 0x14540378883061a 0x13b40cf8219036e 0x49400182ed0162 0x2202023c00b04d2) (w 0x1be06a84bd0ece 0x333c19e84b51735 0x28bc345817515f2 0x206c03380d513d6)) (q (w 0x5ac48f806f1106 0x171402281b7087a 0xac41580470ac2 0x49400182ed0162) (w 0xa9437740038016 0x1e044038c7b08fe 0x1a4c34a88a30e06 0x19c4f58b010d16))) (q (q (w 0x2c06a80b10006 0x12dc2378126808b 0x216c022881a808f 0x1be2c0884c808b) (w 0x114015843d0006 0xe9c37e80fe808b 0x201c42d82f5139a 0x42e21e806e81eb)) (q (w 0x1142b2888301ea 0xac00580b10006 0xcc085885a81eb 0xc02280f50c2a) (w 0x115a001c02b0162 0x216a015c5e10c86 0x116001824f009a 0x145400486531719))))) (q (q (q (q (w 0x3d621e884c8163 0x3140014045808a 0x2132022c0450217 0x5ec390410b8216) (w 0xc84396411181a2 0x11448541218cb2 0xc127804d10b6 0xc4e4884d095a)) (q (w 0x13605e8002808b 0x11600180c50089 0x4962eb8cfb18ed 0x250a093c49d06f1) (w 0x2661f6843d0132 0x399a098c0451101 0x166c08880b50f22 0x4460608067029a))) (q (q (w 0x1340858099100d 0x174076404d90b6 0x42e2cc86bc8133 0x354454827502ee) (w 0x1b4403e416b846a 0x2aa400681d280fb 0x2c668a80b1171a 0x17d20ccc5651035)) (q (w 0x5aa0aac2d502aa 0x2aca0b5c2351022 0x22b44b087db070e 0x1b9426084c303fe) (w 0x241c6478dd7024a 0x4962eb80d5059a 0x42e11a88110215 0x2c001853b0249)))) (q (q (q (w 0x49602681311106 0x15840cc811110dd 0x666098800b0006 0x185401981111035) (w 0x1340058003024a 0x2c460941118262 0x2134088886f0a2a 0x1054022824f04d2)) (q (w 0x2c00180c50332 0x13409286150066 0x191c6608d108017 0xc0cc800b10ca) (w 0x12846434003824a 0xfd406f84328017 0x1163248d9a8067 0x338a026c2f51485))) (q (q (w 0xb9420540b185de 0xc2668b928223 0x296417282ea824b 0x22841dd89748263) (w 0x984415419989c6 0x6040c18c8a833f 0x26c02089788363 0x1061de807913be)) (q (w 0xde20daccd11c25 0x1cc57d833315b6 0x11120dbc13b122e 0xd0c56f41c593c2) (w 0x79e2368cb683a7 0x20aa0f8c4bb11e1 0x13745cf41f39472 0x91441541f786ee)))))) (q (q (q (q (q (w 0x8465fd89be83f3 0x8662ec846d1315 0x392210dc34304a1 0x79418d87db03b6) (w 0xb7c41541e58592 0x56e0ad882a8447 0x20aa118c25f1055 0x59c415423d84c6)) (q (w 0x916132882a82cf 0x20aa126c2671055 0xa4c415416182c2 0x906120882a84a3) (w 0x20aa12ac24f05cd 0x58c41542438486 0x5a60b4882a82c7 0xa7a0b6c16d1055))) (q (q (w 0xb8c4154259849e 0x97e170882a84bb 0x20aa130c9111055 0x28c441542639426) (w 0x99e4d7882a84cb 0x20aa135c91d1055 0x286c415427b9446 0xa16371882a84fb)) (q (w 0x20aa149c95d1055 0x2a7c41542999302 0xabe546882a853f 0x20aa159cadd1055) (w 0x1d2441542b59586 0xae655a882a856f 0x20aa15eca971055 0x2c1441542d9932a)))) (q (q (q (w 0xb7e3d0882a85b7 0x26b2170ca3d1055 0x242441542e3849e 0xbae37c882a85cf) (w 0x20aa17ccc391055 0x2b5441542fd9cfe 0xc6e6a3882a861b 0x20aa197c90d1055)) (q (w 0x235c41543359032 0x436127810c86a7 0x20aa1b1ca551055 0x1b4415436b8aa2) (w 0xdee127898480db 0x20aa1c6ca611055 0x1c64415438f888e 0xe565da882a8723))) (q (q (w 0x2b214ac2951055 0x17c441540ad849e 0x3c6078882a849f 0x20aa1cbc62b1055) (w 0xc425404b8096 0x16c44a43a7909e 0xd9a02dc5d70c42 0x18fa1d9cabb074a)) (q (w 0x21621dac64119da 0x16da1dcc3a70366 0xb82121c5e90486 0x4421dfc27b13d2) (w 0x14d2088c43b07da 0xb140b743c1855e 0xe5c09a827a82df 0xe5e6b78b84826b))))) (q (q (q (q (w 0x1e7c32f83850aed 0x29a432e86c11bfa 0x15040c1823b03c2 0x30ac2c5827704e6) (w 0x1f1c4f887bf115a 0x22543e486ed15de 0xf4e2df87bd1192 0x2a0c1eac47512ad)) (q (w 0x29da1faca771856 0xfd616983f50912 0x24b413885a5160d 0x1f243de86ed07ef) (w 0x10060ef852287f7 0x379423e846d0f45 0x101e2eb85f70bea 0x21444348b3910bd))) (q (q (w 0x6ce0d988808817 0xac220fc06d0325 0x5f41fd42b189a6 0xbb43368e2887f7) (w 0xfee3de83fb125a 0x108621a84f90871 0x62213c1451961 0x661158085079a)) (q (w 0xd1c69089f30411 0x216033870d0cbe 0x214294861b15f9 0x101a042c0c1016a) (w 0x1bf437f88c9115a 0x10b61c38576880f 0x10d616685f70fb6 0x69a222cba509fd)))) (q (q (q (w 0x1f543eb896b11de 0x1a8c1d687a5086a 0x51420389b30a52 0xb342eb8067010a) (w 0x516300877c810b 0x3862029c05315e1 0x69e4d185a118fe 0x55a203c17d14f1)) (q (w 0x50c67040b18162 0x26cc0778b3c82af 0x5342164435862a 0x19bc0e58de11bfe) (w 0x72e3df88ad0f92 0xde2216c92d0a95 0x124379444787de 0x115e263887a8093))) (q (q (w 0x11762f0863114c5 0x6d21a9ca0506a5 0x1c1418a87bf115a 0x9120dac5bf0f92) (w 0x1a8c0a2446182d2 0x1cf423e846d03be 0xb3455987db040e 0x23243e487050bae)) (q (w 0x16fc3e388ef0f7a 0x12e423684f2828b 0x170c0d2800688c7 0x2fb425a86e6834b) (w 0x4c60cc8130890b 0xa640eb816904c9 0x24aa248ca05053e 0xfcc0f1449395a2)))))))) (q (q (q (q (q (q (w 0xe8466541e38bce 0x2944342835a892b 0x2abc3b94497887e 0x12662d684310a06) (w 0x1e8c28e83ab1bed 0x2c8c0fd8e18893b 0xc1bb849683f7 0x269401b88c486ef)) (q (w 0x127e2248436892f 0x7161d082cd0389 0x1842252caed17ad 0x12a62ea859d17f2) (w 0x12ae52b8a3306e1 0x400a834d17c9 0x1b4c350871317ba 0x168c67083e306e2))) (q (q (w 0xda41cf8be4802b 0x2eac25885fc86d3 0xe7e0018643161e 0x184a1f1c4d91d49) (w 0x3832251c4a3147e 0xc0445944b1892e 0x197c29444b3999a 0x20bc44044b78182)) (q (w 0x162426183a8899b 0xea646488a31576 0x206a26bca530bed 0x176450342eb85d6) (w 0x138617a839889b3 0x33606680d10849 0x156a271c7891065 0x1efa274c5591c6a)))) (q (q (q (w 0x30dc2df859f02e2 0x13e601c8ad282e3 0xac1bc8b6d04a9 0x2eb45c781d103aa) (w 0x178400181a91a3e 0x1afc0f9402b8c86 0x1c1467741a98572 0x23bc3df88ad0f92)) (q (w 0x2c8c5b941d58f8e 0x1bbc1b881b502de 0x1c142eb84df08c6 0x23bc3de88c90f92) (w 0x206a0dac5bf0f8e 0x16bc0cf416382c6 0x137e5ec881a84ab 0x269226bc8ad09ad))) (q (q (w 0x2d9a049c6ed0126 0xeac48242a38546 0x24f4280cc5d09fb 0x281454c450b8b42) (w 0xdb61b684c48a1b 0x144e41a80171059 0x32aa291cb870e9d 0x278410c45298e3e)) (q (w 0x18042318b848a5f 0x14c652c841088c7 0x319a092c6470249 0x263c1dc454b89ca) (w 0x15364e081b28773 0xf8a1a5c13f0695 0xc5ce43e3827e 0x15466a481b28a9f))))) (q (q (q (q (w 0x182a17ec64505f9 0xbd446045578b16 0x157625d8cb28ab7 0xed20fdc1ff03f5) (w 0x12f430b43b58006 0x81e2eb82068ac3 0xefa09ac13b0269 0xd241d443bf8276)) (q (w 0x77e0ef87a28753 0x32a201ac5110069 0x144446a875f0bde 0x26840d0881b064e) (w 0x227449a87590f32 0x6cc1f08d430eaa 0x8bc40d41a1864a 0x5760ae881a845f))) (q (q (w 0x206a0adc15b1035 0x158c40d43278ace 0xa5e14b881a8ac7 0x206a116c22d1035) (w 0x1ac40d41bb8376 0x1a6034881a80d7 0x206a0b0c1611035 0x6e440d425184a2)) (q (w 0x62e0c5881a8373 0x206a0c6c18d1035 0x57c40d41918322 0x5960b2881a82bf) (w 0x206a0c7c18f1035 0x6fc40d456593fe 0x6f60de881a837f 0x66a0e0c1c11035)))) (q (q (q (w 0x6740b9419b833a 0x6760ce825882e7 0x9664958c230629 0xb5616a84271805) (w 0x1ac2213c1630a69 0x89c7534567859a 0x11f42b989ca8ad7 0x11f44b145738796)) (q (w 0x198c36487310456 0x30405a86570cb2 0x32e40fe82cd0a5e 0x1656520879a8af7) (w 0xc8a2ccc0d50341 0x814285459b9646 0x142e13982770476 0x1efc45689e103a9))) (q (q (w 0x1f1c47784f70742 0x2b2c32c873083ab 0x38ac3d8459f806a 0x24b4463848707ce) (w 0x16864518d2f0686 0xbd462e87650a15 0x3046ba450b8bae 0x70201dc03b0686)) (q (w 0x1ac05245a382be 0xed22d8c075045e 0xb822e2c30b0b26 0x171e0b3839117fa) (w 0xa3a2e4c58911a1 0x66a107c18b041e 0x8c56045cb810e 0x5fc00f83108b9b)))))) (q (q (q (q (q (w 0x260c6978965035e 0x32ac03383430eae 0x29ac6e4401f92d6 0x18a400b83b8835f) (w 0x16cc3c94311882a 0x32c147828d05da 0x232445181911d92 0x4c61f681308773)) (q (w 0x161c2d28b4d0c81 0x22a44968e29160e 0x5944ad45d182fa 0x23322e9c5630a2a) (w 0x81470645e7866e 0x15e425a89aa840b 0x22b4464850a8af3 0x1f243df87bd0dda))) (q (q (w 0x2994607800e8a17 0x11d42b88a688bd3 0x84c0cd45eb8912 0x9240708bf70516) (w 0x17be0c581d681c3 0x1ecc1808247051e 0x9240c7800e8be3 0xb622fcc8eb11d2)) (q (w 0x24c64c42d982c6 0x125c18980d717a2 0x1c1417982350556 0x378a049c66f0dda) (w 0x35e1128b6f1c66 0xaa616282d10551 0x125e0c8856313b1 0x56c00783010571)))) (q (q (q (w 0x1a45dd45fb82c2 0xa2463981be8bff 0xbdc2c58ab6837f 0x182e697805c8c07) (w 0x23445d98e1f12d9 0x175c2888a690c42 0xd6c5c0849e8c1f 0x6541aa846486b7)) (q (w 0x4147388c2e832b 0x134c5488c9e820b 0xd9c27d85a088cb 0x2e44f88bc9070a) (w 0x1f1c44e88a3125a 0x14441a187bf0f7a 0x10346298be68173 0x168604585ca893f))) (q (q (w 0x15f62be815f0a65 0x8f22e5c15b04c5 0xc2471b461182c2 0x1241ad461389ce) (w 0x291421b85b50776 0x178427383090866 0x194407385b90892 0x216a024c83d0b72)) (q (w 0x16e4328804903da 0x63c074838e8093 0x97c2e540e984a2 0x20442d425f84a2) (w 0xc2407380d886b7 0x20f402480d989ce 0xd0c0ba81ae8093 0x212c42282890196))))) (q (q (q (q (w 0x24b41ad830911d6 0x90402485bb0f7a 0x12641e8d1104a2 0x3c11981610489) (w 0xacc06580e504e6 0x1fcc1ff81a4835f 0x170c3e388ef0282 0x1cc083809c8283)) (q (w 0x2d24007804f095e 0x38dc66d80cb01ca 0xacc12e85e10c82 0x10da083c13b09ce) (w 0xc0c0d7822f0082 0x50409d810705da 0x2fc403825d09ce 0x16e4224888110b6))) (q (q (w 0x170c3e486ed1a22 0x332a020c0810092 0x30a41d083e5064a 0x2d8c0948b191466) (w 0x1c14020847914ae 0x22b447687c90d2a 0x170c3e388ef0f7e 0x10c2020c84d0092)) (q (w 0x18fc2d68c8317c6 0x10443240498c7a 0x41e22784508083 0x2c427f8bcd0ef9) (w 0x79470d852f05de 0x1efc45687051972 0x1f1c47787bd125a 0x1bb411a8bd1059a)))) (q (q (w 0x1f2433786c30036 0x383c3e040b18b76 0x170c3e487051102 0x2fc17e8d5c871f) (w 0x240c306856d0ebe 0x220427686450bc2 0x1efc44e838f057e 0x20442d88770b86)) (w 0xde217ec0c50082 0x284051807b0112 0x899ace 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2040039),(2,93702598165064096694992915),(3,180326417072145),(5,1013428677709635731),(9,18790662149),(10,3969979112753556873036447491515774464250249256),(11,139102516093015),(12,3390083542255277143176062010085061374771249157),(15,127243242994126701935853609),(16,1040449725517127830),(21,9408979025202163204149),(24,1697904891965546503),(25,122060287959187),(26,1612442605139566599),(29,26296756252992723008938002),(31,69520245214845787398389897),(32,9408875428665696919592),(34,9335174021314206433437),(35,436899197472710678),(36,77380661330763833635692734),(37,8117540287062052216884),(38,572025875844210710),(40,6491064345886884795757063944945668),(41,544961945942654983),(43,1333122117772058631),(44,91880170278820815613009925),(45,945824578020921707974638534718),(46,26642366473),(47,1333121018059104261),(48,32988100476945),(50,162730472669201),(52,79723788034088),(53,79723788017704),(54,127008962437172),(55,1736860),(56,15034097808),(59,71334740884036637108084869),(62,30226466282644251840389124),(64,8120885333),(65,572010485164728375),(66,314474552710829239464943329321),(68,557138910629564697202163515527),(71,55617339782627599774916695),(72,812126751030109872368464019474),(73,15975272213989093187631),(74,113260906021007),(76,218271848775698),(80,7674638256168252833927),(84,69292297082312047871680893275286601734),(85,1270064574820999191),(86,76170628661441293863452725),(87,3579091739247999762454),(88,37783396438947091045589032),(92,113945907641191959571914806),(99,153937466695687),(102,213858702778372),(107,14906365357681660993574),(108,140754602877111),(112,69521167556555819269013545),(116,968374534258720808),(119,175924880678941),(120,77077212075463598836686900),(121,1139531663682019473),(122,136903762042964),(123,14429937811),(127,175928102076445),(130,77380661434351573471576279),(131,1860040528415645746),(132,22079152150),(133,767615916256993354329811697705),(134,76170443977821177584386101),(135,12987070831177568542773),(136,69219305198682468769243342),(139,1148535016793931933),(140,2535551290641667342252207738527766),(141,130870906009275016744894505),(143,14362312789),(144,30528697710521359674687492),(145,68007870329103000978653317),(146,140204444491995),(147,1013431426824708302),(148,1585335794821480533),(149,6652880441089724580999062288924676),(151,42207532655818064223487422742362464392),(152,5192928284428608773088873471992021),(153,67102135280663800793243798),(154,9408839363031146307636),(160,79172958167125),(162,14020097521899532984373),(163,562974695184465925),(164,13909308957866978517030),(165,4686017986905678192681),(167,8449599696438547333254),(168,255045270354460631542750691368),(169,1148554809748234455),(170,114859316620756203868667949),(171,1603372183831986261),(173,95118829191208),(174,95118829854760),(175,125905692565544),(176,90718635196456),(177,125905154768936),(178,125905155432488),(179,828757449729155124),(180,125905692565556),(181,1022631564349912296997626748969),(182,125905155432500),(183,224858516987950),(184,4612231013362102345796),(185,1026915284114505769),(194,572025880273846332),(195,4686017986358740967464),(196,4686036011202946515004),(197,100617059360808),(198,127005338427432),(199,100616522227752),(200,127005875298344),(201,1026874047126208553),(202,77078282306407335250460807),(204,77380661434343326463181007),(205,1035923583015108649),(206,136351857418281),(207,103366442500148),(208,463926292795531286),(209,7139715218935050295962471324303388),(210,66526963597329),(211,4685968447310246895654),(212,1121500773101895732),(215,6288079348174217024546202817298472),(216,3800412117042022678567),(217,8322211925),(218,4686036011202611101713),(219,7933059331675972051077),(220,128105521127464),(221,128105521225768),(222,6789194543930004275240),(223,574461306762619314506298589224),(224,8560081975006121230376),(225,2576175535202539494375867891916808),(226,114859759342599132108431413),(227,114861087508186733451255816),(228,732948758531360015135107252228),(229,113954688291365544941494313),(230,63478284034711521827191134588122882070),(231,4648863265240792809516),(233,124832438024648248009343016),(234,13909408034863113273404),(239,4021840617514677665841),(240,572025880273592390),(241,1148541614736203933),(242,114859760166774358537576493),(243,563003285842878534),(246,16979533911),(247,33538191892486),(248,193520556761167),(249,1121500773102043188),(251,1148544363515281623),(252,12013690932),(253,14094924830806597050415),(256,1612345296145604655),(257,1052357243690982082456530075695),(258,33551454891329966674599942),(259,14094753694022233456687),(260,99143871148965503038455812),(261,77077802691065268636467366),(263,6789226075175448133672),(264,37782510954696409709330492),(268,563003286044237884),(269,572023680042459191),(273,103915459944500),(275,175930249420817),(278,97318524297256),(279,97318390079528),(280,846777896962129972),(284,124825649622825273462874167),(286,101167016476724),(287,6308945927),(288,12282388532),(289,1148542163887808564),(290,103366039732276),(293,1139547610292166869),(294,103366442385460),(295,1032497607963850357529677168692),(296,101717106917416),(297,124833692506833000094949431),(298,138001327259700),(299,572008835561480233),(300,1441218405373239318),(301,141304358969468),(302,139100905775156),(303,1139511322648936488),(304,9445872513898733871156),(305,846777897297674292),(306,1121499673590530100),(307,101167351906356),(309,1139511873076699188),(316,3800421130838347235375),(317,103915527053364),(318,136901479923764),(319,1032507282617142320124358205481),(320,5172586446448372684998147017162884),(321,1139547610493493464),(322,1153058409375260724),(329,101167016550452),(330,103365100068916),(331,136901614297128),(332,139100905914420),(333,1013431976379195590),(334,139104865656919),(335,828762948495392820),(336,154489773064237),(337,1720444884026368059),(338,1540284404982276118),(340,37781182613454676386004996),(341,15975159623998408925225),(342,126941712344346214680379418),(343,124806919127092),(344,77380661308242536896782496),(345,118208037281844),(346,1032498819066385770107799896116),(347,828760199649271860),(348,1121500773101920308),(349,3542202753600629358668),(350,1031425481684066356),(357,423386198426591254),(359,115465919361883271307444302),(362,940923895053576465297988460552),(363,1148518522240155671),(364,1031425482018947112),(365,1153060607123234868),(366,140202431127709),(367,55615199933282456183676980),(368,1148513574035103796),(369,696373),(370,1031444175731146949),(371,103366442246196),(372,175925887311889),(373,1031427681042202664),(380,1139527816062410804),(381,8322490455),(382,77077507457537815125598248),(384,140200551833772),(385,17114325164),(390,9408979025202163466292),(392,1139477233024032821),(395,4686035996356855169072),(397,1139511871331786804),(401,2140043014223769698320),(403,136904835899432),(405,66525151658025),(406,13134536697925339521029),(407,1261109063014842376),(410,8560320691626237272116),(421,1013430876934627473),(424,999917328870793351),(425,1148557009911996468),(429,14362288213),(432,13209345994085242626116),(433,9408979012556504358964),(436,12101519022650376617992),(437,1139536611752910900),(438,12913153249393488019533),(439,1148555359436914863),(440,224306412503116),(443,136904298946775),(445,9298226487218318581813),(447,37480131907821365780660252),(449,1711436586065436741),(450,180326685523973),(452,126034501605920164077404172),(454,9335065899184658939956),(456,138001058660404),(458,1121523865061089332),(459,7748752016769568874164003155591212),(460,13909417057456000319541),(463,631425893781122042577962041500),(466,1720444885033148487),(467,116556286443604),(468,15237582630763155349583),(470,224854020571180),(471,56630687752233),(473,14094789722819252576264),(474,9408911461311812714686),(475,7637744768020833730696),(476,1022608294705032899583736995880),(478,15436669071),(479,9408830365177941729332),(480,8560320682280388689972),(489,314474553374925517673969582102),(490,21104030009139818044563183467112267805),(493,125358822826131),(494,1148557009912176828),(497,1153045214430617745),(500,188022797295635),(501,14351972260597132320786),(504,1144050659022061655),(506,314474553374925536367747776541),(507,1022632168001088806074351689766),(509,933484170282471396879815335977),(512,1603336999258169389),(513,31133566489221897969254408),(514,7933050320630641516710),(515,4686022494356817502249),(517,9297717512285738139702),(523,4686017963265238474758),(524,180324604641285),(525,93090977724882706120196102),(527,8523219974117707382825),(528,9482639882014462361750),(530,213856219611140),(531,8560320698773867495464),(532,8043753310768690602117),(533,3579091736498750930966),(534,15237506057474526461990),(535,1441220602986995729),(538,792320011858181396235859337245),(546,8215247437654590325086018628599852),(547,117112150016204),(555,76170812710020873307480119),(556,14647975850252555231250),(557,68723436609558),(558,9408979010907908071607),(559,7221379674953011108132994792587316),(560,1031427680707649588),(561,63477776521384771730938018378058940460),(562,77077507516135194125549774),(565,12618969110134265290759),(569,162730472685573),(575,193520556679197),(578,933513183026348575589851602952),(579,110629920931005530200719430),(582,37480242601799905253621788),(583,15238595941778422685775),(584,76473745600600584188248116),(585,175929981124653),(586,8276163990502360061640004759814188),(587,1040457421293019176),(588,5192918373956085552022920720220375),(589,1040435979809603719),(590,7748194938311834949742509013975084),(591,1013428677710069966),(593,77380587521269539922215072),(594,12987985061901790470212),(596,107603732989098573951705156),(597,106395802739667292306128951),(600,51509653795967158870557896596041039911),(601,9445881522746383851692),(603,11806488193466598834182),(611,572013784035156023),(612,1711436584051941421),(614,175938772312112),(619,126038486647647111729856572),(620,1711436583985127484),(623,1121522215793655848),(624,13909417057456000262197),(625,9298113876332685008950),(628,77077581330138584218648710),(629,1126024165952250003),(632,114860939934234693262360653),(636,3173159765939943784452),(637,13209409044479287631951),(638,4095636603756207259692),(640,7748194942240917650448755074646060),(645,113945944534679557234941974),(646,9408960997608440389684),(649,1139528365683712054),(653,1022576255403432186992226877477),(654,4021840609816753848364),(657,102763306736110761618735110),(658,222654661541894),(659,1585320401255981085),(660,1873554075673985065),(662,1049457474729033893),(663,1711436584387829820),(664,1139527817807642820),(668,76170886956403917052772485),(675,7261734054629727131314445433454662),(676,66527366266927),(677,118761685901447),(678,572010484829167686),(679,9445881521099935301838),(680,1878068120661958733),(681,117110270566547),(682,5172633488774476053746941877870742),(683,4686022490508392587311),(685,4685909891718863839254),(686,53332153065480),(688,1932114065640579157),(689,128108608659496),(690,136901613223976),(691,572025878327255093),(692,128108541542441),(693,14906410433265453727761),(697,563003284903133229),(698,4575283477618826264620),(700,7647003275658099775292760694005798),(701,517287690242321588260754149380089396396038),(702,9335097462319832473640),(704,1278037),(705,1153060607122374684),(714,3732416506927285264219139593281559),(716,463926292795531319),(717,945824577910070084203733909520),(719,63145591694787865823108953177464127492),(720,1035919733248090153),(721,70126146939162904421793832),(724,1927607717301207090),(728,7674624745369370665000),(738,1148544913606688943),(739,77076658781231627568717876),(740,13208440770560342483014),(742,70126147137343280271925381),(744,1022615550695096432278163087401),(745,1040457422299242536),(749,208915598770235),(753,108208269694890482143649862),(754,1139528917520515229),(755,1031443076353794181),(756,534855084593230303423527796868),(757,2576175538225296837350347172691997),(759,837770147548946472),(760,9408668240540165390376),(764,9408668240538688847912),(765,77078208303230768560635944),(766,1148557009912316124),(767,6493974569610130808872),(768,14094897809210108289103),(769,1720444885033345071),(770,14020966716627682312237),(773,1788117075467362313),(775,63477898215842392940002299460090019884),(776,828760196896948264),(777,77078245408415588740759702),(782,9335092936727086907542),(795,3210116313280856645670),(811,26374217734),(812,218254266122244),(813,4649007398023202455628),(815,222652312633348),(816,3318039),(817,224851335888900),(819,123709488275639),(820,141303955308668),(823,3547445),(824,1720444885033271351),(825,3350799),(826,3547409),(827,3099287206958534279172),(828,3252501),(829,210015244501051),(831,3350805),(832,14094897809208564785231),(833,3252503),(835,2891897),(836,167681563672652),(839,3449113),(841,3514649),(842,3547417),(843,3186971),(844,3350811),(846,3252517),(848,3350821),(849,175930384293947),(851,3252519),(853,3350823),(856,572025878327296055),(857,3481897),(859,3547433),(861,19042574141505591390339090),(862,217707194990636),(864,222105241501740),(865,563016477566214180),(866,15385156547615750807578),(869,14811038588914363713847305),(871,3350833),(874,220458121805900),(883,13909844948905871671304),(886,3547447),(887,222657145061452),(888,14757823148216879308818),(890,37478951172067865758367772),(891,138554371514557),(898,3547457),(901,3252549),(902,3318085),(904,66524144853014),(906,1585335794821480477),(907,3285319),(916,15052948535398095282194),(918,217709342736460),(919,1878068121400131634),(920,14611532850166615474222),(921,3318097),(922,1002834799664640464882311462965),(923,3318111),(924,3542180230654153293840),(926,8120664112),(927,114861382656092462492909644),(939,3449175),(941,139648446742613),(946,1711436586065633325),(947,38388006882169101574660118),(949,115465624213971494951698470),(950,123709488275652),(952,1720444885033271343),(954,999917328869679127),(958,3320765255823988736044),(959,1153061709319733421),(961,9408884439714182652111),(962,68916446482411162749247630),(965,1715930838569099349),(967,2924897),(971,3449191),(972,3481959),(977,4021840617514677665836),(979,139104932864213),(980,108310016081961),(982,1148555906038071348),(986,38388006886672702141603886),(987,8120680508),(989,1013428127954239645),(993,139103322169557),(997,1787976885586771972),(1001,1144039658134085701),(1005,1711436586065690677),(1006,1148557009912299708),(1019,9335169523762027266236),(1022,1540300897656692758),(1035,118761551667379),(1038,15053106167432971141196),(1040,544969643463639062),(1041,14611406643272297988125),(1044,11437553349376742924335),(1048,69218862224589580804358277),(1065,9445881502405955821775),(1093,1022615853111144877463259627542),(1100,114860497212376374477234253),(1101,7674566190327542120583),(1102,3416421),(1103,423386198426435592),(1104,9408812373322977894598),(1105,3383639),(1107,13909308940825219350550),(1108,3383607),(1109,2547993),(1110,3416445),(1112,4612235513113774637133),(1115,178676478173188),(1117,1860056471401062422),(1118,12655038443398636167190),(1122,1396149973036736534),(1123,886403153092134329877170602060),(1124,3383679),(1126,118761685950660),(1127,1148557009912430812),(1128,1612349146651205702),(1132,9408807865323961450646),(1134,3579091739247999860758),(1136,210562987049040),(1137,38085775467805539186163720),(1139,2941271),(1140,1148519072331514006),(1141,1148519072331612310),(1142,3416405),(1143,3514721),(1144,193520556818511),(1145,1044962122310688903),(1146,9408852905719825146001),(1148,45641598832965411201015816),(1151,1720444884831944759),(1154,4095636594410358423596),(1161,9445872497403912134830),(1162,1139529467276443805),(1163,121510330744989),(1168,140202699579596),(1169,1148557009912398008),(1171,8302034751047588880529),(1172,1720444882952609847),(1173,8120680496),(1174,3383655),(1175,1720444883154198590),(1177,139103053660317),(1178,1603338098971279396),(1179,981903480318476494),(1180,1121523864994226360),(1181,1540282205959020614),(1183,391847256468676661),(1184,56628540227591),(1186,563017031751532604),(1189,8523409190731657134287),(1190,1396185707164614694),(1191,572008833749540902),(1193,32946770778245046251143196),(1194,8302021207809422663822),(1196,267426182052009764086845087780),(1199,53332153065494),(1200,4095636601008770613294),(1202,162730942472230),(1204,1724930340168548422),(1205,3449161),(1207,436899746759098376),(1208,436900846270726152),(1210,1153061709319880926),(1211,1612349146650828807),(1212,126457864577158),(1215,1720444884026351671),(1219,1148541614467752086),(1220,950363987329343654),(1221,4612235510914550038588),(1222,4612235510914415722556),(1223,1139537163924217958),(1225,1387141674270367780),(1227,27447959558),(1228,139102919516317),(1230,175930383720496),(1231,9335097462319832735908),(1232,3481929),(1235,139100905914525),(1240,9408857406568660320428),(1241,175930383654953),(1242,3514711),(1243,7674638264415596716168),(1244,7010591510958058078358),(1245,1477236209624916038),(1249,1711437685778645084),(1250,1396185707164639270),(1252,1278005),(1253,4612172460519632535612),(1255,38387453520386983515840553),(1257,1139547610023633080),(1259,563017030878871612),(1260,1044962122512515238),(1261,115457101795687044351639596),(1263,62870636653085369849487502),(1265,123709488275613),(1266,8191322743263783526545),(1269,18790817814),(1270,136903762026582),(1272,3514697),(1274,1396146124611698710),(1275,120411020517526),(1276,180325276237865),(1277,18791718920),(1278,1531279404817883218),(1281,1139536064413335652),(1282,136901614297140),(1285,732885892617803082096066052102),(1286,136349911810133),(1287,463924094107770948),(1294,563017030408970281),(1296,572025878663061559),(1298,153935319212039),(1299,1860056471401062438),(1300,66525822763076),(1302,470472832268456805746699124823),(1303,279253416017051656),(1305,193520556744781),(1306,76473782494107423305220253),(1309,9335097462319832473764),(1314,1148555359906676919),(1318,1153061709319880894),(1323,224868919058487),(1324,139103053717710),(1325,1013431976379195542),(1326,968374535333134468),(1327,2810153),(1332,38387490413869084560539692),(1334,1148554809278374045),(1335,1265570875697807428),(1336,27179786246),(1339,572025880273715260),(1343,1612398074918617126),(1344,123155772080213),(1345,572025880273731646),(1346,43985162911752),(1348,14362140743),(1352,9408852906269715611783),(1354,572024230267813943),(1356,1148554809278374072),(1358,12819292332),(1360,66526292402184),(1361,66526292402217),(1363,9664077865),(1365,1540298698364862486),(1369,1711437685778513980),(1371,1720444885033402430),(1373,1720444885033164879),(1378,1153058408234655928),(1379,14906410395327604817961),(1380,1153061709319749822),(1381,1612464595372122159),(1382,218256749289476),(1385,3173083187703512612868),(1388,136903963369685),(1392,1842126184927125512),(1395,4686035998008270356542),(1396,572010485097603134),(1397,544961945942671368),(1399,170428463505427),(1401,1531277205727518788),(1402,1585336894333083677),(1403,1585336894333083733),(1404,15237402456538739040278),(1405,120960709206212),(1412,9408979025202096079020),(1413,1878056575655616589),(1414,27179327494),(1416,30829748465705265861550086),(1417,463918595073040425),(1418,3137817),(1419,13023973324872827199510),(1420,1585335794821406800),(1421,68916889244808477129572509),(1422,1711436584052031547),(1423,118207634620548),(1424,118209782145156),(1425,1720444884831576111),(1426,11437445226701668032534),(1427,10920657159013529616391),(1428,968378385771675814),(1430,4575283472122811891761),(1431,15237452002731642806327),(1432,972895727079120967),(1433,14094708658021262041135),(1434,9335178530960543432861),(1435,1837521980522930254),(1440,18790801415),(1441,1878069770868924493),(1442,208915598639163),(1443,13209454080476299665487),(1444,8120352776),(1445,216195324652470280),(1447,1603340847884836932),(1448,8191322758109673939094),(1450,37480131907818066909642756),(1451,1022421581367271574),(1452,4575283473772683313201),(1453,13909844948905871671337),(1454,107606942186589563183054925),(1455,812115869738448601275930050566),(1457,8120623111),(1458,14093884496543492988990),(1460,76170591758970140204089500),(1461,544996034964373574),(1463,222105241526313),(1464,1441182120080023558),(1467,572024229194088508),(1468,279249567927812104),(1470,1148548762098712766),(1472,999917329072046230),(1473,4686035998008136097852),(1477,572010484828921904),(1482,1026939476592181380),(1484,4685936895723636596744),(1488,999917328870719671),(1489,563017030140674077),(1490,1824027674583752780),(1491,1783495277937418316),(1492,1788082987385028612),(1496,4686022494356415168604),(1503,1585447395251576900),(1504,68727597301805),(1505,66526963810396),(1506,66526963794000),(1507,1697926886627663901),(1508,1603350193599430733),(1509,130307430326404),(1511,99143944944950097314693188),(1512,1396172513025081391),(1513,6287802010311564371225781291073540),(1514,69827108986909),(1517,1585336894333091919),(1518,881501563282706316697627066372),(1522,1477236208819552264),(1524,3505268729757827711052),(1527,175930383761463),(1528,1139547610023649464),(1529,1148554809278398648),(1531,968375087236694163),(1534,140204511453359),(1537,1711437685778645052),(1539,3375225),(1541,100615448576132),(1542,12282159236),(1547,224855966539780),(1549,14611406643272297840669),(1552,1031445275377049733),(1553,4464391322553404497942),(1556,1711543788650594349),(1557,572025880273862718),(1558,1540278906820018231),(1561,405366852517339145),(1566,76170886956420411942076580),(1567,3763523147339181645830),(1569,13135613073080762146893),(1571,9335178530960543547549),(1572,123709890871453),(1573,14093884498192760496175),(1575,972895731106570390),(1576,9408960992110882447510),(1579,14228693133),(1582,1720444884832075831),(1585,999917878962176135),(1586,130307430326444),(1588,1121518367436087431),(1590,1040453574143393927),(1593,12819341489),(1594,1396185707164614678),(1597,1819630175009447965),(1598,18790662161),(1600,1153060607593439420),(1602,3506297),(1604,16913375373),(1605,382837857251065862),(1606,8302034751047790600349),(1608,138554371571901),(1609,9372081033455318335704),(1611,210564999929897),(1613,4685968444013859700798),(1617,1148518522240155798),(1618,563005485268770893),(1621,1477237308465381417),(1622,10330582051978291544119),(1626,31133013014842641192468484),(1628,175930249560117),(1631,1837528577726980174),(1632,1153058409375604949),(1634,886453927976558133305177079814),(1636,4686036005155297280085),(1637,1010273924621870119213886701612),(1638,9445881522748464226476),(1641,16980091054),(1642,16980353077),(1644,15385147558008279416877),(1645,16040902799),(1646,29319956398883712532529156),(1647,67706413686979588818468927),(1650,563017030140936221),(1651,68727597416477),(1652,828762948495523990),(1656,12618144956902162350135),(1658,136351858475049),(1660,8486529149602854527017),(1662,1130525566690705558),(1664,1148554809278390456),(1665,1148554809748234424),(1666,14093884498193632993367),(1668,4058747622509366665298),(1672,1736757),(1673,1585336894333091927),(1680,1333122117302255623),(1681,1148557009174143198),(1685,3800484193329906098217),(1687,188023401275411),(1688,7305658333200229924999),(1689,1396149423549374502),(1690,13209264929289064030255),(1692,1612349146651205719),(1697,1540287703248683030),(1705,9664471121),(1708,9335178530961348853917),(1709,9408852905719624155286),(1711,1720444884026613847),(1713,38386900045993434027507756),(1715,123709689569425),(1719,193520556818509),(1721,126452360929359),(1722,30829305680793252013326340),(1730,1819630175345106985),(1735,29017651170518961356374044),(1739,1783478785128718412),(1740,1648378493358686257),(1744,117661570228361),(1745,11437445230550093045801),(1748,27448221702),(1751,1697904892972613687),(1756,1783455692431409196),(1757,15237582618667923464254),(1761,222105442885678),(1763,162730942472228),(1767,572017632325853239),(1770,4686036005155699957847),(1771,572025878461734967),(1774,3099363781346674753542),(1776,1387177408666705956),(1778,14093884496543895789647),(1780,1531292599561445461),(1781,1540300898462031959),(1782,1333121018059104264),(1783,3320805789321354469380),(1785,1585447395251560456),(1786,13135667103081949831245),(1791,1711436585125765173),(1795,69827109027895),(1798,30829748429675369062522886),(1799,21476401212),(1801,222109872152620),(1802,9445872513898264248477),(1805,193522435891277),(1813,123625283092460846325055492),(1816,855785096552431751),(1817,222105577119788),(1819,77078245408419437501218966),(1822,68727597416507),(1823,1022572023941617020918951239719),(1831,1387164214124494893),(1840,1139541013222342862),(1850,6493961058811382956168),(1854,945824577910272770929064509484),(1856,222105442828317),(1867,9408884439714383716527),(1871,1130507972356915350),(1883,8117414157133615865989),(1890,125358352932996)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753263 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4dc2d683bd1ab5 0x48a051c4d31c6e 0x394007813500d6 0x31f43f982b309a6) (w 0x28e09e80a30196 0x1f2434a87051c1e 0x39605f88070b86 0x21bc126851102ad)) (q (w 0x21dc41e825105d6 0xafc2e187bf113a 0xc6469a8c8a8247 0x1ef4496870516c6) (w 0xbb42e187c90dda 0x48c43b88070146 0x39416882d3058a 0x1042e187c90d2a))) (q (q (w 0x20442d82fd018a 0x165c7304041909a 0x40c0808a350fee 0x17842738a451332) (w 0x36632880d88147 0xa240cf818b0531 0x904128825f0602 0x14cc2d9824481cb)) (q (w 0x31cc0de41018ada 0xafc0804103850e 0xc0420289b08203 0x276474b85150afa) (w 0x1602091c1910ac6 0xa24007830102ce 0x9440c88bf701d2 0x314020883d0482)))) (q (q (q (w 0x15b418e8170826b 0x14540b185330a6a 0x2bcc5df84aa82af 0x1f2434a886f064a) (w 0x1f1c47789f111da 0x158c0b8c5bb0f7e 0x17140eb41bd90ca 0xde426e83f30486)) (q (w 0x58c2be8783133e 0x5c443242878a2a 0x31409a81bd050e 0x24aa0b8c8810082) (w 0x1bbc5708e33012e 0x1f2434a83c906e2 0x8bc05241bd8b7e 0x6f203cc13b00f2))) (q (q (w 0x158c0ab40a5879a 0xc94252801482af 0x10544378c4313fa 0x23bc4f8889d11da) (w 0x11e42df87bf0f8e 0x314020853b02ae 0x55e432817108f2 0x5c60c883090511)) (q (w 0x4120abc15706b5 0xb82082c4d30c8a 0x41444041bd86de 0x1552143c04102ae) (w 0x9c413a82ed0196 0x5d42df87c90dda 0x70411985af0b6a 0x7d419c8025048a))))) (q (q (q (q (w 0x14d41c9858503d6 0x14542b181630a66 0x56c0de41c18082 0x3a0dec24d04aa) (w 0xdbc1c8819502c2 0xacc0de822304f6 0x6e412241958b02 0xdbc5be85590b5e)) (q (w 0xb841818593031a 0xe7457083708373 0x1fc3f9837900c6 0x44e0e88113077e) (w 0x31244fe839d0029 0x56192808108d2 0x1fca089c1130371 0x2f9410e80630116))) (q (q (w 0x157c2ac833d0376 0xc0c2c9818d16fa 0x54089822304f6 0x37a4403813d03c6) (w 0x14ec43780bf1686 0x23b43e4869509a6 0x1efc44e87c713e2 0x70426981950b76)) (q (w 0x134c0828287026a 0x216c0ab80c50082 0x196200ac84d0102 0x872002c6a7000a) (w 0x634185808b045a 0x33f431e40418b26 0xfec17680cb067a 0x1f243768da3164a)))) (q (q (q (w 0x3a7c2d080948117 0x39c30988d9026e 0x16b419e85d0812b 0x252089c433086e) (w 0x4d609e80958612 0x66a089c0cb0225 0x16e406c4157842a 0x1124631418d8bda)) (q (w 0x88c2304195801e 0x139c09d80948337 0x219405f8141100e 0x20f420f883d002a) (w 0x54432841505c6 0x112408989ea812b 0x139c34a85b90f7a 0x5404a85bf0f92))) (q (q (w 0x8c42da81948227 0xb8413d816902ce 0xacc08988770b8a 0x64c05f880709ce) (w 0x16e404a826919ea 0x219420a82e3002a 0x16042698134812b 0xda401c85228227)) (q (w 0x19c19280ed17ca 0x1a544768b4313e2 0x170c3e487bf0f8e 0x414036888110de) (w 0xb8c04a80150226 0x4d65128a708227 0x1bb40be896501ae 0x16f43e486b70d2a)))))) (q (q (q (q (q (w 0x35c4b2414190ee 0x4d405b8d850552 0x1a5437687050186 0x22042de87c90d6e) (w 0x44c41e8141020a 0x561ad8015012a 0x334075869b0391 0x10c0ab409588e6)) (q (w 0x5600a884c8087 0x22645e1849509ed 0x17d4241851c820b 0xeb408241138bee) (w 0x22b44768479168a 0x4d61638b1c820b 0x132411086870209 0x2f02082c8ad08f2))) (q (q (w 0x1bb40854141844a 0x42e17982ef0cde 0x1fca0abc2cd0555 0x8220b4cc7d01e6) (w 0x1c2419e848701d6 0x2b3406684390f56 0xe745fe81690196 0x201c25682dd06f2)) (q (w 0x185443b80bd0182 0x24b434a85e107da 0x1f243e389f10f7a 0x5a600a83f90b7e) (w 0x2f4c1728e4f10dd 0x8d45e880b50a62 0xbbc16087b6832b 0xdd443b80c1032a)))) (q (q (q (w 0x541f6816906e6 0x16fc3e4866f0dda 0xde20b4c83d09ce 0xb7462383930b2e) (w 0x17842f2825d077e 0x2efc18e8afa832b 0x201c23f81b98cb6 0x113403187f3032a)) (q (w 0x13d45e286e708d2 0x541f684150c2a 0x170c3e388ef13e2 0x11bc05d8b548377) (w 0x17b42348195100e 0x6562568194837b 0x3e409c8c21163d 0x143c2db824303f2))) (q (q (w 0xfb4468854310de 0x3e617686410b0e 0xcf41af89fb1701 0xeec20488a08383) (w 0x181c52c81630a6e 0x150c07c886f0a1e 0x112c0ca81c111a2 0x354c0de84f30cb6)) (q (w 0x25dc0dd83cb078e 0xbb4320858719b6 0x17841f684150c2a 0x1ef44968695002a) (w 0x1f2443b87c711de 0x18c36540f98b86 0xd940f78ddc832b 0x34421c833d032a))))) (q (q (q (q (w 0x124c69a88210196 0x3e457787b70632 0x541f683f910ee 0x16e4328883d02d2) (w 0x24b43e486ed0e0a 0x170c3e389f10f7a 0x3a07cc86509ce 0x22020ddc06900d6)) (q (w 0x20f443b81690162 0x2c3469a8e808163 0x201c3db831912ee 0x25d416d82ed0b0e) (w 0x1bb438280151592 0x170c3de892d0f92 0x11a422681b882d3 0x5430a8bc509ea))) (q (q (w 0x23bc70d89f1082a 0x17d20dcc5c30f8e 0xafc39e852f03be 0x23444378163048a) (w 0x18fc2d785d50b0e 0xc8a0dec2ed0c7a 0x152418c84931c7a 0xf3c1e381c1037a)) (q (w 0x5a44408e1b0372 0x21dc41e84e70162 0x1a5438280f9002a 0x24b43df88ad0f92) (w 0x170c3e388ef0f7a 0x28c43740b190ca 0xef42c3813911a2 0x2e845228e37067a)))) (q (q (q (w 0x2f4403830901ce 0x16e42f080e510ee 0x1ef4496801507da 0x16e406c80b10b86) (w 0x752051c4e70162 0x23bc16987150902 0x1ec2ff40b18f8e 0x3660db8379001e)) (q (w 0xf1c37380b50329 0x19dc0e0841881cb 0xfb41fc80ed0dce 0x27c43e48695002a) (w 0x94430840f98f8e 0x202a09ccb210482 0x135a0b4c0bd0f76 0xbb432085d5059a))) (q (q (w 0x261c065883d118a 0x1f243df81690dda 0xec41dd8d230b86 0x10ec1f684650536) (w 0x5433380150146 0x4fc3c241698146 0x37c00783370fde 0x31f40c081830152)) (q (w 0x1a5443b883d114e 0x170c3e487bf0dda 0x5a44668139063a 0xdcc19e83bd0762) (w 0x1194548829b0196 0xfb405189870876 0x59441840a3802a 0xde41c98afa8153))))))) (q (q (q (q (q (q (w 0x17841b782dd166a 0x4e600a8a590146 0xbb406588c51079 0x16441a783b50872) (w 0x1bb41f689c90272 0x28c00a85c30f92 0xbbc072877c8273 0x7f40ed852f1c36)) (q (w 0x13343618cb9059a 0x1c1400a83ed1102 0x22b43e388ef0f92 0x4e441e85c30f7e) (w 0x5d410540e590ca 0x32c46289f505da 0xfb42c8834f0872 0x23d41ec4139802a))) (q (q (w 0x128420985050716 0xfb4072843b1296 0x201c09e80a3002a 0x3a072c0e5017a) (w 0x10e414883550492 0x2bea0b4c1911642 0x1edc15f87f71796 0xfb42dc816905da)) (q (w 0x5452c80a30246 0x2bec19981168247 0x2f40918a59100e 0x45e00a80e51102) (w 0x2e82091c18d01c9 0xfb40918117069e 0x199c07280150146 0x75a072c01501ca)))) (q (q (q (w 0x3de07b829502b6 0x27e2d88115013d 0x27c3f9800710c9 0xde41eb81eb08ce) (w 0xa4012831d18ca 0x3c2e984110666 0x31b414c87f701ee 0x28c1f685b90b8a)) (q (w 0x170c3e389f101ca 0x1e00a8a590bc2 0x2bec007833306f1 0x27e15982dd122e) (w 0x201c43280b11101 0x28c1f68c6d013e 0x1c00a85c301ca 0x1d4117809a800f))) (q (q (w 0xf0c007807100d6 0x474096830301be 0xd3c21c859106a2 0x28c0038591076a) (w 0x127a003c01507da 0x1c1f6843b1296 0x27d2003c0150146 0x1dd42e8406b959a)) (q (w 0x178441e8877164a 0x1bb43de801507da 0x220400385bd0f92 0x20f4045887680e3) (w 0x16e432880070b7a 0x354a038c0710bda 0x2d6c40385c501e6 0x4e44408a59017a))))) (q (q (q (q (w 0x170c3e486ed107a 0x1c00a807107da 0x42c0ab407190ca 0x1c2e187c9107a) (w 0x1ea457d407180e2 0x22045ad8cd50382 0x170c3e4869507da 0x1c40c68007002a)) (q (w 0x28945b880f880e3 0x17043e486950e0a 0x1c441e800700ce 0xdac18085468117) (w 0x2d6c07681c10196 0x220443b83630a1e 0x1f243de8695125a 0x64c033841f0b82))) (q (q (w 0x90400a83ed082a 0x22e038808b000e 0x824064867f0e1d 0x3e405381c10002) (w 0xfe40588b5b13d6 0x1464033801507da 0x1f2434a84150326 0x1c2e087c713e2)) (q (w 0x1c643280710116 0x1c195831d0ed9 0x54038829b067a 0x1c6441800789ce) (w 0x22e35181b50b35 0x16241a0859d16d5 0x91c2f7409b9bca 0x27e145828f03b2)))) (q (q (q (w 0x12fc1e385891935 0x1f943408b468147 0x1c4a06fc7810f3a 0x34c2072c34d0cae) (w 0x14ca034c069031e 0xc9c2e740f78ac6 0xbb404f8e1281f3 0x42e54e89b8813f)) (q (w 0x21fc2348ad91a21 0x45e38284b6822b 0x153a091c5690505 0x134c28188530932) (w 0x3ca092c647024a 0x34070412d83a2 0xc09240e18006 0x62c0854125887e))) (q (q (w 0x4e65ab828f0afa 0x2761de89790139 0x55e1e388e11bc9 0x4420b4c05d1751) (w 0x244a088c4cb09a2 0x139406c822d134e 0x12b44cc812d13ca 0x71427b40d98276)) (q (w 0x22b4381878109e6 0x60e34686930d2a 0x2e842da80430521 0x13544f24043877a) (w 0x10e0218136831b 0x4de206819914b1 0x3d617180f510fd 0x6b2021c0e70085)))))) (q (q (q (q (q (w 0x2b620ccc17903f6 0x344443f81ad99aa 0xa5c358883c836f 0x34444408ac5059a) (w 0x4540db864d1106 0x4da0dcc4ed10fe 0x21fc3218d1107da 0x3a09bc1b901ea)) (q (w 0x139c0198c690bce 0x4ec04e41bd9a22 0x313c0658c7d0fe6 0x9401480091142) (w 0x103c5ca8b69126e 0x6f468883ed0306 0x13b408a81371102 0xc07a81b903ee))) (q (q (w 0x152c007400990fe 0x7dc3218130804b 0x2760d68d108053 0xfe4001808510ed) (w 0x4241b240858a32 0x2284628833d0196 0x7dc207831d05ca 0x19c00180851106)) (q (w 0x324a042c3ed1102 0x3142084c0030ad2 0x7dc49b818313f6 0xc1f680850212) (w 0x3444440806709da 0x21fc08a8009013a 0x199c41d400981ea 0x199c41e408590c6)))) (q (q (q (w 0x220443288830ace 0xac408e8048813b 0x261c23284d30c8e 0x4541f6809d10ca) (w 0x2407a887f0006 0xac2004cd11036e 0x137a024cc49027a 0x49c088409d852e)) (q (w 0x2646cb40f589a2 0x42630583668133 0x1fe03f857f0735 0x3da088c99706e1) (w 0x12ec08840f78a2a 0x277a08ac34303ce 0x158c2ac411d83d2 0x442093c5150322))) (q (q (w 0x2e0c0ab823f08fa 0x4c616685d7097a 0x1d72088c3cb0221 0x33c0888deb022e) (w 0x12f411f889f12e2 0x45e033855d0686 0x27ac54284ef0305 0x254c2fa413780ce)) (q (w 0x187a0d6c5d71566 0x24145d841b792d2 0x6f625680f28373 0xedc016833307ad) (w 0x8bc2d8807502ba 0x1d60ba82d6805b 0x4320aec8ad0225 0x13ca016c073005a))))) (q (q (q (q (w 0xf7c68441a38346 0x161c4378c650822 0x24fc1768a4d0056 0x233c3bf82bf096a) (w 0x220c33487dd0bfa 0x21340018877098e 0x3a0e0c8810366 0x21bc2a980e30152)) (q (w 0x1a943118cc5013e 0x197c2ee87990fc6 0x354c3ac89b50cae 0x30405a837f009e) (w 0x227c2158423047e 0x213407d84bd015e 0x2be4af883d0366 0x31940c589890a61))) (q (q (w 0x3e470a845d0966 0x17842fe88cf0efe 0x21dc05788830cd2 0x70441e82970006) (w 0x6cc4268881095a 0x28ec2d58a34815f 0x4e454e830502be 0x4ba09cc297064e)) (q (w 0x4b40858a9d041e 0x5446a981bb0276 0x17c2096c615097a 0x4b444186690efe) (w 0x154c09c886f0a22 0xa5c54480af0196 0x70441e800310ee 0x27240d9884d095a)))) (q (q (q (w 0x2442d88651102 0x45c43b40af90fe 0x2a2416541178006 0x45c44185fd096a) (w 0x2204256800310ee 0x216c4e481b3109a 0x2bc432800910fe 0x5341198958825b)) (q (w 0xac10b886f0522 0x333470a82bf0ada 0x1f7446783090efe 0x45c44186690bc2) (w 0x20f4057812d0196 0x219400188770382 0x6cc4268881095a 0x2724004887f10b6))) (q (q (w 0xac3d388808057 0x216c0d9884d10fe 0x173429c402b8012 0x17e2057c165066e) (w 0x6ec01641179816 0x272409d8553022e 0x21fc14b802b0bda 0x257c088842a805b)) (q (w 0x44611a80d51282 0x196408a85730d79 0x9e422d80c1016a 0xb3411a80d51282) (w 0xc9c23480ae825b 0x238c076886f0306 0x2be00188770bda 0x2a44e5856f10dd)))))))) (q (q (q (q (q (q (q (w 0x4543f9847d0796 0x2bc027805500c6 0x13e166800310ee 0x1ddc2c3859d0859) (w 0xf2c70d8a45131a 0x4540ba85af08fa 0x32c06988e911d6 0xa5c2a98117009e)) (q (w 0xb3425a812d107a 0x2a240f381311106 0xc43b89c90056 0x13e004885b10fe) (w 0x1fcc6a9806312e1 0x444234883d005a 0x4c4441804f0422 0xac54482cd03ce))) (q (q (w 0x216c43f800310ee 0x25ba016c8650012 0x454027c47d0796 0x21dc033813701a6) (w 0x11f46f740a98006 0x304108855d113e 0x19c05482cd0432 0xc43b802b1512)) (q (w 0x2194004885b10fe 0x354026402d805a 0x1345368882809b 0x1f544b5812a809b) (w 0x6b406080b5078a 0x12d426084c30a0a 0x2a603182cd09da 0x32c0678525013d)))) (q (q (q (w 0x2a411f889f16ee 0x27e2eb82cd00c6 0x110449384470819 0x38c03440a98942) (w 0x2a42678429001e 0x27c3f9834b06ae 0x2fcc4378883027a 0x13441e8297013a)) (q (w 0x2c25083f901f6 0xc43b8a890882 0x2724016800910b6 0x1c02026c02b10fe) (w 0x7e11482e9003e 0x28444d8a9d007d 0xb9403d881700fe 0x21c4aa83791ace))) (q (q (w 0x38c00f87f30696 0xb3425083f9027a 0x21bc43b83af107a 0x7e250886f029e) (w 0x34bc6f585c90241 0x1e540bf8cab070a 0x9fc201871f0eaa 0x19c5368883003e)) (q (w 0xc43b84410016 0xac544804d059a 0xc43b89c9005a 0x3444004885b10fe) (w 0x2e25f81568013 0x130c2c48349036d 0x1af4706806a803f 0x76c0fe82ef16c6))))) (q (q (q (q (w 0x1c1439e8993062a 0x1f24060866f0dda 0x12c2015c0090b7e 0xbd44e2899d1666) (w 0x23243e486ed0e0a 0x220c00485bf0f7a 0xae01582c90582 0x197c6e18e071105)) (q (w 0x2f4406080b51282 0x16fc3e486ed046a 0x1212015c02b0012 0x3643f98d5300c6) (w 0x1541b3402d8aa6 0xfb4016403f868e 0x201c0f6885b1a22 0x2f4327883d1102))) (q (q (w 0x1efc45685b9028a 0x242dd87c711de 0xae432802b1106 0xcac5df803901c9) (w 0x27ac66a8afb063a 0x23bc4f887c90d2a 0x216c68885c10f8e 0x2202016c00903da)) (q (w 0x220c0168039828a 0xac2e087bf115a 0x32d4195402d8012 0x27ac05a8afb063a) (w 0x17043e486950182 0x344425680090296 0x201c00481ed10b6 0xb44418039017a)))) (q (q (q (w 0xac2e087bf115a 0x8fa015c8650012 0x15ec05a80d30132 0x1c1470d84cd03ca) (w 0x22b43e4866f0d2a 0x16fc3e388ef0f7e 0x2204015800710b6 0x1c42d83110012)) (q (w 0x21ea016c0090056 0x2d466e4039931e 0x30470d80c7021e 0x1f1c47787c90d2a) (w 0xc4444080090b82 0xac003802d10b6 0x5c440402d8012 0x1c00a804d90b6))) (q (q (w 0x822034c0090056 0x231c385860b0182 0x386c0f881e70e5a 0x27c43de892d1146) (w 0x242dd87c711de 0x1854034885b0686 0xac00a83f9000e 0xae4328009005a)) (q (w 0xd92016c18b0511 0x1a603e872d0f96 0x168a035c8b70411 0xa041f789b1045e) (w 0x3a5c2c88da1001a 0x158c093849709d2 0x360c885150ba6 0x2132035c0eb00d5)))))) (q (q (q (q (q (w 0x213203dc0c50cce 0x220403ec0c50f86 0x1ec41e407f8056 0x16fc015807f09c2) (w 0x1ee00480071106 0x1f6c437851f06c9 0xdec555805501ee 0x50c09e803b1aea)) (q (w 0x35436189f50126 0x22b43e486ed10ee 0x27c43de88a30f7e 0x220416685bf0f8e) (w 0x2f440384a103da 0x20405a80c1109a 0xac03d885b0012 0x125c24d83588077))) (q (q (w 0x1fcc437823307c6 0x384c2b5857102aa 0x192c17683870e6a 0x175c1cc8a771806) (w 0x21dc27685b90c2a 0x22b43e4866f0e0a 0x16fc3de88a30f7e 0x12840f68881059a)) (q (w 0x20442680bd100e 0x14203fc00910b6 0x1fcc01782270836 0x14542b1800d09d2) (w 0x19bc34a870510de 0x220416685bf0f92 0x644004885b03da 0x146c1f3848a801b)))) (q (q (q (w 0x37846ff81350ed2 0x1440e38c17046e 0x1c143de806318fa 0x22743e4866f0d2a) (w 0x2f42df87bf115a 0x302a017c2cd0012 0x1e4086813300e6 0x4f402081bb1ace)) (q (w 0x89c017405189b6 0x154c16e80510fe6 0x20f403f8883001a 0x128406080b50076) (w 0x21dc27680bd100e 0x20442681ed1102 0x16fc3e487050056 0x36004807b10b6))) (q (q (w 0x265c09a87a50395 0x19bc376846b02d6 0x228c3df88ad0f92 0xbe00485bf0f7a) (w 0x300c70983870e69 0x1adc1cc8a7705aa 0x228c3df88ad0f92 0xb3400485bf0f7a)) (q (w 0x1460cb8e308077 0xde4056808d0239 0x3c03b8eb700e6 0xb741848d6700a2) (w 0x1fcc1bd803b1106 0xba409e85530942 0x67405e82cd100e 0x34033802f107a))))) (q (q (q (q (w 0x220442687c90e0a 0x216c0f680810b7e 0x13b42dc887700f6 0x216a006c0090056) (w 0x3442017c02b00fa 0x135409e85070876 0x192c1668a7708d2 0x2f4403802f1102)) (q (w 0x16e442d80071106 0x183a017c0090056 0x1a42d3813519b2 0x2f43058e2b1b1e) (w 0x78439683710182 0x1efc45683a91bd6 0x1f1c4f888c9125a 0x1ef44518d2f0686))) (q (q (w 0x42201dc0090b76 0x122c6c7876309f6 0x1f6c4a283871276 0x20f418484db0bc6) (w 0x220c12980bd059a 0x2041a188810076 0xac276802f03da 0x24b445187bf115a)) (q (w 0x16ec3e389f10f7a 0x632004c009001a 0x3625380f303a2 0xae43e800710b1) (w 0xbe07684f906c9 0xee444800710bd 0x1463d58ba7059d 0x18e42a800710d5)))) (q (q (q (w 0xf4202ec05d1045 0xd9410483210b92 0x1ccc32f8347007e 0x144c420403f8e1a) (w 0x1c3402a820880d3 0x1ce34d869f084a 0x1bba021c4d50085 0x11fc57a8ba511e2)) (q (w 0x1c6038885a80ef 0x296203cca9d1651 0x8b44db407b989e 0x5e417b876a80fb) (w 0x1c3ff407f8b16 0x11f440e4087901a 0x12ec27d84f4811b 0x2164042884a8127))) (q (q (w 0xe0c2b78b4e8133 0x24e049877c813b 0x27e1d28abb1451 0x286241847100b5) (w 0x27c43de88c90765 0x37ac53440a98f8e 0x15e42e140ad9a72 0x10d2057c2f502fa)) (q (w 0x156a05ac0771d02 0x3545c582f51846 0x34bc1528090817b 0xbcc451823913e2) (w 0x16ec6d787bd0f8e 0x24606a895f0686 0x1aa060c25105b1 0x32ac1a180ed003a))))))) (q (q (q (q (q (q (w 0x27c43e4869500ce 0x160a035c5c30f8e 0x16e427680c58c9e 0xb6c40040d38012) (w 0x201a06cc0090c9e 0x34c06c80e393c6 0x34e00385b917aa 0x366440801700e2)) (q (w 0x20f4060c0090181 0x1eda06cc04d01b2 0x1dc0778e811c26 0x1c144d987c711de) (w 0x16e406285c30f92 0x1c400484ed000e 0x31606c8881002e 0x2f5467a82f91001))) (q (q (w 0x36600482690b72 0x2192071cbd501c6 0x220406280e58f86 0x159426f404d809a) (w 0x3842f440c58012 0x3ce21e80c481c3 0xa2084c04d10fe 0x11fc05a40298006)) (q (w 0x1e0406f819915ea 0x24b446486b30e06 0x1a2c34886930d2a 0x136026887e816b) (w 0x27ac065807b15b1 0x201c4418877016a 0xa41f6891500ce 0x1340728003087a)))) (q (q (q (w 0xb62014c1091102 0x6fa03dc0090aca 0xbac0d482990426 0xc9c2b281630482) (w 0x1ddc02e40df8012 0x33c406a88a3113e 0x12f40598343107a 0x37c432880710ee)) (q (w 0x159419382f9066a 0x92c014885b0006 0x1760048881009a 0xcba06fc3af106d) (w 0x281417c8807016a 0x2403383af107a 0x1242072c00310ee 0xaf460681f305fe))) (q (q (w 0xebc41b8241140a 0xc02e80e510c6 0x134125802910b6 0x220a02ec0091102) (w 0xebc2b283271246 0xd4c41e41098012 0x220402e81091106 0x24026802910b6)) (q (w 0x242b280f88053 0xc014887680bb 0x1bdc29a4029809a 0xa42f6856301ee) (w 0xfda026c00902c6 0x6ec03e40f99152 0x136c25080f1077e 0x166a03ec009027e))))) (q (q (q (q (w 0x24ac30281b51c7a 0x22b43e4870505ea 0x16fc3de88c90f7e 0x23246f280290bae) (w 0xa42eb85bf0f7a 0x3c6432818710ca 0x18145b2808b0631 0x22b43e4870505ea)) (q (w 0x16fc3de88c90f7e 0x3c4038408b8bae 0xa4510886481e3 0x154002872c8213) (w 0x386c0f88b490026 0x1f2434a86ed0122 0x228c15287c711de 0x1606a85bf0f7a))) (q (q (w 0x219407880290212 0x3c62ff800e80ab 0x216c4f18bd5100d 0x812084c05500e2) (w 0x181413b823b068a 0xbd462e8c7515f2 0x1c1406a85d70436 0x1efc45687c90dda)) (q (w 0x4362df87bd1192 0x161414a81eb01e1 0x13421383931912 0x14542b180f70ba6) (w 0x1fcc129813f10ee 0x58c2f68c7d021a 0x1a543de80d509da 0x16fc3e389f10f92)))) (q (q (q (w 0x15408480090052 0x1566b3807c809b 0x2412026c04d10fd 0xac6158e3d0152) (w 0x2540be817704de 0x1adc0a080671692 0x1f600485bd0f92 0x26cc35185010ce1)) (q (w 0x14ec03e40f18bae 0x1ef438288c901e2 0x1edc2de82d10f92 0xa428c807105ea) (w 0x1360268aa3009a 0x270a03ec3810f45 0x2450540f18912 0x35c70d8ba481ef))) (q (q (w 0x1ad44548a2711de 0x2e6451780950d5a 0x2417a806702fa 0x11340ef89d68213) (w 0x253c5bc83ab0912 0xb4c17a84070d62 0x21fa086c5d702fa 0x74c4b0404d809a)) (q (w 0x312c046846d0d56 0x341427884f303e2 0x23243df88ad097a 0x175c3e388ef0f7a) (w 0x446026883c821f 0x1a0c064800101b5 0x2d2435e80a70cf2 0x1c140a089b30d46)))))) (q (q (q (q (q (w 0x2403385c30f92 0x1c407d83f90193 0x13408880c10052 0x45e0648086822b) (w 0x2d041a380730391 0x2c405d809915a6 0x19c07680a7022e 0x27c43e486b70d2a)) (q (w 0x45400485c10f8e 0x1b401483f90a32 0x2402681110182 0x1340358876809b) (w 0x30403683f90a32 0x13643f80090222 0x3d46348033001d 0x9448b403386ee))) (q (q (w 0x241f6840d0566 0x945d18804804b 0x1ce17a85d70212 0x218c08680251001) (w 0x2da2039c06700e6 0x2d44f580cb13ee 0x20dc03380250ff6 0x17b428c80731076)) (q (w 0x179c07983ed0006 0xcc014804d087a 0x1ce026843d0bce 0x220c0fb802516d1) (w 0x17b421e83ed0006 0x10f42f380730066 0x3242012c04d0052 0x216a019c5330662)))) (q (q (q (w 0xabc0194025804a 0x2401485ed0782 0x15941938163049a 0x21da019c009009a) (w 0xca039c003075e 0xc43b8025075e 0x51c7094025809a 0xdc460b816f16ee)) (q (w 0x13c44f858b0dde 0x12f46ea800b03ce 0x2e2eb834300ce 0x132012c0251079) (w 0xae4007403380f6 0x281412080e0809f 0xaf4019885b0012 0x940268a050482))) (q (q (w 0x1ee02689ed0012 0xc2447580dd009d 0x13e0048a050482 0xc43b800b1106) (w 0xcc12082bd0052 0x1340128a0500f6 0x10f407040998012 0x2c60048a050482)) (q (w 0xdf439c82270ef9 0x27e41b286a309f6 0x26843818deb0c06 0x1a4c451892d1192) (w 0x220c197868b0d22 0x219454480670a1a 0x240018a0510ee 0xaf4058807b016b))))) (q (q (q (q (w 0x13404c8a050482 0x2401280330052 0x2acc08089c2804b 0x1dc63d40298012) (w 0xc7c1e583888067 0x1bbc2ba877901fa 0x3bc01989b30586 0x2ba423d8bef18f6)) (q (w 0x18046cc403385ea 0x35c153897f02fa 0xbd44ce831516de 0x94426404d8f5e) (w 0x1b3402c8ae080ef 0x2e9c5d28b370cb2 0x1bd415389290c02 0x240ee847908ee))) (q (q (w 0x29c4366822a80b3 0x34402c84f7014a 0x2bbc05f882903ba 0x267457b8259062a) (w 0x1a54376870505ea 0x23bc3de88c90f92 0x220c02cc5bf0f8e 0x1ee0128077002a)) (q (w 0x2894538804d1105 0x1a5446488ef00f6 0x1ef43e387050dda 0x5403b85bf0f92) (w 0x1f203dc83d004a 0x180427984f70972 0x26657b8cac80fb 0x1f643f2807d0be5)))) (q (q (q (w 0x1ac4168811b0f02 0x30a4563407d8bae 0x22b45128a71168a 0x1e043bc87050d2a) (w 0x2324381804c814b 0x2e9434586931152 0x13cc5ed8a330132 0x1ee03d887e809b)) (q (w 0x932058c8ad0e7d 0x22ac06b40dd857e 0x11dc59b86ef14ae 0x1f623c807c81c3) (w 0x14f417b86bb0b51 0x332405b856105a2 0x12f45c1854d15ce 0x3ce00483e10bae))) (q (q (w 0x23bc04cca330131 0x3d638087030d1e 0x28c07a80dd0629 0x159402e866905ea) (w 0x34ca06ec00902c6 0xc543c086f50dda 0x38407a804d0066 0x2ba40518221044a)) (q (w 0x5f403382f516f2 0x139c18640338012 0x146406e80331106 0x216c440800310ee) (w 0x24012884d0366 0xf041118c3c8067 0x21342c0824d055e 0x15941938009004a))))))))) (q (q (q (q (q (q (q (q (w 0x20f401985ed02c6 0x572026c00900f6 0x1a3415082f3061e 0x27ac22d8a2f1696) (w 0x2c206ec06708f2 0x25406686af0f3e 0xf1c32d845501ba 0x30c58c81291466)) (q (w 0x1f40be83af014a 0xc43b8519009a 0x1ec41e803308f2 0xce0048025109a) (w 0xe7a026c0090499 0x24118407b89ce 0x296004823c80fb 0x67a058c00902cd))) (q (q (w 0x2412240cd8012 0x386004824081bb 0x5b207ec00902b1 0x2412e41018012) (w 0x43600482608213 0x992088c00904c5 0x2413341158012 0x46e004826a822f)) (q (w 0x9f208ec00904f5 0x2414241218012 0x4ae0048292824f 0xaca096c009053d) (w 0x2422f412f8012 0x4ce00482b48263 0x1aea09ac0090f59 0x2437a41378012)))) (q (q (q (w 0x4fe00486768273 0xada0a2c0090325 0x2415e41478012 0x53600482de8297) (w 0xb9a0a7c0090391 0x2418d41558012 0x576004832e82b3 0x2f720afc00906a5)) (q (w 0x2403641658012 0x59e004838c80db 0xbe20b5c0090729 0x24127416d8012) (w 0x60e0048a0482f3 0xefa025c0090095 0x24213418d8012 0x65e00485648327))) (q (q (w 0x5820b1c00902c5 0x2412841618012 0x56e004815a8333 0x97a0cec009035d) (w 0x242fd419f8012 0x6b600485c68353 0x66a074c00901d1 0x2404a419b8012)) (q (w 0x25605788668013 0x2dbc37288ad1689 0x5f407c40af81ae 0x61426c849c81f3) (w 0x1efc4568ccb02de 0x6be2de87bd1192 0x30ac16282d109f9 0x9da0c4c1891506))))) (q (q (q (q (w 0x35c18940098012 0x16c3f287050dda 0x1624377837102de 0x11c417a817d0b16) (w 0x1ab400440d78906 0x289c59880f8836f 0x5f413b80cb036e 0xcc43240f985ea)) (q (w 0x17742268622836f 0x232405080288377 0x16fc3df87bd115a 0xbd40198025109a) (w 0x2ac34b879e8053 0x1cdc1b640a18aee 0x18142f986c10a3a 0x9cc05082ac837f))) (q (q (w 0x28611d82c50bb6 0x28bc05780d114e1 0x2be03382f516f2 0x1f945a281bf0ce1) (w 0x22a437688ad0dfa 0x2846b141c18dca 0x1f3c37685510c0a 0x1d543ab81810dfa)) (q (w 0x350c31b8af90eba 0x3542eb82f50686 0x375c26080bf07c2 0x16346d487b08143) (w 0x30ac004817b02ee 0x2a43e486b70dda 0x220bbc5bf00ce 0x1f2435b86ed02fa)))) (q (q (q (w 0x16cc0c940098b7e 0x940b380dd18ae 0xa4440810902c6 0x6dc09e8163082a) (w 0x32045a883788053 0x42425384a30a12 0xff471f82a282cf 0xc5424983650272)) (q (w 0x31d4210833d01d6 0x8cc2da894d0406 0x1bb45ea87c505ea 0x27c43de88c9125a) (w 0x16fc3e487050f8e 0x26640ce816701ba 0x58c17a88810212 0x1f24376813d09aa))) (q (q (w 0x6dc012884d0b7e 0x6fa075cbd5100e 0x35cc0d78483168a 0x30ac54186030c0a) (w 0x22b446480eb0bae 0x1f243df87bd0e0a 0x105401985190b7e 0x94426853b05ea)) (q (w 0x21fc21f80c481d7 0x22062c1b701d6 0x702004c2f50a32 0x3e46b9858b01ae) (w 0x11444085d7080e 0x2443f843f0b02 0x146429d80c509aa 0x9442681b70066)))))) (q (q (q (q (q (w 0x1602004c2f5082a 0x9442685630052 0x2443b800310fe 0x2a9c47980888053) (w 0x4046e3800f043e 0xce28a804d0286 0x3c6ac85ad18d9 0xcc02681010a56)) (q (w 0x2664084812f027a 0x5dc5ea8881100e 0x1adc26a802919ea 0xc43f85bf0f92) (w 0x146417a800910ee 0x26012884d036e 0x191c21f80490b01 0x1c4441887f024a))) (q (q (w 0x21340db84150012 0x14640504009804a 0x20443f800310ee 0xa6012884d0366) (w 0x220c32383af00b9 0x21fc00188770052 0x2134004885b0102 0x53a004c025036e)) (q (w 0xa6350866302fe 0x1e941b884710e7d 0x30c05b80288067 0x15441c185288053) (w 0xa452f8e2a8093 0x17605b80c307c2 0x20f2019c0490065 0x65c5f840098012)))) (q (q (q (w 0x1a640558c748093 0xdc411d82c50d8a 0x18c43340898efa 0x286060800880c7) (w 0x26c519802906e1 0x21a457b809b80ce 0x23243e486b70a32 0x16fc3e388ef0f7a)) (q (w 0x3482055c0a100ee 0x146404d40c18286 0x1f2435b8af70142 0x1f1c47787bd1192) (w 0x37204dc0770b7e 0x2dc0848ad30182 0x19c5a48a810183 0x38413480ab0136))) (q (q (w 0x1f2406186b7082a 0x2405080770b7e 0x2b4c0a18b268137 0x201405b810901ba) (w 0x21ec05f806713d6 0x1a5435b80c30136 0x38413485bf0f92 0x105400480a100da)) (q (w 0x27aa04dc87f00ee 0x1adc061875b0182 0xac2df87c90d2a 0x38401280150076) (w 0x2413480a100da 0x21fc20a809b00ee 0x3455380568077 0x2d2405b858115a6))))) (q (q (q (q (w 0x1f2435b80c300ce 0x9a443b88810b7a 0x1dc20a800900da 0x3643f80a10076) (w 0x3484029830f0311 0x3f436086b714e2 0x44c06186bd0d3a 0x1a8c0a085d70a32)) (q (w 0x1c144d987bf115a 0x28403b85bf0f92 0xa41ae82008077 0x24ac6658af3039e) (w 0x4145a283a10cb6 0x11e444c8b190252 0x1f2435b82690a32 0x24b43df88ad11da))) (q (q (w 0x16f43e388ef0f7a 0xec0a084150056 0x24050806d00ee 0x10c0cd8a9c8053) (w 0x3840148063027a 0x1dc03680bf010e 0xec0508009082a 0x45a006c87f001a)) (q (w 0xae0c1802981ce 0xfc2006c009001a 0x3442d403b804a 0x123c2938396801b) (w 0x213a021c8c9097a 0x9428c884b00d6 0x284006800900da 0x15e23c80f280a7)))) (q (q (q (w 0x25ac0638deb16bd 0x1f3c3ea86951146 0x2dc02e80330fb2 0x28428c80670686) (w 0x6cc2eb83e1003e 0x240368879003f 0xce029800d0102 0xec029c01510fd)) (q (w 0x9600680250066 0x24036801f10ed 0x13a006c00d00ee 0x60c00688830296) (w 0x2600480e1004a 0x2d1c4948be9165d 0x61c09c8df30a22 0x22c4398bd5032a))) (q (q (w 0xc545778b3303ba 0x24b446489f111de 0x1ef43e387050dda 0x51449585bf0f92) (w 0x1fba006c00905ea 0x2f1200fc009034a 0x7c2908b59165a 0x25fc5b281870a7e)) (q (w 0x77409c85df1a66 0x267418a8b33125e 0x1c14376889d1192 0x5143e487bf0f7a) (w 0x16fc004831d05ea 0x4242f28b1b0276 0x17b41f680fb095a 0x1b54378401f8012))))))) (q (q (q (q (q (q (w 0x37d40518929165e 0x2f5440181390a22 0x2bbc599892f030e 0x2324477899d0926) (w 0x1f1c38286ed113a 0x170c3e487bf0f7a 0x2417a81451c0e 0x3600685ed003e)) (q (w 0x24ac17b84451c25 0x1d9430081b50b36 0x1c142eb8e1b0d46 0x23243df88ad0f92) (w 0x16fc3e388ef0f7a 0x36006883c803f 0x2c3407680011599 0x2ccc74081950d7a))) (q (q (w 0x774376869515de 0xbd418a82c3133a 0x2ec0b48c1a8003 0x21fa012c8ef08fe) (w 0x6436a400d801a 0x1bc436386730cc6 0x240a283eb0e52 0x2cbc28881868033)) (q (w 0x177c49486010032 0x24bc06881dd0272 0x96418a8aef1052 0x1bb433a88c911de) (w 0x1ef43e38bc70e0a 0x662df892b0f92 0x62006c00d1099 0x217442b82f50116)))) (q (q (q (w 0x240a2800d106a 0x3c6368876801b 0x7425a8011126a 0x4bc494813f0036) (w 0x36400088010272 0x1efc44e83ed10d2 0x1bb441487bd1192 0x344495831503ba)) (q (w 0x1f2438282f504b2 0x2442388610b7e 0xca400d89348003 0x1b041d5865f120a) (w 0x435186711856 0x96441481dd01a2 0x2274382892b062a 0x2bbc3de88c90f7e))) (q (q (w 0x16fc3e486ed05ea 0x219c42a800910c2 0x45a000c00d106e 0x39c0a2800d8332) (w 0x56c15f804c8033 0x1c1408582ed062a 0x6643e4812d0516 0x38407381450b7e)) (q (w 0x760b080a48037 0x66400e8b21022d 0x2400c80008067 0x62c66980cc8033) (w 0x3840cf8a9d051e 0x7c42f403b8332 0x66400e8c0d0076 0x6442e8857028a))))) (q (q (q (q (w 0x66004800101c2 0x200200fc0e10065 0x1fb401b81bd03de 0x5cc03281ab03a2) (w 0x19c15f80dd0286 0x187406e40338012 0x6ac01a8143010a 0x337c330817501b6)) (q (w 0x38401983151c26 0x1ef4496869504d2 0x1adc6f687051366 0x29c06585bf0f92) (w 0x215443080671692 0x8452c40338012 0xc7401a8afb010a 0xcc008802f15a6))) (q (q (w 0x1f2434a83ed04d2 0x1f1c4f887bd125a 0x2d2405380cb0b7e 0x2442a886100ce) (w 0x61465f89da8023 0xb4c05d803f14ee 0x2a436083ad085e 0x102c2eb86a30192)) (q (w 0x2d246f680a70022 0x27c400f80671366 0x1c1435b892d1192 0x16fc3e487bd0f8e) (w 0x2184423886710aa 0x2400082690032 0x1a3c57780248003 0x1bf438087031152)))) (q (q (q (w 0x37a45a1805a8023 0x1c5c5e7401991da 0x1314246876f1616 0x12a447f8c5d0756) (w 0x227417a84690376 0x16441e401f864a 0x30fa010c009028a 0xda4699897f0a82)) (q (w 0x20a40ca813917ca 0x267418a849316c6 0x2bbc3e389f10e0a 0x2f5417a87c90dda) (w 0xc942df87bd1192 0x25400f8130804b 0x21a4084802519ea 0x2f5419280191002))) (q (q (w 0x218441b82f50892 0x227447683f90042 0x23243e389f10f7e 0x2400085bf0f7a) (w 0xc6404b80ec8043 0x2c5c37e868b09ea 0x2c8a019c2f51176 0xdc43be8a57162a)) (q (w 0x7742eb8ca50d46 0xbd407a83150632 0x86010887e806f 0xa2c00780b11539) (w 0x66407080e7025e 0x6c010403f81d2 0x283200dc8650012 0x6c4338145007e)))))) (q (q (q (q (q (w 0x6e00480010042 0x162010c14d1101 0x21740008855028a 0x46a027c0090036) (w 0x6643ff80210332 0x13c41a8145017e 0x6c42e885710aa 0x132000c0090002)) (q (w 0x55400dc00f02c2 0x13606581168043 0x13e5e4878f1c35 0x48408b816114b9) (w 0x26202cc19701d2 0x176099868d0ef2 0x175c4c582bf0199 0x24437406381c2))) (q (q (w 0x2b9c25f803680cb 0x194426847915d2 0x2b1441e888105ea 0x193442d819700b2) (w 0x22201bc0010c2a 0x25ac3cb876506c2 0x1f7c3f086ed115a 0x11c4241805b0fca)) (q (w 0x155c17a83250a22 0x30c0b4405b8bae 0x1af4372868d15de 0xafc16282d10266) (w 0x16c17a83250d62 0xdc432405b8aae 0x29642a58020806f 0x65c21e8ac50c12)))) (q (q (q (w 0xdc000885b15b2 0x2d645378a568043 0x267402e8325166e 0xc940518ae901ea) (w 0x17b417a8511109a 0xdc01080650212 0x16441e8001032e 0xc43b800110b6)) (q (w 0x8403740018002 0x512000c8650002 0x51400040218012 0xf52000c8650012) (w 0x1ac40d3894f0ade 0xbd42eb82d313ae 0xe8c344403782fa 0x13d41158d6f0ffa))) (q (q (w 0x7740ff8b17117a 0x373c17a855b0066 0x406a84bd1716 0x6640c58ce88067) (w 0x1760cc808e80b3 0x17401c83b9180d 0x12f420a80690332 0x74606803a80bb)) (q (w 0x20fc0cc803b81c2 0x4019805d110a 0x408785be80bb 0x17643f805d0066) (w 0xbd4402801101fd 0x400184c70106 0xc000845702da 0xe9a008c05d032e))))) (q (q (q (q (w 0x47c2dc8011098e 0x46000841500ba 0x65c440803b1079 0x8aa008c05d0022) (w 0x5bc3e783170eca 0xf3c1b88dbb0d9e 0x55c0f382ed0b16 0x28b46ea8151009e)) (q (w 0x20f428880e11512 0x12f420a886f10ee 0x1740cb80030002 0x2401980110bae) (w 0x20ec27180f28023 0x2122019c5ed1066 0xee004886d00ae 0xf8423c804d11b9))) (q (q (w 0x3fc4044057897a 0x5b404182f50dfa 0x35467a88851176 0x17625e8269017a) (w 0x10742a08149026d 0xf9c4978d5f020e 0x1ef446488a3097a 0x1164396406b8a22)) (q (w 0x1b66b781b30346 0x144482805f0cb1 0x1462ee8d5f00d6 0x123c6898d6f00da) (w 0x26cc06383e90cf6 0x1adc45188c911de 0x1ef43e387050d2a 0x221443985bf0f92)))) (q (q (q (w 0x17414e8009097a 0x10a02ec0110002 0x68a021c0ef1366 0x26cc2478d6f00a2) (w 0x2f406383e91a26 0x2324477867b0086 0x1c1434a86b71146 0x16f43e487bd0f8e)) (q (w 0x1744408a03109e 0x4425e84150366 0x118a021c0090002 0x1ef44648c4b0282) (w 0x175c3e388ef09e2 0x12f42df87bf115a 0x325c3b840518002 0x5bc04681b880bb))) (q (q (w 0x2c0e1855d058a 0x21c450e805d00ce 0x42eb84bd00a2 0x10e02180110012) (w 0x14600084bd04ad 0x5741768dbb0d15 0x3840c18067145a 0x12f4439887b1082)) (q (w 0x14407280090006 0x14602180110002 0x17e510800b1075 0x12f4672800b1009) (w 0x2c3f8406b8bae 0xa2410682151cea 0x9c011806105da 0xafc0b980cb16ee)))))))) (q (q (q (q (w 0x51c066812b022e 0x3840c1806b0242 0x4400084bd00be 0x1442eb80430006) (w 0x47c426400b8012 0x1a8c0494023882a 0x1c143ab879711de 0x39f43f287e10fc6)) (q (w 0x15c1d3806308da 0x22c450e805d0306 0x12f451080330076 0x175c2dc80030002) (w 0x10c00880010046 0x1a441f40018016 0x4617d887e8017 0x2192011c0cf13d5))) (q (q (w 0x20a449540018002 0x16fc17a87c90dda 0x154c6058058804f 0xce070801d028e) (w 0x36e201dc78b0be5 0x253413b8149159a 0x14440be807f065a 0x22743e486ed05ea)) (q (w 0x1ef4464892d0f7e 0x30c2cf40438b7a 0x2d0c04481890376 0x2a0c1d58ce7004e) (w 0x1ef4464892d0d2a 0x22b438286051856 0x1bb457785d70f7e 0xbd403285bd0f92)))) (q (q (q (w 0x10dc1368a7e804f 0xf4c22980cb0e5e 0xfd4301809d0112 0xeac25a84ed0a22) (w 0x24b444e86ed1506 0x181461587bd1192 0x1efc45687c90e0a 0x19417a85d70b7a)) (q (w 0x4013884d0876 0x142c0658a5a80a3 0x12d4013884d00a2 0x19400085bd1506) (w 0x664066402785ea 0x62c669405181c2 0x3840cf805100f2 0xbdc04f877c80a3))) (q (q (w 0x34c012884c80af 0x2204032885b107a 0x96440885b00a2 0x10c084801f0265) (w 0x2f544268807064a 0x13b441e8cf501c6 0x1efc42d85b90002 0x1f1c4f887bd1192)) (w 0x9444080650b7a 0x3f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1835135),(1,2040039),(2,38085775548868133455847464),(3,17114521721),(4,229),(5,1117010367546884150),(6,12282150952),(8,16644014167),(9,18790662149),(10,17114497145),(11,139102516093015),(12,8458710629300767511015275096612926),(13,846777894814400552),(14,101167016222760),(15,819724959492284502),(16,6510264361),(17,153937466695699),(18,572025330517852200),(19,7932671977575380860983),(20,14429913271),(21,16711868599),(22,7010591510958326538280),(23,812173293751728739516780969988),(24,1697904891965546503),(25,959367887981879336),(26,1612442605139566599),(27,2576175535807150018682463191375901),(28,1035945570361876582),(29,37783433354956538223755349),(31,118209782194216),(32,1148544910317723688),(34,9335174021314206433437),(35,436899197472710678),(36,1139547610023649320),(37,990910679573004421),(38,12349530135),(39,563005485335978061),(41,17114792148),(42,77077323017167606478151720),(43,63473212974270979841445283913638821932),(45,250468926083847083608137024559784661540892),(50,100),(56,8456708182),(57,136895036579881),(58,1148518522239115287),(61,77078356174453373868343452),(62,103366442500260),(64,8120885333),(72,4649124498761077940279),(78,114861087508187283341484109),(82,12349489316),(86,7261949427481364468836203646894124),(87,38388006873160802338414630),(90,616558824954605962418608332841),(92,113945907641191959571914806),(99,153937466695687),(107,21104030009139818044554172419499548713),(111,8264961056785352548393),(112,1499315),(120,14020097521898660405277),(123,89463609889155419455242246),(129,472950223541218124266982146088),(132,16980091037),(134,1153060609606779037),(136,103366442541220),(138,136901815623844),(139,12349530262),(140,2535551290641667342252207738527766),(142,12685000861),(143,14362312789),(145,76473745605127276378914857),(147,140754200363191),(154,140204578373788),(160,68727597277225),(162,125350835830825),(163,101167016558749),(169,1148554809748234455),(170,12617973907),(172,139100570230931),(173,11611185192),(175,140204713124023),(178,107605171299158485924904964),(181,136904768684215),(182,139102516609181),(184,9408879910273146044456),(188,126037305659649701846884420),(193,16711622839),(198,1148538862936760465),(199,100616522227752),(200,127005875298344),(203,16711622696),(204,12416639016),(208,463926292795531286),(212,9408960974515474677800),(214,9408771823880813912197),(216,3800412117042022678567),(217,8322211925),(227,114861087508186733451255816),(230,63478284034711521827191134588122882070),(243,563003285842878534),(247,33538191892486),(251,1148544363515281623),(259,14094753694022233456687),(297,124833692506833000094949431),(301,141304358969468),(349,3542202753600629358668),(366,140202431127709),(384,140200551833772),(405,66525151658025),(424,999917328870793351),(440,224306412503116),(471,56630687752233),(476,1022608294705032899583736995880),(493,125358822826131),(494,1148557009912176828),(512,1603336999258169389),(523,4686017963265238474758),(556,14647975850252555231250),(557,68723436609558),(569,162730472685573),(629,1126024165952250003),(645,113945944534679557234941974),(659,1585320401255981085),(662,1049457474729033893),(683,4686022490508392587311),(686,53332153065480),(692,128108541542441),(693,14906410433265453727761),(704,1278037),(714,3732416506927285264219139593281559),(716,463926292795531319),(749,208915598770235),(757,2576175538225296837350347172691997),(773,1788117075467362313),(819,123709488275639),(841,3514649),(842,3547417),(849,175930384293947),(856,572025878327296055),(859,3547433),(862,217707194990636),(864,222105241501740),(886,3547447),(887,222657145061452),(898,3547457),(904,66524144853014),(918,217709342736460),(920,14611532850166615474222),(926,8120664112),(946,1711436586065633325),(947,38388006882169101574660118),(979,139104932864213),(986,38388006886672702141603886),(987,8120680508),(993,139103322169557),(1001,1144039658134085701),(1093,1022615853111144877463259627542),(1102,3416421),(1105,3383639),(1108,3383607),(1110,3416445),(1123,886403153092134329877170602060),(1124,3383679),(1137,38085775467805539186163720),(1139,2941271),(1141,1148519072331612310),(1142,3416405),(1143,3514721),(1148,45641598832965411201015816),(1168,140202699579596),(1174,3383655),(1177,139103053660317),(1179,981903480318476494),(1180,1121523864994226360),(1199,53332153065494),(1241,175930383654953),(1245,1477236209624916038),(1255,38387453520386983515840553),(1257,1139547610023633080),(1259,563017030878871612),(1265,123709488275613),(1269,18790817814),(1272,3514697),(1287,463924094107770948),(1323,224868919058487),(1348,14362140743),(1354,572024230267813943),(1356,1148554809278374072),(1360,66526292402184),(1371,1720444885033402430),(1378,1153058408234655928),(1381,1612464595372122159),(1397,544961945942671368),(1404,15237402456538739040278),(1412,9408979025202096079020),(1414,27179327494),(1416,30829748465705265861550086),(1417,463918595073040425),(1441,1878069770868924493),(1444,8120352776),(1454,107606942186589563183054925),(1460,76170591758970140204089500),(1467,572024229194088508),(1482,1026939476592181380),(1541,100615448576132),(1542,12282159236),(1547,224855966539780),(1558,1540278906820018231),(1561,405366852517339145),(1598,18790662161),(1602,3506297),(1606,8302034751047790600349),(1617,1148518522240155798),(1618,563005485268770893),(1632,1153058409375604949),(1660,8486529149602854527017),(1664,1148554809278390456),(1665,1148554809748234424),(1685,3800484193329906098217),(1713,38386900045993434027507756),(1721,126452360929359),(1722,30829305680793252013326340),(1771,572025878461734967),(1780,1531292599561445461),(1785,1585447395251560456),(1890,125358352932996)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753263 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x213419280c3005d 0x9a45a480a70f86 0x22040128067003e 0x1f2434a885b0002) (w 0x1942de87c713e2 0xc945a18056803f 0x1a8c42680191bd2 0x9c3b2883d0cce)) (q (w 0x4276801f0bae 0x23b43e4870510b6 0x1ef446487bf115a 0x20f200cc0650b7a) (w 0x13b40cb803f00b6 0x3ec001887700ca 0x22042eb89e3109a 0x21fc26a843f008a))) (q (q (w 0x7e42d80010032 0x22044f180af1099 0x426a843f008a 0xc43b883d02fa) (w 0x20f417a89cf01ae 0x194001887709da 0x11444089e3109a 0x6443f84d5087e)) (q (w 0x9600f885b0002 0x7c012856902d5 0x6443f843f0006 0x7e004800110b6) (w 0x122423a8d730575 0xbd43588a9516ee 0xb4c2eb800109da 0x94014883c804b)))) (q (q (q (w 0x402481971102 0x6443f800310b6 0x48a012c01f100e 0x2442d8003087e) (w 0xdc015883c804f 0x201c01280271102 0x21dc03284ed003e 0x400c887f0006)) (q (w 0x734285401990b6 0x1f2437680d505ea 0x642df87bd1192 0x2c34360401f80ca) (w 0x1edc39e82f10802 0x1942df87bf113a 0x1a5401a851103de 0x24b43e487051596))) (q (q (w 0x9603285bf0f7a 0x2be413b8541156d 0x8aa013c8a91192 0x1bbc18986cd0ad6) (w 0x1e1c3b28b5d0f6a 0x9c37e87cf0e8e 0x35403285110aae 0x130c1f085d705ea)) (q (w 0x9e00c8dd70982 0x1ef449688a30159 0x227445685d7013a 0x19400c85bd0f7e) (w 0x31c16984168053 0xae2de87c90d2a 0x1adc588802301ed 0x16f43e48695018e))))) (q (q (q (q (w 0x26cc351802b0052 0x1d943e487050102 0x16f43df88ad0bae 0x8e00f801900ca) (w 0xee2014c56f01e1 0xa443b82071ac6 0x1d94403802505a6 0x22b446480330d46)) (q (w 0x1efc3de81990e0a 0x7c2df883d0f92 0x442eb80650046 0x6443f8081109a) (w 0x8e00087a7003f 0x9600c8073003d 0x275c35885eb1529 0xc43b82d308b6))) (q (q (w 0x35403285d7003e 0x1d9a014c2f50032 0xcec7628c8d096a 0x201c25084130096) (w 0xbd401281970052 0x2204220801901aa 0x2400f80010046 0x45c1ed8c0a804b)) (q (w 0x3840008441003a 0x7c012883d0306 0x13b405a40298012 0x8c4408019082a) (w 0x9441e801f0002 0x2a2458940018052 0xc43b8415004e 0x442681b3003e)))) (q (q (q (w 0x1340d040238032 0x60c001887700ca 0x213400f8023107a 0x1c4000c0190002) (w 0x7e04882528033 0x1ef400c84150016 0x42de87c713e2 0xbbc18a400b90fe)) (q (w 0x6443f4023858a 0x27c400f87bc804b 0x7e00085bd0f8e 0x2c00f80b90b79) (w 0x21fc000802500ca 0x3c09a84ea8017 0x74606800c801f 0x2e00580e10332))) (q (q (w 0x66407083070059 0x7e0008882801b 0xc040ad81030221 0x63c1468289007a) (w 0x38400e8147001e 0x12007c00d0332 0x1040c640058002 0x218c02a87f0803b)) (q (w 0x201416e800518fa 0x35400a80070072 0x160028880800f 0x128463e801d0fe5) (w 0x1f2434a800701aa 0x219440380150b7e 0x5400b800b000a 0x21ba002c019003e)))))) (q (q (q (q (q (w 0x169c616835d02ca 0x35d434f82750b4a 0x4c0598031161a 0x35400280ed0e22) (w 0x1f2434a86ed0016 0x1ef445187bf113a 0x20f400480190b7e 0x3c00a400590fe)) (q (w 0x24000851710fa 0xc040ad80a4800f 0x1c0c88289003e 0x140cc80e10016) (w 0x221c0b88878800f 0x140708199000e 0x24da002c0010016 0x14b45ca8b69035a))) (q (q (w 0x3b44dd8c32800f 0x257c023868b0e3a 0x216c54480d51116 0x5b45628865100e) (w 0x220412d89d30bc2 0xc437883d10ee 0xfb4003400b8012 0xc21e81f71272)) (q (w 0x2c00f40078012 0x2e4268005032e 0x1e27685ed000d 0x1cb446388e70c15) (w 0x3540f3895f11c6 0x13c003885b1512 0xc43788770a22 0x65c00f80090002)))) (q (q (q (w 0x1e41e800b000a 0x7c0038a9910c9 0x1e4268005032e 0x248403e85b506a1) (w 0xf7400d893302b6 0x4240ac810d1612 0x1432185e1032e 0xfe4440807b0012)) (q (w 0x7c003811f09da 0x15c40d8400b800a 0x163c2ec85450076 0x295c56587b106e2) (w 0x1bfc34687950046 0x21dc2888a0f02f2 0x11e40328ca5064a 0xc005883d0002))) (q (q (w 0x2e0038005032e 0x2443a8d0310c1 0x166442d40138002 0x7c43b88651a02) (w 0x20f403281970006 0x1e00280070016 0x47408a81550351 0x1c0068005032e)) (q (w 0x7c007884c8017 0x1c00280030a2e 0x2c2c040058012 0xdc2002c005003e) (w 0x31c60b80f70a4e 0x27c40a2855d1be6 0x3b405387c711de 0x1adc23980670d2a))))) (q (q (q (q (w 0x2400285c10f92 0x141d78144800f 0x10540a2400b8012 0x1a4c642887e801b) (w 0x35443b89eb0006 0x1443281450016 0x1d45a4400b8012 0x20f40708883000e)) (q (w 0x14432800b00ce 0x23e447540078002 0x60c0af88771102 0x514003887f0006) (w 0x20f4070886f1106 0x4432800b00ce 0x1c2003c009000a 0x1441e80671542))) (q (q (w 0x15a4660400b8002 0x1400480030c8e 0x147c19f832a801f 0x1af423a85db06e2) (w 0x88422c8c170e62 0x2bac0d580f708e6 0x29c0658ca302ea 0x19c5a480c7038e)) (q (w 0x21bc00580e10282 0x1adc34a87050022 0x1efc456889d0f92 0x3c43f80710b82) (w 0x140038883109a 0xfe4003c0090002 0x2c029801e8017 0x240068004801f)))) (q (q (q (w 0xc2b4400d90ca 0x3c00f800d02a6 0x12006c009000a 0x34ac03240118042) (w 0x44002800708f2 0x46003800d023e 0x5ac00880df10a9 0xc2b4800d0886)) (q (w 0x240058005001e 0x2e007800310ee 0x33e2008c00d10b5 0x24008800f0006) (w 0xc9408c4015800a 0x5400683e1023e 0x1c002801101aa 0x6841a18594801b))) (q (q (w 0x210c3e980e10306 0x240008007000a 0x20e40c18012800f 0x2400584ed001e) (w 0x191c093883c8027 0xc2b48013000e 0x34008800b001e 0x173a003c009000a)) (w 0x20ec32381830ad2 0xc006800710fa 0x24002800b001e 0x2))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h12 h16 h28 h32 h33 h36 h44 h52 h56 h58 h59 h64 h79 h100 h120 h122 h123
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have good : Claims4 f s2753263 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3952,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1140 21),(R (R Z2138 u44 44) u58 58),Z3188⟩,⟨⟨(R Z296 u69 69),(R (R Z4163 u56 56) u120 120),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1373,Z2345,Z3422⟩,⟨Z700,Z1592,Z2480,Z3616⟩,⟨Z954,(R u37 Z1908 37),Z2799,Z3764⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4033,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u32 Z1187 32),(R (R Z2194 u44 44) u59 59),(R (R Z3233 u59 59) u64 64)⟩,⟨Z403,Z1447,Z2368,Z3496⟩,⟨(R u79 Z759 79),(R u36 Z1724 36),(R (R Z2562 u52 52) u58 58),Z3654⟩,⟨Z992,(R u37 Z1960 37),(R u57 Z2925 57),Z3813⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4063,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 Z1265 121),Z2261,(R Z3263 u123 123)⟩,⟨(R u12 (R u10 Z473 10) 12),(R u32 Z1501 32),Z2394,Z3524⟩,⟨Z818,(R u36 Z1771 36),Z2613,Z3697⟩,⟨Z1038,(R u101 Z2000 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3860⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4133,(R u12 Z158 12),(R u12 Z158 12)⟩,(R (R Z1337 u74 74) u122 122),(R u101 Z2317 101),Z3326⟩,⟨Z554,Z1544,(R u79 Z2424 79),Z3570⟩,⟨Z923,(R (R (R u36 Z1839 36) u44 44) u52 52),Z2675,Z3743⟩,⟨(R u21 Z1081 21),(R u57 Z2067 57),(R u121 Z3132 121),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3958,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1144 21),Z2154,Z3200⟩,⟨⟨Z333,Z4167,Z333,Z333⟩,(R Z1389 u123 123),Z2349,Z3430⟩,⟨Z713,(R u79 Z1598 79),Z2485,Z3632⟩,⟨(R Z962 u17 17),Z1931,Z2823,Z3776⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4043,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u32 Z1199 32),Z2205,Z3240⟩,⟨(R u10 (R u1 Z415 1) 10),(R u21 Z1458 21),Z2372,Z3505⟩,⟨(R u79 Z764 79),(R u36 Z1728 36),Z2579,Z3661⟩,⟨(R (R Z1011 u28 28) u52 52),(R u37 Z1971 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3820⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4116,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u121 Z1277 121),(R (R Z2275 u76 76) u100 100),Z3302⟩,⟨(R u10 Z484 10),(R u32 Z1511 32),(R Z2408 u15 15),Z3546⟩,⟨Z896,Z1782,(R (R Z2619 u52 52) u59 59),Z3708⟩,⟨(R u21 Z1044 21),Z2020,Z3097,Z3864⟩⟩,⟨⟨⟨Z173,Z4139,Z173,Z173⟩,Z1341,Z2329,Z3333⟩,⟨Z558,(R Z1548 u96 96),(R u79 Z2428 79),Z3577⟩,⟨Z927,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R Z2696 u100 100) u120 120),Z3749⟩,⟨(R u85 Z1104 85),(R u57 Z2080 57),(R u121 Z3144 121),Z3901⟩⟩⟩,⟨⟨⟨⟨Z35,Z4018,Z35,Z35⟩,(R u85 Z1159 85),(R (R Z2168 u74 74) u122 122),(R Z3209 u122 122)⟩,⟨(R u79 Z344 79),(R Z1393 u123 123),Z2356,Z3436⟩,⟨(R Z722 u74 74),(R u32 (R (R Z1627 u16 16) u28 28) 32),(R u57 Z2490 57),Z3642⟩,⟨Z971,(R u101 Z1936 101),Z2849,Z3783⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4049,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z1230 u96 96) u120 120),(R Z2217 u123 123),Z3247⟩,⟨(R Z455 u74 74),(R u85 Z1481 85),Z2377,Z3510⟩,⟨(R u79 Z772 79),Z1755,(R Z2588 u122 122),Z3668⟩,⟨Z1017,(R u101 Z1985 101),(R u121 Z2942 121),Z3825⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4122,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u10 Z1296 10),(R u37 Z2284 37),(R (R Z3316 u96 96) u120 120)⟩,⟨(R u12 Z520 12),(R u32 Z1515 32),Z2413,Z3555⟩,⟨Z901,Z1809,Z2630,Z3715⟩,⟨(R u85 Z1060 85),(R Z2035 u56 56),(R (R Z3101 u122 122) u123 123),Z3874⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4145,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,(R (R Z1363 u28 28) u59 59),Z2335,Z3341⟩,⟨(R u79 Z645 79),(R u32 Z1557 32),(R (R Z2456 u44 44) u64 64),Z3593⟩,⟨(R Z931 u81 81),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2771,Z3755⟩,⟨(R u85 Z1109 85),(R u121 Z2100 121),Z3178,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z4027,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,(R u85 Z1170 85),Z2185,Z3226⟩,⟨(R Z375 u16 16),Z1435,Z2362,Z3449⟩,⟨(R u79 Z754 79),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2541,Z3649⟩,⟨(R Z983 u81 81),(R u101 Z1941 101),(R (R Z2855 u117 117) u120 120),Z3789⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4057,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u57 Z1245 57),(R Z2222 u123 123),(R Z3258 u123 123)⟩,⟨(R u10 Z465 10),(R u85 Z1490 85),Z2385,Z3517⟩,⟨(R u79 Z776 79),(R (R Z1760 u97 97) u100 100),(R Z2593 u122 122),Z3689⟩,⟨Z1030,(R u101 Z1995 101),Z3052,Z3840⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4126,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1316,(R u101 Z2310 101),Z3321⟩,⟨Z532,Z1532,(R u79 Z2417 79),Z3564⟩,⟨(R Z908 u17 17),(R (R Z1813 u97 97) u100 100),(R Z2642 u123 123),Z3721⟩,⟨Z1076,(R (R Z2060 u100 100) u120 120),(R u57 Z3111 57),Z3879⟩⟩,⟨⟨⟨Z287,Z4151,Z287,Z287⟩,(R Z1367 u59 59),Z2341,Z3415⟩,⟨(R Z669 u69 69),Z1566,Z2467,Z3610⟩,⟨Z943,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2777 u53 53) u56 56),Z3759⟩,⟨Z1129,Z2117,(R Z3183 u58 58),Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3953,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1141 21),Z2144,Z3192⟩,⟨⟨(R Z298 u69 69),(R (R Z4164 u56 56) u120 120),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1375,Z2346,Z3425⟩,⟨Z701,(R u79 Z1595 79),Z2482,Z3618⟩,⟨Z956,(R u37 Z1910 37),(R (R Z2802 u117 117) u120 120),Z3773⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4034,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u32 Z1190 32),(R (R Z2195 u44 44) u59 59),(R (R Z3234 u59 59) u64 64)⟩,⟨Z404,(R u21 Z1449 21),Z2369,Z3498⟩,⟨(R u79 Z761 79),(R u36 Z1725 36),(R (R Z2563 u52 52) u58 58),Z3656⟩,⟨Z995,(R u37 Z1961 37),(R u57 Z2926 57),Z3816⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4064,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u121 Z1268 121),(R (R Z2271 u76 76) u100 100),Z3291⟩,⟨(R u12 (R u10 Z474 10) 12),(R u32 Z1503 32),Z2399,Z3525⟩,⟨Z883,(R u36 Z1773 36),(R (R Z2615 u52 52) u59 59),Z3703⟩,⟨Z1039,Z2009,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3861⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4134,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R (R Z1338 u74 74) u122 122),(R u101 Z2320 101),Z3327⟩,⟨(R u79 Z555 79),Z1545,Z2425,Z3572⟩,⟨Z924,(R (R u36 Z1840 36) u44 44),Z2677,Z3745⟩,⟨(R u21 Z1083 21),(R u57 Z2070 57),(R u121 Z3137 121),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3959,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1154,(R Z2164 u122 122),(R Z3205 u122 122)⟩,⟨(R u79 Z334 79),(R Z1390 u123 123),Z2351,Z3432⟩,⟨(R Z718 u74 74),(R u79 Z1599 79),Z2486,Z3635⟩,⟨Z967,(R u101 Z1932 101),Z2824,Z3778⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4046 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1205 u56 56),Z2207,Z3241⟩,⟨(R u1 Z417 1),(R u21 Z1462 21),Z2373,Z3506⟩,⟨(R u79 Z766 79),Z1729,Z2580,Z3663⟩,⟨(R (R Z1013 u28 28) u52 52),(R u37 Z1972 37),(R u121 Z2939 121),Z3821⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4117,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u121 Z1280 121),Z2276,(R (R Z3312 u96 96) u120 120)⟩,⟨Z512,(R u32 Z1512 32),Z2409,Z3547⟩,⟨Z897,Z1785,(R Z2620 u59 59),Z3710⟩,⟨(R u21 Z1046 21),(R u36 Z2022 36),Z3098,Z3866⟩⟩,⟨⟨⟨Z179,Z4140,Z179,Z179⟩,Z1352,Z2330,Z3335⟩,⟨(R u12 (R u10 Z567 10) 12),(R Z1550 u96 96),Z2429,Z3578⟩,⟨Z928,(R u37 Z1873 37),(R (R Z2699 u100 100) u120 120),Z3752⟩,⟨(R u85 Z1106 85),(R Z2086 u33 33),(R Z3155 u117 117),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4024,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u85 Z1166 85),(R (R Z2169 u74 74) u122 122),(R Z3210 u122 122)⟩,⟨(R u79 Z346 79),Z1422,Z2358,Z3437⟩,⟨(R Z723 u74 74),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3644⟩,⟨Z980,(R u101 Z1937 101),Z2850,Z3784⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4054,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1235,(R Z2219 u123 123),Z3251⟩,⟨(R u12 (R u10 Z460 10) 12),(R u85 Z1482 85),Z2379,Z3512⟩,⟨(R u79 Z773 79),Z1756,(R Z2589 u122 122),Z3670⟩,⟨Z1020,(R u101 Z1986 101),(R u121 Z2943 121),Z3830⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4123,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u10 Z1305 10),(R u37 Z2287 37),Z3317⟩,⟨(R u12 Z521 12),(R u32 Z1516 32),Z2414,Z3557⟩,⟨Z903,Z1810,Z2636,Z3716⟩,⟨(R u85 Z1062 85),Z2046,(R (R Z3102 u122 122) u123 123),Z3875⟩⟩,⟨⟨⟨Z284,Z4146,Z284,Z284⟩,(R (R Z1364 u28 28) u59 59),Z2336,Z3390⟩,⟨(R u79 Z647 79),(R u32 Z1558 32),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3601⟩,⟨(R Z932 u81 81),(R u101 Z1889 101),Z2773,Z3756⟩,⟨(R u85 Z1110 85),(R u121 Z2102 121),(R (R Z3179 u58 58) u64 64),(R (R Z3914 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R (R Z4030 u56 56) u120 120),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u85 Z1171 85),Z2188,Z3227⟩,⟨Z400,(R (R Z1441 u76 76) u96 96),Z2365,Z3488⟩,⟨(R u79 Z755 79),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2548,Z3651⟩,⟨(R Z985 u81 81),Z1957,(R (R Z2856 u117 117) u120 120),Z3791⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4058,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 Z1248 57),Z2250,(R Z3259 u123 123)⟩,⟨(R u12 (R u10 Z470 10) 12),(R u85 Z1493 85),Z2387,Z3519⟩,⟨(R u79 Z805 79),(R (R Z1761 u97 97) u100 100),Z2594,Z3690⟩,⟨Z1033,(R u101 Z1996 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3854⟩⟩,⟨⟨⟨(R u12 Z155 12),(R (R Z4129 u56 56) u120 120),(R u12 Z155 12),(R u12 Z155 12)⟩,Z1319,(R u101 Z2311 101),Z3322⟩,⟨(R Z538 u15 15),Z1533,(R u79 Z2418 79),Z3566⟩,⟨Z920,(R (R Z1814 u97 97) u100 100),(R Z2644 u123 123),Z3722⟩,⟨(R u21 Z1077 21),(R (R Z2062 u100 100) u120 120),(R u57 Z3112 57),Z3880⟩⟩,⟨⟨⟨Z288,Z4152,Z288,Z288⟩,Z1368,Z2342,Z3417⟩,⟨Z671,Z1571,Z2468,Z3613⟩,⟨Z944,Z1905,Z2796,Z3760⟩,⟨(R u21 Z1130 21),(R u10 Z2124 10),(R (R Z3184 u58 58) u64 64),Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3954,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1142 21),Z2145,Z3193⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4165,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1378,Z2347,Z3427⟩,⟨Z707,(R u79 Z1596 79),Z2483,Z3619⟩,⟨(R Z957 u17 17),(R u37 Z1911 37),(R (R Z2803 u117 117) u120 120),Z3774⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4040,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u32 Z1193 32),Z2198,(R (R Z3236 u59 59) u64 64)⟩,⟨Z405,(R u21 Z1452 21),Z2370,Z3500⟩,⟨(R u79 Z762 79),(R u36 Z1726 36),(R (R Z2565 u52 52) u58 58),Z3658⟩,⟨Z1001,(R u37 Z1969 37),(R u57 Z2927 57),Z3817⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4114,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u121 Z1271 121),(R (R Z2273 u76 76) u100 100),Z3293⟩,⟨(R u12 (R u10 Z475 10) 12),(R u32 Z1504 32),(R Z2404 u15 15),Z3540⟩,⟨Z894,(R u36 Z1774 36),(R (R Z2616 u52 52) u59 59),Z3706⟩,⟨Z1040,Z2011,Z3095,Z3862⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4137 u56 56) u120 120),(R u36 Z160 36),(R u36 Z160 36)⟩,(R (R Z1339 u74 74) u122 122),(R u101 Z2322 101),Z3328⟩,⟨(R u79 Z556 79),Z1546,(R u79 Z2426 79),Z3574⟩,⟨Z925,(R (R (R u36 Z1842 36) u44 44) u52 52),Z2682,Z3746⟩,⟨(R u21 Z1085 21),(R u57 Z2074 57),(R u121 Z3138 121),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3960,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1156 85),(R (R Z2166 u74 74) u122 122),(R Z3206 u122 122)⟩,⟨(R u79 Z335 79),(R Z1391 u123 123),Z2353,Z3433⟩,⟨(R Z719 u74 74),(R Z1601 u96 96),Z2487,Z3639⟩,⟨Z969,(R u101 Z1933 101),(R (R Z2829 u53 53) u56 56),Z3780⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4047,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1214,Z2211,Z3245⟩,⟨(R u65 Z447 65),Z1470,Z2374,Z3508⟩,⟨(R u79 Z767 79),Z1732,Z2583,Z3665⟩,⟨(R (R Z1014 u28 28) u52 52),(R u37 Z1974 37),(R u121 Z2940 121),Z3823⟩⟩,⟨⟨⟨Z139,(R (R Z4120 u56 56) u120 120),Z139,Z139⟩,(R Z1282 u81 81),(R u37 Z2278 37),(R (R Z3314 u96 96) u120 120)⟩,⟨(R u12 Z515 12),(R u32 Z1513 32),Z2411,Z3550⟩,⟨Z898,(R Z1791 u33 33),Z2626,Z3712⟩,⟨(R u21 Z1050 21),Z2026,(R (R Z3099 u122 122) u123 123),Z3868⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4141,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,Z1355,Z2332,Z3337⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z1553,Z2435,Z3579⟩,⟨Z929,(R u37 Z1875 37),Z2753,Z3753⟩,⟨(R u85 Z1107 85),(R u121 Z2093 121),Z3158,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4025,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1167 85),Z2170,Z3211⟩,⟨(R Z349 u69 69),Z1424,Z2359,Z3439⟩,⟨(R u79 Z752 79),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R u121 Z2516 121),Z3645⟩,⟨Z981,(R u101 Z1938 101),Z2851,Z3786⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4055,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u57 Z1239 57),(R Z2220 u123 123),Z3252⟩,⟨(R u12 (R u10 Z462 10) 12),(R u85 Z1487 85),Z2382,Z3514⟩,⟨(R u79 Z774 79),Z1757,(R Z2591 u122 122),Z3672⟩,⟨Z1021,(R u101 Z1987 101),(R u121 Z2944 121),Z3833⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4124,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R (R Z1310 u28 28) u58 58),(R u37 Z2290 37),Z3318⟩,⟨(R u12 Z522 12),Z1518,(R u79 Z2415 79),Z3560⟩,⟨(R Z904 u17 17),Z1811,Z2639,Z3718⟩,⟨(R u85 Z1066 85),Z2052,Z3105,Z3876⟩⟩,⟨⟨⟨Z285,Z4147,Z285,Z285⟩,(R (R Z1365 u28 28) u59 59),Z2339,Z3399⟩,⟨(R u79 Z648 79),(R u32 Z1560 32),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3602⟩,⟨Z936,(R u101 Z1891 101),(R (R Z2775 u53 53) u56 56),Z3757⟩,⟨(R u85 Z1111 85),(R u121 Z2106 121),(R (R Z3180 u58 58) u64 64),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4031,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,Z1180,(R (R Z2191 u44 44) u59 59),Z3231⟩,⟨Z401,(R (R Z1445 u76 76) u96 96),Z2366,Z3491⟩,⟨(R u79 Z756 79),Z1712,Z2551,Z3652⟩,⟨Z989,Z1958,(R u57 Z2923 57),Z3792⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4061 u56 56) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u57 Z1251 57),Z2252,(R Z3260 u123 123)⟩,⟨(R u12 (R u10 Z471 10) 12),Z1496,Z2388,Z3521⟩,⟨(R u79 Z807 79),Z1765,Z2606,Z3694⟩,⟨Z1036,(R u101 Z1997 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3858⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4130,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,Z1325,(R u101 Z2313 101),Z3323⟩,⟨(R u79 Z550 79),Z1536,Z2420,Z3568⟩,⟨Z921,(R u36 Z1822 36),(R Z2645 u123 123),Z3724⟩,⟨(R u21 Z1078 21),(R (R Z2063 u100 100) u120 120),(R u57 Z3117 57),Z3881⟩⟩,⟨⟨⟨Z290,Z4153,Z290,Z290⟩,Z1369,Z2343,Z3418⟩,⟨(R u10 Z688 10),(R Z1579 u15 15),Z2473,Z3614⟩,⟨Z945,(R u37 Z1906 37),Z2797,Z3762⟩,⟨(R u21 Z1131 21),(R u10 Z2126 10),Z3186,Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z3957 u56 56) u120 120),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1143 21),Z2148,Z3198⟩,⟨⟨(R u79 Z331 79),Z4166,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1384,Z2348,Z3428⟩,⟨Z712,Z1597,Z2484,Z3620⟩,⟨(R Z959 u17 17),(R u37 Z1913 37),Z2806,Z3775⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4041,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u32 Z1196 32),Z2201,Z3239⟩,⟨(R u10 (R u1 Z408 1) 10),(R u21 Z1456 21),Z2371,Z3501⟩,⟨(R u79 Z763 79),(R u36 Z1727 36),(R (R Z2567 u52 52) u58 58),Z3660⟩,⟨(R Z1010 u28 28),(R u37 Z1970 37),(R u57 Z2928 57),Z3818⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4115,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u121 Z1274 121),(R (R Z2274 u76 76) u100 100),Z3296⟩,⟨(R u10 Z477 10),Z1507,(R Z2406 u15 15),Z3545⟩,⟨Z895,(R u36 Z1775 36),(R (R Z2618 u52 52) u59 59),Z3707⟩,⟨Z1041,(R u36 Z2016 36),Z3096,Z3863⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4138,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,(R (R Z1340 u74 74) u122 122),Z2325,Z3331⟩,⟨(R u79 Z557 79),(R Z1547 u96 96),(R u79 Z2427 79),Z3575⟩,⟨Z926,(R (R (R u36 Z1843 36) u44 44) u52 52),Z2688,Z3747⟩,⟨(R u85 Z1103 85),(R u57 Z2076 57),(R u121 Z3143 121),Z3900⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4017,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1157 85),(R (R Z2167 u74 74) u122 122),(R Z3207 u122 122)⟩,⟨(R u79 Z343 79),(R Z1392 u123 123),Z2354,Z3434⟩,⟨(R Z720 u74 74),(R u32 Z1608 32),Z2488,Z3641⟩,⟨Z970,(R u101 Z1934 101),(R (R Z2830 u53 53) u56 56),Z3782⟩⟩,⟨⟨⟨Z88,Z4048,Z88,Z88⟩,Z1220,Z2214,Z3246⟩,⟨(R u65 Z450 65),(R u85 Z1475 85),Z2375,Z3509⟩,⟨(R u79 Z771 79),(R Z1737 u33 33),Z2586,Z3666⟩,⟨(R (R Z1015 u28 28) u52 52),Z1983,(R u121 Z2941 121),Z3824⟩⟩,⟨⟨⟨Z141,Z4121,Z141,Z141⟩,Z1288,(R u37 Z2281 37),(R (R Z3315 u96 96) u120 120)⟩,⟨(R u12 Z516 12),(R u32 Z1514 32),(R u79 Z2412 79),Z3551⟩,⟨Z899,Z1808,Z2627,Z3713⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u36 Z2029 36),(R (R Z3100 u122 122) u123 123),Z3873⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4144 u56 56) u120 120),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,Z1358,Z2333,Z3339⟩,⟨(R (R Z640 u5 5) u15 15),(R u32 Z1554 32),Z2437,Z3591⟩,⟨(R Z930 u81 81),(R u37 Z1879 37),Z2770,Z3754⟩,⟨(R u85 Z1108 85),(R u121 Z2096 121),Z3166,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4026,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1168 85),Z2181,Z3225⟩,⟨Z372,Z1429,Z2361,Z3441⟩,⟨(R u79 Z753 79),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3647⟩,⟨Z982,(R u101 Z1939 101),Z2852,Z3787⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4056,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u57 Z1242 57),(R Z2221 u123 123),Z3257⟩,⟨(R u12 (R u10 Z463 10) 12),(R u85 Z1488 85),Z2383,Z3515⟩,⟨(R u79 Z775 79),Z1758,(R Z2592 u122 122),Z3680⟩,⟨Z1023,(R u101 Z1988 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3835⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4125,(R u36 Z151 36),(R u36 Z151 36)⟩,Z1315,(R u101 Z2304 101),Z3319⟩,⟨Z528,Z1525,Z2416,Z3563⟩,⟨(R Z906 u17 17),(R (R Z1812 u97 97) u100 100),(R Z2641 u123 123),Z3719⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2058 u100 100) u120 120),(R u57 Z3106 57),Z3878⟩⟩,⟨⟨⟨Z286,(R (R Z4150 u56 56) u120 120),Z286,Z286⟩,(R (R Z1366 u28 28) u59 59),Z2340,Z3412⟩,⟨(R u79 Z656 79),(R u32 Z1562 32),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3608⟩,⟨Z941,(R u101 Z1895 101),(R (R Z2776 u53 53) u56 56),Z3758⟩,⟨(R u85 Z1112 85),(R Z2112 u97 97),(R (R Z3181 u58 58) u64 64),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4032,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1182,(R (R Z2193 u44 44) u59 59),(R (R Z3232 u59 59) u64 64)⟩,⟨Z402,(R (R Z1446 u76 76) u96 96),Z2367,Z3495⟩,⟨(R u79 Z757 79),(R u36 Z1723 36),Z2560,Z3653⟩,⟨Z990,(R u37 Z1959 37),(R u57 Z2924 57),Z3810⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4062,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1256 u17 17),Z2255,(R Z3262 u123 123)⟩,⟨(R u12 (R u10 Z472 10) 12),Z1500,Z2390,Z3522⟩,⟨(R u79 Z812 79),(R u36 Z1770 36),Z2607,Z3696⟩,⟨Z1037,(R u101 Z1998 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3859⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4131,(R u36 Z157 36),(R u36 Z157 36)⟩,(R Z1336 u122 122),(R u101 Z2316 101),Z3325⟩,⟨(R u79 Z551 79),Z1543,(R u79 Z2421 79),Z3569⟩,⟨Z922,(R u36 Z1825 36),(R Z2646 u123 123),Z3742⟩,⟨(R u21 Z1080 21),Z2064,(R u57 Z3118 57),Z3882⟩⟩,⟨⟨⟨Z293,(R (R Z4162 u56 56) u120 120),Z293,Z293⟩,Z1372,Z2344,Z3420⟩,⟨(R u10 Z690 10),(R u79 Z1591 79),Z2478,Z3615⟩,⟨Z946,(R u37 Z1907 37),Z2798,Z3763⟩,⟨(R u21 Z1133 21),(R u10 Z2135 10),Z3187,Z3951⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
